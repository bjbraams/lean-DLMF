/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import DLMF.EllipticIntegrals.Basic.Legendre
public import DLMF.EllipticIntegrals.Basic.Symmetric
import Carlson.Elliptic.AGMSecondKind
import DLMF.EllipticIntegrals.SymmetricQuadratic
import DLMF.Elliptic.Basic.Amplitude
import DLMF.EllipticIntegrals.LegendrePrincipalValue
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.LandenAmplitude
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.EllipticIntegrals.SymmetricConnection
import DLMF.EllipticIntegrals.SymmetricRelations.LegendreAndBulirsch
import DLMF.EllipticIntegrals.Connection.CompleteIntegrals
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.LegendreRelations
import DLMF.EllipticIntegrals.LegendreSymmetricForms
import DLMF.Elliptic.AGM
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import DLMF.EllipticIntegrals.AGMSequences

/-!
# Quadratic transformations of Legendre's integrals (DLMF §19.8)

The ascending Landen transformation and the descending Gauss transformation of Legendre's
integrals (§19.8(ii)–(iii)). Gauss's arithmetic-geometric mean, its use for computing the
complete integrals (§19.8(i)) and the descending Landen transformation live in
`DLMF.EllipticIntegrals.AGMSequences`.

## Main results

* `incompleteElliptic_landen_ascending`: the ascending Landen transformation (DLMF 19.8.16–19.8.17).
* `incompleteElliptic_gauss`, `incompleteEllipticPi_gauss`: the descending Gauss transformation
  (DLMF 19.8.18–19.8.21).

## Implementation notes

The Landen and Gauss transformations are stated for real `0 < k < 1` and real amplitudes, as in
DLMF's notes.

## References

* NIST DLMF §19.8.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace DLMF.EllipticIntegrals

open DLMF.JacobiElliptic

/-! ### §19.8(i) Gauss's arithmetic-geometric mean -/

/-! ### §19.8(iii) Gauss transformation -/

/-- `((1/s²)^{1/2})` for `s > 0`. -/
private lemma inv_sq_cpow_half {s : ℝ} (hs : 0 < s) :
    (((1 / s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((1 / s : ℝ) : ℂ) := by
  rw [Carlson.ofReal_cpow_half (by positivity), Real.sqrt_div' _ (by positivity),
    Real.sqrt_one, Real.sqrt_sq hs.le]

/-- `E(φ, k) = (2/sin φ) R_G(cos²φ, Δ², 1) - (cos²φ/sin φ) R_F(cos²φ, Δ², 1) - cos φ Δ/sin φ`
for real `0 < φ < π/2` and `k² sin²φ < 1`, `Δ = √(1 - k² sin²φ)`. -/
private lemma incompleteEllipticE_eq_symmetricEllipticRG_sin {φ k : ℝ} (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2)
    (hk : k ^ 2 * Real.sin φ ^ 2 < 1) :
    incompleteEllipticE φ k =
      ((2 / Real.sin φ : ℝ) : ℂ) *
          symmetricEllipticRG ((Real.cos φ ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * Real.sin φ ^ 2 : ℝ) : ℂ) 1 -
        ((Real.cos φ ^ 2 / Real.sin φ : ℝ) : ℂ) *
          symmetricEllipticRF ((Real.cos φ ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * Real.sin φ ^ 2 : ℝ) : ℂ) 1 -
        ((Real.cos φ * √(1 - k ^ 2 * Real.sin φ ^ 2) / Real.sin φ : ℝ) : ℂ) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hD : 0 < 1 - k ^ 2 * Real.sin φ ^ 2 := by linarith
  have hsc := Real.sin_sq_add_cos_sq φ
  have hkc : 1 - (k : ℂ) ^ 2 * (Real.sin φ : ℂ) ^ 2 ∈ slitPlane := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, ← ofReal_one, ← ofReal_sub]
    exact ofReal_mem_slitPlane.mpr hD
  rw [incompleteEllipticE_eq_symmetricEllipticRG hφ0 hφ1.le hkc]
  have hG := symmetricEllipticRG_scale (l := 1 / Real.sin φ ^ 2) (by positivity)
    ((Real.cos φ ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * Real.sin φ ^ 2 : ℝ) : ℂ) 1
  have hF := symmetricEllipticRF_scale (l := 1 / Real.sin φ ^ 2) (by positivity)
    ((Real.cos φ ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * Real.sin φ ^ 2 : ℝ) : ℂ) 1
  rw [inv_sq_cpow_half hs, mul_one] at hG hF
  have e1 : (((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - 1) =
      ((1 / Real.sin φ ^ 2 : ℝ) : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul]; congr 1; field_simp; linarith
  have e2 : (((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - (k : ℂ) ^ 2) =
      ((1 / Real.sin φ ^ 2 : ℝ) : ℂ) * ((1 - k ^ 2 * Real.sin φ ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← ofReal_sub, ← ofReal_mul]; congr 1; field_simp
  have hsq : ((((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - 1) ^ (1 / 2 : ℂ) *
      (((1 / Real.sin φ ^ 2 : ℝ) : ℂ) - (k : ℂ) ^ 2) ^ (1 / 2 : ℂ) /
        ((1 / Real.sin φ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((Real.cos φ * √(1 - k ^ 2 * Real.sin φ ^ 2) / Real.sin φ : ℝ) : ℂ) := by
    rw [e1, e2, ← ofReal_mul, ← ofReal_mul, Carlson.ofReal_cpow_half (by positivity),
      Carlson.ofReal_cpow_half (by positivity), Carlson.ofReal_cpow_half (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
    have h1 : √(1 / Real.sin φ ^ 2) = 1 / Real.sin φ := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq hs.le]
    rw [h1]
    push_cast
    field_simp
  rw [hsq, e1, e2, hG, hF]
  push_cast
  field_simp

/-- Landen's transformation of `R_F` and `R_G` (Carlson, Theorem 9.5-1 and Exercise 9.5-5) for
DLMF's integrals: for positive `x, y, z, v, w` with `v² + w² = z² + xy`, `vw = z(x + y)/2`. -/
private lemma symmetricElliptic_landen {x y z v w : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hv : 0 < v) (hw : 0 < w) (hv2 : v ^ 2 + w ^ 2 = z ^ 2 + x * y)
    (hvw : v * w = z * ((x + y) / 2)) :
    symmetricEllipticRF ((x ^ 2 : ℝ) : ℂ) ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ) =
        symmetricEllipticRF ((((x + y) / 2) ^ 2 : ℝ) : ℂ) ((v ^ 2 : ℝ) : ℂ) ((w ^ 2 : ℝ) : ℂ) ∧
      2 * symmetricEllipticRG ((x ^ 2 : ℝ) : ℂ) ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ) =
        4 * symmetricEllipticRG ((((x + y) / 2) ^ 2 : ℝ) : ℂ) ((v ^ 2 : ℝ) : ℂ) ((w ^ 2 : ℝ) : ℂ) -
          x * y * symmetricEllipticRF ((x ^ 2 : ℝ) : ℂ) ((y ^ 2 : ℝ) : ℂ)
              ((z ^ 2 : ℝ) : ℂ) - z := by
  have sl : ∀ {r : ℝ}, 0 < r → ((r ^ 2 : ℝ) : ℂ) ∈ slitPlane := fun hr =>
    ofReal_mem_slitPlane.mpr (by positivity)
  have hu : 0 < (x + y) / 2 := by positivity
  rw [symmetricEllipticRF_eq_carlsonRF (sl hx) (sl hy) (sl hz),
    symmetricEllipticRF_eq_carlsonRF (sl hu) (sl hv) (sl hw),
    symmetricEllipticRG_eq_carlsonRG (sl hx) (sl hy) (sl hz),
    symmetricEllipticRG_eq_carlsonRG (sl hu) (sl hv) (sl hw)]
  exact ⟨Carlson.carlsonRF_landen hx hy hz hv hw hv2 hvw,
    Carlson.carlsonRG_landen hx hy hz hv hw hv2 hvw⟩

/-- DLMF 19.8.18–19.8.19 (descending Gauss transformation): for real `0 < k < 1` and
`0 < φ < π/2`, with `k₁ = (1 - k')/(1 + k')`, `Δ = √(1 - k² sin²φ)` and
`sin ψ₁ = (1 + k') sin φ/(1 + Δ)`:
`F(φ, k) = (1 + k₁)F(ψ₁, k₁)` and `E(φ, k) = (1 + k')E(ψ₁, k₁) - k'F(φ, k) + (1 - Δ) cot φ`. -/
@[dlmf 19.8.E18, dlmf 19.8.E19]
theorem incompleteElliptic_gauss {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) :
    let kp := Real.sqrt (1 - k ^ 2)
    let k₁ := (1 - kp) / (1 + kp)
    let Δ := Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)
    let ψ₁ := Real.arcsin ((1 + kp) * Real.sin φ / (1 + Δ))
    incompleteEllipticF φ k = (1 + k₁ : ℝ) * incompleteEllipticF ψ₁ k₁ ∧
      incompleteEllipticE φ k = (1 + kp : ℝ) * incompleteEllipticE ψ₁ k₁ - kp *
          incompleteEllipticF φ k +
        ((1 - Δ) * Real.cot φ : ℝ) := by
  intro kp k₁ Δ ψ₁
  set s := Real.sin φ with hsdef
  set c := Real.cos φ with hcdef
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hs1 : s < 1 := by nlinarith
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hkp2 : kp ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by linarith)
  have hkp0 : 0 < kp := Real.sqrt_pos.mpr (by linarith)
  have hkp1 : kp < 1 := by nlinarith
  have hD0 : 0 < 1 - k ^ 2 * s ^ 2 := by nlinarith
  have hΔ2 : Δ ^ 2 = 1 - k ^ 2 * s ^ 2 := Real.sq_sqrt hD0.le
  have hΔ0 : 0 < Δ := Real.sqrt_pos.mpr hD0
  have hΔkp : kp ≤ Δ := by nlinarith
  set a := (1 + kp) * s / (1 + Δ) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [hadef, div_lt_one (by linarith)]; nlinarith
  have hk10 : 0 ≤ k₁ := div_nonneg (by linarith) (by linarith)
  have hk11 : k₁ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hsinψ : Real.sin ψ₁ = a := Real.sin_arcsin (by linarith) ha1.le
  have hcosψ : Real.cos ψ₁ ^ 2 = 1 - a ^ 2 := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith)]
  have hψ0 : 0 < ψ₁ := Real.arcsin_pos.mpr ha0
  have hψ1 : ψ₁ < π / 2 := Real.arcsin_lt_pi_div_two.mpr ha1
  set C1 := 1 - a ^ 2 with hC1def
  set D1 := 1 - k₁ ^ 2 * a ^ 2 with hD1def
  have hC1 : 0 < C1 := by nlinarith
  have hD1 : 0 < D1 := by nlinarith [mul_le_mul hk11.le ha1.le ha0.le zero_le_one]
  set u := (Δ + 1) / 2 with hudef
  have hu : 0 < u := by positivity
  have hua : u * a = (1 + kp) * s / 2 := by rw [hudef, hadef]; field_simp; ring
  have hk₁ : k₁ * (1 + kp) = 1 - kp := by simp only [k₁]; field_simp
  have huka : u * (k₁ * a) = (1 - kp) * s / 2 := by
    rw [show u * (k₁ * a) = k₁ * (u * a) by ring, hua]; linear_combination (s / 2) * hk₁
  -- Landen data
  set v := u * √C1 with hvdef
  set w := u * √D1 with hwdef
  have hv : 0 < v := by positivity
  have hw : 0 < w := by positivity
  have hv2' : v ^ 2 = u ^ 2 * C1 := by rw [hvdef, mul_pow, Real.sq_sqrt hC1.le]
  have hw2' : w ^ 2 = u ^ 2 * D1 := by rw [hwdef, mul_pow, Real.sq_sqrt hD1.le]
  have hsum : v ^ 2 + w ^ 2 = c ^ 2 + Δ * 1 := by
    rw [hv2', hw2', hC1def, hD1def]
    have e1 : u ^ 2 * a ^ 2 = ((1 + kp) * s / 2) ^ 2 := by rw [← hua]; ring
    have e2 : u ^ 2 * (k₁ ^ 2 * a ^ 2) = ((1 - kp) * s / 2) ^ 2 := by rw [← huka]; ring
    have e3 : u ^ 2 * (1 - a ^ 2) + u ^ 2 * (1 - k₁ ^ 2 * a ^ 2) =
        2 * u ^ 2 - u ^ 2 * a ^ 2 - u ^ 2 * (k₁ ^ 2 * a ^ 2) := by ring
    rw [e3, e1, e2, hudef]
    linear_combination (1 / 2 : ℝ) * hΔ2 - hsc - (s ^ 2 / 2) * hkp2
  have hprod : C1 * D1 = (c / u) ^ 2 := by
    have e1 : u ^ 2 * C1 = u ^ 2 - ((1 + kp) * s / 2) ^ 2 := by rw [hC1def, ← hua]; ring
    have e2 : u ^ 2 * D1 = u ^ 2 - ((1 - kp) * s / 2) ^ 2 := by rw [hD1def, ← huka]; ring
    have e3 : (u ^ 2 * C1) * (u ^ 2 * D1) = (u * c) ^ 2 := by
      rw [e1, e2, hudef]
      linear_combination (-(Δ + 1) ^ 2 / 4) * hsc +
        ((Δ ^ 2 + 4 * Δ - kp ^ 2 * s ^ 2 + s ^ 2 + 3) / 16) * hΔ2 +
        (-(Δ ^ 2 + 4 * Δ - kp ^ 2 * s ^ 2 + s ^ 2 + 3) / 16 * s ^ 2) * hkp2
    have hu2 : u ^ 2 ≠ 0 := by positivity
    have h4 := mul_left_cancel₀ hu2
      (show u ^ 2 * (C1 * D1 * u ^ 2) = u ^ 2 * c ^ 2 by linear_combination e3)
    rw [div_pow, eq_div_iff hu2]
    linarith
  have hCD : √C1 * √D1 = c / u := by
    rw [← Real.sqrt_mul hC1.le, hprod, Real.sqrt_sq (by positivity)]
  have hvw : v * w = c * ((Δ + 1) / 2) := by
    rw [hvdef, hwdef, ← hudef, show u * √C1 * (u * √D1) = u * u * (√C1 * √D1) by ring, hCD]
    field_simp
  obtain ⟨hLF, hLG⟩ := symmetricElliptic_landen hΔ0 one_pos hc hv hw hsum hvw
  simp only [hv2', hw2', one_pow, ofReal_one, mul_one, ofReal_mul] at hLF hLG
  -- scaling
  have hFs := symmetricEllipticRF_scale (l := u ^ 2) (by positivity) 1 (C1 : ℂ) (D1 : ℂ)
  have hGs := symmetricEllipticRG_scale (l := u ^ 2) (by positivity) 1 (C1 : ℂ) (D1 : ℂ)
  rw [mul_one, Carlson.ofReal_cpow_half (by positivity), Real.sqrt_sq hu.le] at hFs hGs
  have eF1 : symmetricEllipticRF 1 (C1 : ℂ) (D1 : ℂ) = symmetricEllipticRF (C1 : ℂ) (D1 : ℂ) 1 :=
    (symmetricEllipticRF_comm_left _ _ _).trans (symmetricEllipticRF_comm_right _ _ _)
  have eG1 : symmetricEllipticRG 1 (C1 : ℂ) (D1 : ℂ) = symmetricEllipticRG (C1 : ℂ) (D1 : ℂ) 1 :=
    (symmetricEllipticRG_comm_left _ _ _).trans (symmetricEllipticRG_comm_right _ _ _)
  rw [hFs, eF1] at hLF
  rw [← hudef, hGs, eG1, hLF] at hLG
  have eF0 : symmetricEllipticRF ((c ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * s ^ 2 : ℝ) : ℂ) 1 =
      symmetricEllipticRF ((Δ ^ 2 : ℝ) : ℂ) 1 ((c ^ 2 : ℝ) : ℂ) := by
    rw [hΔ2]; exact (symmetricEllipticRF_comm_left _ _ _).trans
        (symmetricEllipticRF_comm_right _ _ _)
  have eG0 : symmetricEllipticRG ((c ^ 2 : ℝ) : ℂ) ((1 - k ^ 2 * s ^ 2 : ℝ) : ℂ) 1 =
      symmetricEllipticRG ((Δ ^ 2 : ℝ) : ℂ) 1 ((c ^ 2 : ℝ) : ℂ) := by
    rw [hΔ2]; exact (symmetricEllipticRG_comm_left _ _ _).trans
        (symmetricEllipticRG_comm_right _ _ _)
  have hF0 := incompleteEllipticF_eq_sin_mul_symmetricEllipticRF (k := k) hφ0 hφ1.le
  have hE0 := incompleteEllipticE_eq_symmetricEllipticRG_sin (k := k) hφ0 hφ1 (by linarith)
  have hF1 := incompleteEllipticF_eq_sin_mul_symmetricEllipticRF (k := k₁) hψ0 hψ1.le
  have hE1 := incompleteEllipticE_eq_symmetricEllipticRG_sin (k := k₁) hψ0 hψ1
    (by have h := hD1; rw [hD1def] at h; rw [hsinψ]; linarith)
  have hcosψ' : Real.cos ψ₁ = √C1 := Real.cos_arcsin _
  rw [hsinψ, hcosψ, ← hD1def] at hF1 hE1
  rw [hcosψ'] at hE1
  rw [eF0, hLF] at hF0
  rw [eF0, eG0, hLF] at hE0
  have hΔdef : √(1 - k ^ 2 * s ^ 2) = Δ := rfl
  rw [← hsdef] at hF0
  rw [← hsdef, ← hcdef, hΔdef] at hE0
  have hG0 : symmetricEllipticRG ((Δ ^ 2 : ℝ) : ℂ) 1 ((c ^ 2 : ℝ) : ℂ) =
      (4 * ((u : ℂ) * symmetricEllipticRG (C1 : ℂ) (D1 : ℂ) 1) -
        (Δ : ℂ) * ((u : ℂ)⁻¹ * symmetricEllipticRF (C1 : ℂ) (D1 : ℂ) 1) - c) / 2 := by
    linear_combination hLG / 2
  rw [hG0] at hE0
  have hkey : s * u⁻¹ = (1 + k₁) * a := by
    field_simp
    linear_combination (-(1 + k₁)) * hua - (s / 2) * hk₁
  have hA : 4 * u / s = 2 * (1 + kp) / a := by
    field_simp
    linear_combination 4 * hua
  have hB : (Δ + c ^ 2) / (s * u) = (1 + kp) * C1 / a + kp * s / u := by
    rw [hC1def, hadef, hudef]
    have h1Δ : 1 + Δ ≠ 0 := by positivity
    field_simp
    linear_combination (1 + Δ) * (2 * hsc - hΔ2 + s ^ 2 * hkp2)
  have hC : (1 + kp) * (√C1 * √D1) / a = 2 * c / s := by
    rw [hCD]
    have := ha0.ne'
    have := hu.ne'
    have := hs.ne'
    have h1Δ : 1 + Δ ≠ 0 := by positivity
    rw [hadef, hudef]
    field_simp
    ring
  have hA' : (4 * u / s : ℂ) = 2 * (1 + kp) / a := by exact_mod_cast hA
  have hB' : ((Δ + c ^ 2) / (s * u) : ℂ) = (1 + kp) * C1 / a + kp * s / u := by
    exact_mod_cast hB
  have hC' : ((1 + kp) * ((√C1 : ℝ) * (√D1 : ℝ)) / a : ℂ) = 2 * c / s := by exact_mod_cast hC
  have hF : incompleteEllipticF φ k = ((1 + k₁ : ℝ) : ℂ) * incompleteEllipticF ψ₁ k₁ := by
    rw [hF0, hF1, ← mul_assoc, ← mul_assoc, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul, hkey]
  refine ⟨hF, ?_⟩
  rw [hE0, hE1, hF0, Real.cot_eq_cos_div_sin, ← hsdef, ← hcdef]
  push_cast
  linear_combination symmetricEllipticRG (C1 : ℂ) (D1 : ℂ) 1 * hA' -
    symmetricEllipticRF (C1 : ℂ) (D1 : ℂ) 1 * hB' + hC'

/-- The angle facts behind the ascending Landen transformation: for `0 < k < 1` and
`0 < φ < π/2`, with `θ = arcsin(k sin φ)`, `sin φ, cos φ, 1 - k² sin² φ > 0`,
`cos(φ + θ) = cos φ √(1 - k² sin² φ) - k sin² φ` and `0 < θ < π/2`. -/
private lemma landen_ascending_angle_facts {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    0 < Real.sin φ ∧ 0 < Real.cos φ ∧ 0 < 1 - k ^ 2 * Real.sin φ ^ 2 ∧
      Real.cos (φ + Real.arcsin (k * Real.sin φ)) =
        Real.cos φ * √(1 - k ^ 2 * Real.sin φ ^ 2) - k * Real.sin φ ^ 2 ∧
      0 < Real.arcsin (k * Real.sin φ) ∧ Real.arcsin (k * Real.sin φ) < π / 2 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hs1 : Real.sin φ < 1 := by nlinarith
  have hks0 : 0 < k * Real.sin φ := by positivity
  have hks1 : k * Real.sin φ < 1 := by nlinarith
  refine ⟨hs, hc, by nlinarith, ?_, Real.arcsin_pos.mpr hks0,
    Real.arcsin_lt_pi_div_two.mpr hks1⟩
  rw [Real.cos_add, Real.sin_arcsin (by linarith) hks1.le, Real.cos_arcsin,
    show 1 - (k * Real.sin φ) ^ 2 = 1 - k ^ 2 * Real.sin φ ^ 2 by ring]
  ring

/-- The polynomial identities behind the ascending Landen transformation: with
`s² + c² = 1`, `Δ² = 1 - k²s²`, `A = (1 - cΔ + ks²)/2`, `B = (1 + cΔ - ks²)/2` and
`u = (c + Δ)/2`, four relations between `u`, `A` and `B` hold. -/
private lemma landen_ascending_identities {s c Δ k u A B : ℝ} (hsc : s ^ 2 + c ^ 2 = 1)
    (hΔ2 : Δ ^ 2 = 1 - k ^ 2 * s ^ 2) (hu : u = (c + Δ) / 2)
    (hA : A = (1 - c * Δ + k * s ^ 2) / 2) (hB : B = (1 + c * Δ - k * s ^ 2) / 2) :
    u ^ 2 * ((1 + k) ^ 2 - 4 * k * A) = B ^ 2 * (1 + k) ^ 2 ∧
      4 * u ^ 2 * A = B * s ^ 2 * (1 + k) ^ 2 ∧
      2 * c * (c + Δ) * A = s ^ 2 * (1 + k) * ((1 + k) * B - (1 - k) * A) ∧
      u ^ 2 * (2 * (1 + k) ^ 2 - 4 * k * A) = (1 + c * Δ) * B * (1 + k) ^ 2 := by
  subst hu hA hB
  have h1 : ((c + Δ) / 2) ^ 2 * ((1 + k) ^ 2 - 4 * k * ((1 - c * Δ + k * s ^ 2) / 2)) =
      ((1 + c * Δ - k * s ^ 2) / 2) ^ 2 * (1 + k) ^ 2 := by
    linear_combination
      (-(Δ ^ 2 * k ^ 2 - 2 * Δ ^ 2 * k + Δ ^ 2 - 2 * Δ * c * k + 2 * k ^ 2 * s ^ 2 - k ^ 2 - 1)
        / 4) * hsc +
      (-(-2 * Δ * c * k + k ^ 2 * s ^ 2 + 2 * k * s ^ 2 - 2 * k - s ^ 2) / 4) * hΔ2
  have h2 : 4 * ((c + Δ) / 2) ^ 2 * ((1 - c * Δ + k * s ^ 2) / 2) =
      (1 + c * Δ - k * s ^ 2) / 2 * s ^ 2 * (1 + k) ^ 2 := by
    linear_combination ((-2 * Δ ^ 2 - Δ * c + k * s ^ 2 + 1) / 2) * hsc +
      ((-Δ * c + k * s ^ 2 + 2 * s ^ 2 - 1) / 2) * hΔ2
  have h3 : 2 * c * (c + Δ) * ((1 - c * Δ + k * s ^ 2) / 2) = s ^ 2 * (1 + k) *
      ((1 + k) * ((1 + c * Δ - k * s ^ 2) / 2) - (1 - k) * ((1 - c * Δ + k * s ^ 2) / 2)) := by
    linear_combination (-Δ ^ 2 - Δ * c + k * s ^ 2 + 1) * hsc + ((s - 1) * (s + 1)) * hΔ2
  have h4 : ((c + Δ) / 2) ^ 2 * (2 * (1 + k) ^ 2 - 4 * k * ((1 - c * Δ + k * s ^ 2) / 2)) =
      (1 + c * Δ) * ((1 + c * Δ - k * s ^ 2) / 2) * (1 + k) ^ 2 := by
    linear_combination
      (-(Δ ^ 2 * k ^ 2 + Δ ^ 2 - Δ * c * k + k ^ 2 * s ^ 2 - k ^ 2 - k - 1) / 2) * hsc +
      ((Δ * c * k + k + s ^ 2) / 2) * hΔ2
  exact ⟨h1, h2, h3, h4⟩

/-- The coefficient identities that turn Landen's transformation of `R_F`, `R_G` into the
ascending Landen transformation of `F` and `E`, in terms of `s = sin φ`, `c = cos φ`,
`s₂ = sin φ₂`, `c₂ = cos φ₂`, `u = (c + Δ)/2` and `μ = u/√B`. -/
private lemma landen_ascending_coefficients {s c Δ k μ s₂ c₂ u A B : ℝ} (hs : 0 < s)
    (hs₂ : 0 < s₂) (hc₂ : 0 < c₂) (hμ : 0 < μ) (hu : 0 < u) (hB : 0 < B) (hk0 : 0 < k)
    (hμ2 : μ ^ 2 = u ^ 2 / B) (hs22 : s₂ ^ 2 = A) (hc22 : c₂ ^ 2 = B)
    (I2 : 4 * u ^ 2 * A = B * s ^ 2 * (1 + k) ^ 2)
    (I3 : 2 * c * (c + Δ) * A = s ^ 2 * (1 + k) * ((1 + k) * B - (1 - k) * A))
    (hBdef : B = (1 + c * Δ - k * s ^ 2) / 2) :
    s * μ⁻¹ = 2 / (1 + k) * s₂ ∧ 4 * μ / s = 2 * (1 + k) / s₂ ∧
      (c * Δ + c ^ 2) * μ⁻¹ / s = (1 + k) * B / s₂ - (1 - k) * s₂ ∧
      (1 + c * Δ) / s = (1 + k) * (c₂ * (B / u)) / s₂ + k * s := by
  have hK : 2 * s₂ * μ = s * (1 + k) := by
    rw [← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, hμ2,
      hs22, mul_pow]
    field_simp
    linear_combination I2
  have hK2 : 2 * u * s₂ = s * (1 + k) * c₂ := by
    rw [← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, mul_pow,
      mul_pow, hs22, hc22]
    linear_combination I2
  have hμi : μ⁻¹ = 2 * s₂ / (s * (1 + k)) := by
    rw [← hK]; field_simp
  refine ⟨by field_simp; linear_combination -hK, by field_simp; linear_combination 2 * hK, ?_, ?_⟩
  · rw [hμi]
    have key : 2 * (c * Δ + c ^ 2) * s₂ ^ 2 =
        s ^ 2 * (1 + k) * ((1 + k) * B - (1 - k) * s₂ ^ 2) := by
      rw [hs22]; linear_combination I3
    field_simp
    linear_combination key
  · field_simp
    rw [hBdef]
    linear_combination ((1 + c * Δ - k * s ^ 2) / 2) * hK2

/-- The ascending Landen transformation for `0 < φ < π/2`, from Landen's transformation of
`R_F`, `R_G` with the assignment `(cos φ, Δ, 1)`. -/
private theorem incompleteElliptic_landen_ascending_of_lt {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    let k₂ := 2 * Real.sqrt k / (1 + k)
    let φ₂ := (φ + Real.arcsin (k * Real.sin φ)) / 2
    incompleteEllipticF φ k = (2 / (1 + k) : ℝ) * incompleteEllipticF φ₂ k₂ ∧
      incompleteEllipticE φ k = (1 + k : ℝ) * incompleteEllipticE φ₂ k₂ + (1 - k : ℝ) *
          incompleteEllipticF φ₂ k₂ -
        (k * Real.sin φ : ℝ) := by
  intro k₂ φ₂
  obtain ⟨hs, hc, hD0, hcos, hθ0, hθ1⟩ := landen_ascending_angle_facts hk0 hk1 hφ0 hφ1
  set s := Real.sin φ with hsdef
  set c := Real.cos φ with hcdef
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  set Δ := √(1 - k ^ 2 * s ^ 2) with hΔdef
  have hΔ2 : Δ ^ 2 = 1 - k ^ 2 * s ^ 2 := Real.sq_sqrt hD0.le
  have hΔ0 : 0 < Δ := Real.sqrt_pos.mpr hD0
  have hφ₂0 : 0 < φ₂ := by simp only [φ₂]; linarith
  have hφ₂1 : φ₂ < π / 2 := by simp only [φ₂]; linarith
  have hcos2 : Real.cos (2 * φ₂) = c * Δ - k * s ^ 2 := by
    rw [show 2 * φ₂ = φ + Real.arcsin (k * s) by simp only [φ₂]; ring]; exact hcos
  set A := (1 - c * Δ + k * s ^ 2) / 2 with hAdef
  set B := (1 + c * Δ - k * s ^ 2) / 2 with hBdef
  set s₂ := Real.sin φ₂ with hs₂def
  set c₂ := Real.cos φ₂ with hc₂def
  have hs₂ : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi hφ₂0 (by linarith)
  have hc₂ : 0 < c₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ₂1⟩
  have hsc₂ : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ₂
  have hc22 : c₂ ^ 2 = B := by
    have := Real.cos_two_mul φ₂
    rw [hcos2] at this
    rw [hBdef]; linarith
  have hs22 : s₂ ^ 2 = A := by rw [hAdef]; linarith
  have hB : 0 < B := by rw [← hc22]; positivity
  have hA : 0 < A := by rw [← hs22]; positivity
  have hk₂ : k₂ ^ 2 = 4 * k / (1 + k) ^ 2 := by
    simp only [k₂]; rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; ring
  set u := (c + Δ) / 2 with hudef
  have hu : 0 < u := by positivity
  set D2 := 1 - k₂ ^ 2 * s₂ ^ 2 with hD2def
  have hD2' : D2 = 1 - 4 * k * A / (1 + k) ^ 2 := by rw [hD2def, hk₂, hs22]; ring
  have hk1' : (1 + k) ^ 2 ≠ 0 := by positivity
  obtain ⟨h, I2, I3, I4⟩ := landen_ascending_identities hsc hΔ2 hudef hAdef hBdef
  have I1 : u ^ 2 * D2 = B ^ 2 := by
    rw [hD2']
    field_simp
    linear_combination h
  have hD2 : 0 < D2 := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) h]
  have hΔ₂ : √D2 = B / u := by
    rw [show D2 = (B / u) ^ 2 by field_simp; linarith, Real.sqrt_sq (by positivity)]
  set l := u ^ 2 / B with hldef
  have hl : 0 < l := by positivity
  set μ := √l with hμdef
  have hμ : 0 < μ := Real.sqrt_pos.mpr hl
  have hμ2 : μ ^ 2 = l := Real.sq_sqrt hl.le
  set w := μ * (B / u) with hwdef
  have hw : 0 < w := by positivity
  have hv2 : μ ^ 2 + w ^ 2 = 1 ^ 2 + c * Δ := by
    rw [hwdef, mul_pow, hμ2, ← hΔ₂, Real.sq_sqrt hD2.le, hldef, hD2']
    field_simp
    linear_combination I4
  have hvw : μ * w = 1 * ((c + Δ) / 2) := by
    rw [hwdef, ← mul_assoc, ← sq, hμ2, hldef, ← hudef]
    field_simp
  obtain ⟨hLF, hLG⟩ := symmetricElliptic_landen hc hΔ0 one_pos hμ hw hv2 hvw
  have eu : ((c + Δ) / 2) ^ 2 = l * B := by rw [hldef, ← hudef]; field_simp
  have ew : w ^ 2 = l * D2 := by
    rw [hwdef, mul_pow, hμ2, ← hΔ₂, Real.sq_sqrt hD2.le]
  rw [eu, hμ2, ew, hΔ2] at hLF hLG
  simp only [one_pow, ofReal_one, ofReal_mul] at hLF hLG
  have hFs := symmetricEllipticRF_scale hl (B : ℂ) 1 (D2 : ℂ)
  have hGs := symmetricEllipticRG_scale hl (B : ℂ) 1 (D2 : ℂ)
  rw [mul_one, Carlson.ofReal_cpow_half hl.le, ← hμdef,
    symmetricEllipticRF_comm_right (B : ℂ) (D2 : ℂ) 1] at hFs
  rw [mul_one, Carlson.ofReal_cpow_half hl.le, ← hμdef,
    symmetricEllipticRG_comm_right (B : ℂ) (D2 : ℂ) 1] at hGs
  rw [hFs] at hLF
  rw [hGs, hLF] at hLG
  have hF0 := incompleteEllipticF_eq_sin_mul_symmetricEllipticRF (k := k) hφ0 hφ1.le
  have hE0 := incompleteEllipticE_eq_symmetricEllipticRG_sin (k := k) hφ0 hφ1 (by linarith)
  have hF1 := incompleteEllipticF_eq_sin_mul_symmetricEllipticRF (k := k₂) hφ₂0 hφ₂1.le
  have hE1 := incompleteEllipticE_eq_symmetricEllipticRG_sin (k := k₂) hφ₂0 hφ₂1 (by
    have h := hD2; rw [hD2def] at h; linarith)
  rw [← hs₂def, ← hc₂def, hc22, ← hD2def] at hF1 hE1
  rw [← hsdef, ← hcdef] at hF0 hE0
  rw [hLF] at hF0
  rw [hΔ₂] at hE1
  obtain ⟨hcoef, hG', hF', hC'⟩ := landen_ascending_coefficients hs hs₂ hc₂ hμ hu hB hk0
    (hμ2.trans hldef) hs22 hc22 I2 I3 hBdef
  constructor
  · rw [hF0, hF1, ← mul_assoc, ← mul_assoc, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul, hcoef]
  rw [hE0, hE1, hF1, ← hΔdef]
  have hGc : (4 * μ / s : ℂ) = 2 * (1 + k) / s₂ := by exact_mod_cast hG'
  have hFc : ((c * Δ + c ^ 2) * (μ : ℂ)⁻¹ / s : ℂ) = (1 + k) * B / s₂ - (1 - k) * s₂ := by
    exact_mod_cast hF'
  have hCc : ((1 + c * Δ) / s : ℂ) = (1 + k) * (c₂ * (B / u)) / s₂ + k * s := by
    exact_mod_cast hC'
  push_cast at hLF hLG ⊢
  linear_combination (1 / (s : ℂ)) * hLG - ((c : ℂ) ^ 2 / s) * hLF +
    symmetricEllipticRG (B : ℂ) (D2 : ℂ) 1 * hGc -
        symmetricEllipticRF (B : ℂ) (D2 : ℂ) 1 * hFc - hCc

/-- For real `k` with `k² < 1`, `φ ↦ ∫₀^φ (1 - k² sin²θ)^e dθ` is continuous. -/
private lemma continuous_integral_one_sub_sq_mul_sin_sq_cpow {k : ℝ} (hk : k ^ 2 < 1) (e : ℂ) :
    Continuous fun φ : ℝ =>
      ∫ θ in (0 : ℝ)..φ, (1 - (k : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ e := by
  have hc : Continuous fun θ : ℝ => (1 - (k : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) ^ e := by
    refine continuous_iff_continuousAt.2 fun θ => ?_
    refine (continuousAt_cpow_const ?_).comp (f := fun θ : ℝ =>
      1 - (k : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2) (by fun_prop)
    have h1 : 1 - (k : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 = ((1 - k ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]
    exact ofReal_mem_slitPlane.mpr (by nlinarith [Real.sin_sq_le_one θ, sq_nonneg k])
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

/-- Two functions continuous at `b` that agree on `(a, b)` agree at `b`. -/
private lemma eq_of_continuousAt_of_eqOn_Ioo {f g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousAt f b) (hg : ContinuousAt g b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    f b = g b := by
  have h1 : Tendsto f (𝓝[<] b) (𝓝 (f b)) := hf.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[<] b) (𝓝 (g b)) :=
    (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx => (h x hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- DLMF 19.8.16–19.8.17 (ascending Landen transformation): for real `0 < k < 1`
and `0 < φ ≤ π/2`, with `k₂ = 2√k/(1 + k)` and `2φ₂ = φ + arcsin(k sin φ)`:
`F(φ, k) = (2/(1 + k))F(φ₂, k₂)` and
`E(φ, k) = (1 + k)E(φ₂, k₂) + (1 - k)F(φ₂, k₂) - k sin φ`. -/
@[dlmf 19.8.E16, dlmf 19.8.E17]
theorem incompleteElliptic_landen_ascending {k φ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ ≤ π / 2) :
    let k₂ := 2 * Real.sqrt k / (1 + k)
    let φ₂ := (φ + Real.arcsin (k * Real.sin φ)) / 2
    incompleteEllipticF φ k = (2 / (1 + k) : ℝ) * incompleteEllipticF φ₂ k₂ ∧
      incompleteEllipticE φ k = (1 + k : ℝ) * incompleteEllipticE φ₂ k₂ + (1 - k : ℝ) *
          incompleteEllipticF φ₂ k₂ -
        (k * Real.sin φ : ℝ) := by
  intro k₂ φ₂
  rcases hφ1.lt_or_eq with h | h
  · exact incompleteElliptic_landen_ascending_of_lt hk0 hk1 hφ0 h
  have hk : k ^ 2 < 1 := by nlinarith
  have hk₂ : k₂ ^ 2 < 1 := by
    simp only [k₂]
    rw [div_pow, mul_pow, Real.sq_sqrt hk0.le, div_lt_one (by positivity)]
    nlinarith
  have hFc := continuous_integral_one_sub_sq_mul_sin_sq_cpow hk (-(1 / 2 : ℂ))
  have hEc := continuous_integral_one_sub_sq_mul_sin_sq_cpow hk (1 / 2 : ℂ)
  have hFc₂ := continuous_integral_one_sub_sq_mul_sin_sq_cpow hk₂ (-(1 / 2 : ℂ))
  have hEc₂ := continuous_integral_one_sub_sq_mul_sin_sq_cpow hk₂ (1 / 2 : ℂ)
  have hψ : Continuous fun x : ℝ => (x + Real.arcsin (k * Real.sin x)) / 2 := by fun_prop
  have hpi : (0 : ℝ) < π / 2 := by positivity
  subst h
  constructor
  · refine eq_of_continuousAt_of_eqOn_Ioo (f := fun x : ℝ => incompleteEllipticF x k)
      (g := fun x : ℝ => ((2 / (1 + k) : ℝ) : ℂ) *
        incompleteEllipticF ((x + Real.arcsin (k * Real.sin x)) / 2 : ℝ) k₂) hpi ?_ ?_
      (fun x hx => (incompleteElliptic_landen_ascending_of_lt hk0 hk1 hx.1 hx.2).1)
    · simp only [incompleteEllipticF_ofReal_eq_integral]; exact hFc.continuousAt
    · simp only [incompleteEllipticF_ofReal_eq_integral]
      exact (continuous_const.mul (hFc₂.comp hψ)).continuousAt
  · refine eq_of_continuousAt_of_eqOn_Ioo (f := fun x : ℝ => incompleteEllipticE x k)
      (g := fun x : ℝ => ((1 + k : ℝ) : ℂ) *
        incompleteEllipticE ((x + Real.arcsin (k * Real.sin x)) / 2 : ℝ) k₂ + ((1 - k : ℝ) : ℂ) *
        incompleteEllipticF ((x + Real.arcsin (k * Real.sin x)) / 2 : ℝ) k₂ -
            ((k * Real.sin x : ℝ) : ℂ))
      hpi ?_ ?_ (fun x hx => (incompleteElliptic_landen_ascending_of_lt hk0 hk1 hx.1 hx.2).2)
    · simp only [incompleteEllipticE_ofReal_eq_integral]; exact hEc.continuousAt
    · simp only [incompleteEllipticF_ofReal_eq_integral, incompleteEllipticE_ofReal_eq_integral]
      exact ((continuous_const.mul (hEc₂.comp hψ)).add (continuous_const.mul (hFc₂.comp hψ))
        |>.sub (by fun_prop)).continuousAt

/-- DLMF 19.8.20–19.8.21: for real `0 < k < 1`, `0 < φ < π/2` and real `α² ≠ 0`
with `α² ≠ c = csc²φ`, with `ρ = √(1 - k²/α²)` (pure imaginary if `0 < α² < k²`),
`α₁² = α²(1 + ρ)²/(1 + k')²` and the Gauss data of 19.8.18:
`ρΠ(φ, α², k) = (4/(1 + k'))Π(ψ₁, α₁², k₁) + (ρ - 1)F(φ, k) - R_C(c - 1, c - α²)`. -/
@[dlmf 19.8.E20, dlmf 19.8.E21]
theorem incompleteEllipticPi_gauss {k φ α2 : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < π / 2) (hα0 : α2 ≠ 0) (hαc : α2 ≠ 1 / Real.sin φ ^ 2) :
    let kp := Real.sqrt (1 - k ^ 2)
    let k₁ := (1 - kp) / (1 + kp)
    let Δ := Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)
    let ψ₁ := Real.arcsin ((1 + kp) * Real.sin φ / (1 + Δ))
    let c := 1 / Real.sin φ ^ 2
    let ρ : ℂ := (1 - ((k ^ 2 / α2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
    let α12 : ℂ := α2 * (1 + ρ) ^ 2 / (1 + kp) ^ 2
    ρ * incompleteEllipticPi φ α2 k = (4 / (1 + kp) : ℝ) * incompleteEllipticPi ψ₁ α12 k₁ +
      (ρ - 1) * incompleteEllipticF φ k - symmetricEllipticRC (c - 1 : ℝ) (c - α2 : ℝ) := by
  sorry

end DLMF.EllipticIntegrals
