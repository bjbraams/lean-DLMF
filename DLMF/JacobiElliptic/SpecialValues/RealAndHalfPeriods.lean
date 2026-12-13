/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import DLMF.Elliptic.Basic.Amplitude
public import DLMF.JacobiElliptic.Basic.Definitions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.JacobiElliptic.SpecialValues.ThetaValues
import DLMF.Elliptic.JacobiIdentities
import DLMF.JacobiElliptic.Derivatives.ThetaWronskians
import DLMF.JacobiElliptic.ElementaryIdentities
import DLMF.JacobiElliptic.Addition.SymmetricAndThreePoint
import DLMF.JacobiElliptic.Addition.ThetaAndQuotients
import DLMF.JacobiElliptic.AnalyticProperties
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.SeriesAndZeros
import DLMF.Elliptic.Complete
import Carlson.Elliptic.Addition
import Mathlib.Analysis.ODE.ExistUnique
import DLMF.JacobiElliptic.Basic.Properties
import DLMF.Elliptic.Basic.Jacobi
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import DLMF.JacobiElliptic.SpecialValues.RealBridges

/-!
# Half-period values of the Jacobian functions

The values at the corner half periods of Table 22.5.2 and the limits of `K` and `K'` in
DLMF §22.5(ii). The bridges to the real-variable `sn, cn, dn` and the remaining entries of
Table 22.5.2 live in `DLMF.JacobiElliptic.SpecialValues.RealBridges`.

## Main definitions

* `IsPosReal`: positive real numbers.

## Main results

* `jacobiSnCnDn_half_completeEllipticK_add_I_mul_completeEllipticKPrime`,
  `jacobiSnCnDn_three_halves_completeEllipticK_add_I_mul_completeEllipticKPrime`: Table 22.5.2
  at `(K + iK')/2` and `3(K + iK')/2`.
* `tendsto_completeEllipticK_zero`, `tendsto_completeEllipticKPrime_one`: `K(k) → π/2` as `k → 0+`
  and `K'(k) → π/2` as `k → 1-`.
* `tendsto_norm_completeEllipticKPrime_zero`, `tendsto_norm_completeEllipticK_one`: `K'(k) → ∞` as
  `k → 0+` and `K(k) → ∞` as `k → 1-`.

## Implementation notes

The real bridges are proved by ODE uniqueness. In Table 22.5.2 the squares follow from
Table 22.4.3 and the addition theorem, and the principal square roots are selected by the
identity theorem in `k` from the real case `0 < k < 1`; the `iK'/2` values use Jacobi's
imaginary transformation. The divergence of `K` and `K'` follows from
`K(1 - δ²) ≥ log(π/(2δ))/√2`.
-/

public section

open Complex DLMF.Elliptic Filter

open scoped Real Topology

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals.Real

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-- `k + k' ≠ -1`, so `1 + k + k' ≠ 0`. -/
private lemma one_add_add_jacobiComodulus_ne_zero {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    1 + k + jacobiComodulus k ≠ 0 := fun h => by
  have := congrArg re h
  simp only [add_re, one_re, zero_re] at this
  linarith [hk.1, re_jacobiComodulus_pos hk]

/-- Positive reals. -/
@[expose]
def IsPosReal (a : ℂ) : Prop := a.im = 0 ∧ 0 < a.re

/-- The defining condition of `IsPosReal`. -/
theorem isPosReal_iff (a : ℂ) :
    IsPosReal a ↔ a.im = 0 ∧ 0 < a.re := Iff.rfl

/-- Positive reals (as complex numbers) are closed under multiplication. -/
private lemma isPosReal_mul {a b : ℂ} (ha : IsPosReal a) (hb : IsPosReal b) :
    IsPosReal (a * b) := by
  unfold IsPosReal at *; simp [mul_re, mul_im, ha.1, hb.1, mul_pos ha.2 hb.2]

/-- Positive reals (as complex numbers) are closed under addition. -/
private lemma isPosReal_add {a b : ℂ} (ha : IsPosReal a) (hb : IsPosReal b) :
    IsPosReal (a + b) := by
  unfold IsPosReal at *; simp [ha.1, hb.1]; linarith [ha.2, hb.2]

/-- Positive reals (as complex numbers) are closed under inversion. -/
private lemma isPosReal_inv {a : ℂ} (ha : IsPosReal a) : IsPosReal a⁻¹ := by
  unfold IsPosReal at *
  have h0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  refine ⟨by simp [inv_im, ha.1], ?_⟩
  rw [inv_re]; exact div_pos ha.2 (normSq_pos.mpr h0)

/-- Positive reals (as complex numbers) are closed under division. -/
private lemma isPosReal_div {a b : ℂ} (ha : IsPosReal a) (hb : IsPosReal b) :
    IsPosReal (a / b) := by
  rw [div_eq_mul_inv]; exact isPosReal_mul ha (isPosReal_inv hb)

/-- A positive real raised to a real power is a positive real. -/
private lemma isPosReal_cpow_ofReal {a : ℂ} (ha : IsPosReal a) (c : ℝ) : IsPosReal
    (a ^ (c : ℂ)) := by
  have e : a = (a.re : ℂ) := by apply Complex.ext <;> simp [ha.1]
  rw [e, ← ofReal_cpow ha.2.le]
  exact ⟨ofReal_im _, by rw [ofReal_re]; exact Real.rpow_pos_of_pos ha.2 _⟩

/-- `1` is a positive real. -/
private lemma isPosReal_one : IsPosReal 1 := ⟨by simp, by simp⟩

/-- A real `x > 0`, viewed as a complex number, is a positive real. -/
private lemma isPosReal_ofReal {x : ℝ} (hx : 0 < x) : IsPosReal (x : ℂ) := ⟨ofReal_im _, by simpa⟩

/-- For real `0 < x < 1`, the complementary modulus of `x` is a positive real. -/
private lemma isPosReal_jacobiComodulus {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    IsPosReal (jacobiComodulus x) := by
  have : (1 - (x : ℂ) ^ 2) = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [jacobiComodulus, this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact isPosReal_cpow_ofReal (isPosReal_ofReal (by nlinarith)) _

/-- `Re (a + ib) = Re a` when `b` is a positive real. -/
private lemma re_add_I_mul_of_isPosReal {a b : ℂ} (hb : IsPosReal b) :
    (a + I * b).re = a.re := by
  simp [hb.1]

/-- The values at `(K + iK')/2` from the addition theorem, in terms of the half-period values. -/
private lemma jacobi_completeEllipticK_add_I_mul_completeEllipticKPrime_div_two {k : ℂ}
    (hk : k ∈ jacobiModulusDomain) :
    let κ := jacobiComodulus k
    let S := (1 + κ) ^ (-(1 / 2) : ℂ)
    let Q := k ^ (-(1 / 2) : ℂ)
    let A := (1 + k) ^ (1 / 2 : ℂ)
    let D := κ ^ (1 / 2 : ℂ)
    jacobiSn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k =
        S * Q * (1 + k) * (1 + κ) / (1 + k + κ) + I * (S * Q * κ * (1 + κ) / (1 + k + κ)) ∧
      jacobiCn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k =
        S * D * A * Q * (1 + κ) / (1 + k + κ) - I * (S * D * A * Q * (1 + κ) / (1 + k + κ)) ∧
      jacobiDn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k =
        D * A * (1 + κ) / (1 + k + κ) - I * (D * A * k / (1 + k + κ)) := by
  intro κ S Q A D
  obtain ⟨s1, -, d1⟩ := jacobiSnCnDn_half_completeEllipticK hk
  obtain ⟨-, -, hc1⟩ := jacobi_completeEllipticK_div_two_relations hk
  obtain ⟨s2, c2, d2⟩ := jacobiSnCnDn_half_I_mul_completeEllipticKPrime hk
  have hu := isJacobiRegular_completeEllipticK_div_two hk .n
  have hv := isJacobiRegular_n_I_mul_completeEllipticKPrime_div_two hk
  have e : (completeEllipticK k + I * completeEllipticKPrime k) / 2 =
      completeEllipticK k / 2 + I * completeEllipticKPrime k / 2 := by ring
  have hk0 : k ≠ 0 := fun h => by have := hk.1; rw [h] at this; simp at this
  have hre1 : 0 < (1 + κ).re := by simp only [add_re, one_re]; linarith [re_jacobiComodulus_pos hk]
  have h1κ : 1 + κ ≠ 0 := fun h => by rw [h] at hre1; simp at hre1
  have hSS : S ^ 2 * (1 + κ) = 1 := by
    simp only [S]; rw [cpow_neg_one_half_sq]; field_simp
  have hQQ : Q ^ 2 * k = 1 := by simp only [Q]; rw [cpow_neg_one_half_sq]; field_simp
  have hAA : A ^ 2 = 1 + k := Carlson.cpow_half_sq _
  have hDD : D ^ 2 = κ := Carlson.cpow_half_sq _
  have hκκ : κ ^ 2 = 1 - k ^ 2 := jacobiComodulus_sq k
  have hI : I ^ 2 = -1 := I_sq
  have h3 := one_add_add_jacobiComodulus_ne_zero hk
  have s1' : jacobiSn (completeEllipticK k / 2) k = S := s1
  have d1' : jacobiDn (completeEllipticK k / 2) k = D := d1
  have s2' : jacobiSn (I * completeEllipticKPrime k / 2) k = I * Q := s2
  have c2' : jacobiCn (I * completeEllipticKPrime k / 2) k = A * Q := c2
  have d2' : jacobiDn (I * completeEllipticKPrime k / 2) k = A := d2
  rw [s1', d1'] at hc1
  have hden0 : (1 - k ^ 2 * S ^ 2 * (I * Q) ^ 2) * (1 + κ) = 1 + k + κ := by
    linear_combination (-k ^ 2 * Q ^ 2 * I ^ 2) * hSS - k ^ 2 * Q ^ 2 * hI + k * hQQ
  have hden : 1 - k ^ 2 * jacobiSn (completeEllipticK k / 2) k ^ 2 *
      jacobiSn (I * completeEllipticKPrime k / 2) k ^ 2 ≠ 0 := by
    rw [s1', s2']; intro h; rw [h, zero_mul] at hden0; exact h3 hden0.symm
  rw [e, jacobiSn_add hk hu hv hden, jacobiCn_add hk hu hv hden, jacobiDn_add hk hu hv hden,
    s1', d1', hc1, s2', c2', d2']
  have hd2 : 1 - k ^ 2 * S ^ 2 * (I * Q) ^ 2 = (1 + k + κ) / (1 + κ) := by
    rw [← hden0]; field_simp
  rw [hd2]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    rw [hAA, hDD]
  · field_simp
  · field_simp
    rw [div_left_inj₀ h3]
    linear_combination (-D * A * k ^ 2 * I * Q ^ 2) * hSS - D * A * k * I * hQQ

/-- The powers `a^{1/2}` and `a^{-1/2}` of a positive real are positive reals. -/
private lemma isPosReal_cpow_half {a : ℂ} (ha : IsPosReal a) :
    IsPosReal (a ^ (1 / 2 : ℂ)) ∧ IsPosReal (a ^ (-(1 / 2) : ℂ)) := by
  constructor
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact isPosReal_cpow_ofReal ha _
  · rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring];
        exact isPosReal_cpow_ofReal ha _

/-- Real data at a real modulus `0 < x < 1`. -/
private lemma isPosReal_half_period_data {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    let κ := jacobiComodulus x
    IsPosReal (x : ℂ) ∧ IsPosReal κ ∧ IsPosReal ((1 + κ) ^ (-(1 / 2) : ℂ)) ∧
      IsPosReal ((x : ℂ) ^ (-(1 / 2) : ℂ)) ∧ IsPosReal ((1 + (x : ℂ)) ^ (1 / 2 : ℂ)) ∧
      IsPosReal (κ ^ (1 / 2 : ℂ)) ∧ IsPosReal ((1 - (x : ℂ)) ^ (1 / 2 : ℂ)) ∧
      IsPosReal ((2 * (x : ℂ)) ^ (1 / 2 : ℂ)) ∧
      (1 + (x : ℂ)) ^ (1 / 2 : ℂ) * (1 - (x : ℂ)) ^ (1 / 2 : ℂ) = κ := by
  intro κ
  have hx := isPosReal_ofReal h0
  have hκ := isPosReal_jacobiComodulus h0 h1
  have h1x : IsPosReal (1 + (x : ℂ)) := isPosReal_add isPosReal_one hx
  have h1mx : IsPosReal (1 - (x : ℂ)) := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact isPosReal_ofReal (by linarith)
  have h2x : IsPosReal (2 * (x : ℂ)) := by
    rw [show (2 * (x : ℂ)) = ((2 * x : ℝ) : ℂ) by push_cast; ring]
    exact isPosReal_ofReal (by linarith)
  refine ⟨hx, hκ, (isPosReal_cpow_half (isPosReal_add isPosReal_one hκ)).2,
      (isPosReal_cpow_half hx).2,
    (isPosReal_cpow_half h1x).1, (isPosReal_cpow_half hκ).1, (isPosReal_cpow_half h1mx).1,
    (isPosReal_cpow_half h2x).1, ?_⟩
  refine eq_of_sq_eq_of_re_pos ?_
      (isPosReal_mul (isPosReal_cpow_half h1x).1 (isPosReal_cpow_half h1mx).1).2 hκ.2
  rw [mul_pow, Carlson.cpow_half_sq, Carlson.cpow_half_sq, jacobiComodulus_sq]; ring

/-- `Re (a + ib) = Re a` when `b` is real. -/
private lemma re_add_I_mul_of_im_eq_zero {a b : ℂ} (hb : b.im = 0) : (a + I * b).re =
    a.re := by simp [hb]

/-- `Re (a - ib) = Re a` when `b` is real. -/
private lemma re_sub_I_mul_of_im_eq_zero {a b : ℂ} (hb : b.im = 0) : (a - I * b).re =
    a.re := by simp [hb]

/-- `k ↦ h(k)^c` is holomorphic on `jacobiModulusDomain` when `h` is holomorphic there with values
in the slit plane. -/
private lemma differentiableOn_cpow_of_mem_slitPlane {h : ℂ → ℂ} (c : ℂ)
    (hd : ∀ k ∈ jacobiModulusDomain, DifferentiableAt ℂ h k)
    (hs : ∀ k ∈ jacobiModulusDomain, h k ∈ slitPlane) :
    DifferentiableOn ℂ (fun k => h k ^ c) jacobiModulusDomain := fun k hk =>
  ((hd k hk).cpow_const (hs k hk)).differentiableWithinAt

/-- `1 - k` lies in the slit plane for `k ∈ jacobiModulusDomain`. -/
private lemma one_sub_mem_slitPlane {k : ℂ} (hk : k ∈ jacobiModulusDomain) : 1 - k ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : k.im = 0
  · left; simp only [sub_re, one_re]; linarith [hk.2 h]
  · right; simpa using h

/-- Holomorphy on `jacobiModulusDomain` of the building blocks `(1 + k')^{-1/2}`, `k^{-1/2}`,
`(1 + k)^{1/2}`, `k'^{1/2}`, `(1 - k)^{1/2}`, `(2k)^{1/2}`, `k'` and `1 + k + k'` of the values at
`(K + iK')/2`, together with `(2k)^{1/2} ≠ 0`. -/
private lemma differentiableOn_half_period_blocks :
    DifferentiableOn ℂ (fun k => (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k : ℂ => k ^ (-(1 / 2) : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k : ℂ => (1 + k) ^ (1 / 2 : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k => jacobiComodulus k ^ (1 / 2 : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k : ℂ => (1 - k) ^ (1 / 2 : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k : ℂ => (2 * k) ^ (1 / 2 : ℂ)) jacobiModulusDomain ∧
      DifferentiableOn ℂ jacobiComodulus jacobiModulusDomain ∧
      DifferentiableOn ℂ (fun k => 1 + k + jacobiComodulus k) jacobiModulusDomain ∧
      ∀ k ∈ jacobiModulusDomain, (2 * k) ^ (1 / 2 : ℂ) ≠ 0 := by
  have dκ : ∀ k ∈ jacobiModulusDomain, DifferentiableAt ℂ jacobiComodulus k :=
    fun k hk => differentiableAt_jacobiComodulus hk
  have slit_re : ∀ {w : ℂ}, 0 < w.re → w ∈ slitPlane := fun h => Or.inl h
  have re1κ : ∀ k ∈ jacobiModulusDomain, 0 < (1 + jacobiComodulus k).re := fun k hk => by
    simp only [add_re, one_re]; linarith [re_jacobiComodulus_pos hk]
  have re1k : ∀ k ∈ jacobiModulusDomain, 0 < (1 + k).re := fun k hk => by
    simp only [add_re, one_re]; linarith [hk.1]
  have re2k : ∀ k ∈ jacobiModulusDomain, 0 < (2 * k).re := fun k hk => by
    simp only [mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; linarith [hk.1]
  have dS := differentiableOn_cpow_of_mem_slitPlane
      (h := fun k => 1 + jacobiComodulus k) (-(1 / 2))
    (fun k hk => (dκ k hk).const_add 1) fun k hk => slit_re (re1κ k hk)
  have dQ := differentiableOn_cpow_of_mem_slitPlane (h := fun k => k) (-(1 / 2))
    (fun k _ => differentiableAt_id) fun k hk => slit_re hk.1
  have dA := differentiableOn_cpow_of_mem_slitPlane (h := fun k => 1 + k) (1 / 2)
    (fun k _ => differentiableAt_id.const_add 1) fun k hk => slit_re (re1k k hk)
  have dD := differentiableOn_cpow_of_mem_slitPlane (h := jacobiComodulus) (1 / 2) dκ
    fun k hk => slit_re (re_jacobiComodulus_pos hk)
  have dB := differentiableOn_cpow_of_mem_slitPlane (h := fun k => 1 - k) (1 / 2)
    (fun k _ => (differentiableAt_const _).sub differentiableAt_id) fun k hk =>
        one_sub_mem_slitPlane hk
  have dC := differentiableOn_cpow_of_mem_slitPlane (h := fun k => 2 * k) (1 / 2)
    (fun k _ => differentiableAt_id.const_mul 2) fun k hk => slit_re (re2k k hk)
  have dK : DifferentiableOn ℂ jacobiComodulus jacobiModulusDomain :=
    fun k hk => (dκ k hk).differentiableWithinAt
  have dN : DifferentiableOn ℂ (fun k => 1 + k + jacobiComodulus k) jacobiModulusDomain :=
    (differentiableOn_id.const_add 1).add dK
  have hC0 : ∀ k ∈ jacobiModulusDomain, (2 * k) ^ (1 / 2 : ℂ) ≠ 0 := fun k hk h => by
    have := re_cpow_one_half_pos (re2k k hk); rw [h] at this; simp at this
  exact ⟨dS, dQ, dA, dD, dB, dC, dK, dN, hC0⟩

/-- At a real modulus `0 < x < 1`, the powers `S = (1 + k')^{-1/2}` and `Q = x^{-1/2}` satisfy
`S² (1 + k') = 1` and `Q² x = 1`. -/
private lemma half_period_neg_half_pow_sq {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ((1 + jacobiComodulus x) ^ (-(1 / 2) : ℂ)) ^ 2 * (1 + jacobiComodulus x) = 1 ∧
      ((x : ℂ) ^ (-(1 / 2) : ℂ)) ^ 2 * x = 1 := by
  obtain ⟨-, hκ, -⟩ := isPosReal_half_period_data h0 h1
  constructor
  · rw [cpow_neg_one_half_sq]
    exact inv_mul_cancel₀ fun h => by
      have := (isPosReal_add isPosReal_one hκ).2; rw [h] at this; simp at this
  · rw [cpow_neg_one_half_sq]; exact inv_mul_cancel₀ (by exact_mod_cast h0.ne')

/-- The square of the value of `sn` at `(K + iK')/2` (algebraic form, Table 22.5.2): with
`S² (1 + κ) = 1`, `Q² k = 1`, `A² = 1 + k`, `B² = 1 - k`, `C² = 2k`, `κ² = 1 - k²` and
`A B = κ`, the two expressions for `sn` have equal squares. -/
private lemma sn_half_period_sq {S Q A B C κ k : ℂ} (hSS : S ^ 2 * (1 + κ) = 1)
    (hQQ : Q ^ 2 * k = 1) (hAA : A ^ 2 = 1 + k) (hBB : B ^ 2 = 1 - k) (hCC : C ^ 2 = 2 * k)
    (hκκ : κ ^ 2 = 1 - k ^ 2) (hAB : A * B = κ) (hN0 : 1 + k + κ ≠ 0) (hC00 : C ≠ 0) :
    (S * Q * (1 + k) * (1 + κ) / (1 + k + κ) + I * (S * Q * κ * (1 + κ) / (1 + k + κ))) ^ 2 =
      ((A + I * B) / C) ^ 2 := by
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination (-4*k^3*I+4*κ*k^2+4*κ*k*I-4*k^2*I+4*κ*k+4*k^2+4*κ*I+4*k*I+4*k+4*I) * hSS +
      (4*S^2*κ^3*k*I-2*S^2*κ^4+2*S^2*κ^2*k^2+4*S^2*κ^3*I+8*S^2*κ^2*k*I-4*S^2*κ^3+4*S^2*κ^2*k
        +4*S^2*κ*k^2+8*S^2*κ^2*I+4*S^2*κ*k*I+8*S^2*κ*k+2*S^2*k^2+4*S^2*κ*I+4*S^2*κ+4*S^2*k
          +2*S^2) * hQQ +
      (-2*κ*k-2*κ-2*k-2) * hAA +
      (2*κ*k+2*κ+2*k+2) * hBB +
      (2*S^2*Q^2*κ^3*k*I-S^2*Q^2*κ^4+S^2*Q^2*κ^2*k^2+2*S^2*Q^2*κ^3*I+4*S^2*Q^2*κ^2*k*I
        -2*S^2*Q^2*κ^3+2*S^2*Q^2*κ^2*k+2*S^2*Q^2*κ*k^2+4*S^2*Q^2*κ^2*I+2*S^2*Q^2*κ*k*I
          +4*S^2*Q^2*κ*k+S^2*Q^2*k^2+2*S^2*Q^2*κ*I+2*S^2*Q^2*κ+2*S^2*Q^2*k+S^2*Q^2) * hCC +
      (4*S^2*κ*k*I-2*S^2*κ^2+4*S^2*κ*I+4*S^2*k*I-4*S^2*κ+4*S^2*I-2*S^2-A^2+B^2-2*κ*I-4*k*I
        -4*I) * hκκ +
      (S^2*Q^2*C^2*κ^4+2*S^2*Q^2*C^2*κ^3+S^2*Q^2*C^2*κ^2-B^2*κ^2-2*B^2*κ*k-B^2*k^2-2*B^2*κ
        -2*B^2*k-B^2) * hI +
      (-2*κ^2*I-4*κ*k*I-2*k^2*I-4*κ*I-4*k*I-2*I) * hAB

/-- The square of the value of `cn` at `(K + iK')/2` (algebraic form, Table 22.5.2): with
`S² (1 + κ) = 1`, `Q² k = 1`, `A² = 1 + k`, `C² = 2k`, `D² = κ` and `κ² = 1 - k²`, the two
expressions for `cn` have equal squares. -/
private lemma cn_half_period_sq {S Q A C D κ k : ℂ} (hSS : S ^ 2 * (1 + κ) = 1)
    (hQQ : Q ^ 2 * k = 1) (hAA : A ^ 2 = 1 + k) (hCC : C ^ 2 = 2 * k) (hDD : D ^ 2 = κ)
    (hκκ : κ ^ 2 = 1 - k ^ 2) (hN0 : 1 + k + κ ≠ 0) (hC00 : C ≠ 0) :
    (S * D * A * Q * (1 + κ) / (1 + k + κ) - I * (S * D * A * Q * (1 + κ) / (1 + k + κ))) ^ 2 =
      ((1 - I) * D / C) ^ 2 := by
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination (4*k^3*I-4*κ*k*I+4*k^2*I-4*κ*I-4*k*I-4*I) * hSS +
      (-4*S^2*A^2*κ^3*I-8*S^2*A^2*κ^2*I-4*S^2*A^2*κ*I) * hQQ +
      (4*S^2*κ*k^2*I+8*S^2*k^2*I-8*S^2*κ*I-8*S^2*I) * hAA +
      (-2*S^2*Q^2*A^2*κ^3*I-4*S^2*Q^2*A^2*κ^2*I-2*S^2*Q^2*A^2*κ*I) * hCC +
      (-2*S^2*Q^2*A^2*C^2*κ^2*I-4*S^2*Q^2*A^2*C^2*κ*I-2*S^2*Q^2*A^2*C^2*I+2*κ^2*I+4*κ*k*I
        +2*k^2*I+4*κ*I+4*k*I+2*I) * hDD +
      (-4*S^2*A^2*κ*I-8*S^2*A^2*I+4*S^2*k*I+4*S^2*I+2*κ*I+4*k*I+4*I) * hκκ +
      (S^2*Q^2*A^2*C^2*D^2*κ^2+2*S^2*Q^2*A^2*C^2*D^2*κ+S^2*Q^2*A^2*C^2*D^2-D^2*κ^2-2*D^2*κ*k
        -D^2*k^2-2*D^2*κ-2*D^2*k-D^2) * hI

/-- The square of the value of `dn` at `(K + iK')/2` (algebraic form, Table 22.5.2): with
`A² = 1 + k`, `B² = 1 - k`, `D² = κ`, `κ² = 1 - k²` and `A B = κ`, the two expressions for `dn`
have equal squares. -/
private lemma dn_half_period_sq {A B D κ k : ℂ} (hAA : A ^ 2 = 1 + k) (hBB : B ^ 2 = 1 - k)
    (hDD : D ^ 2 = κ) (hκκ : κ ^ 2 = 1 - k ^ 2) (hAB : A * B = κ) (hN0 : 1 + k + κ ≠ 0) :
    (D * A * (1 + κ) / (1 + k + κ) - I * (D * A * k / (1 + k + κ))) ^ 2 =
      ((1 - I) / 2 * D * (A + I * B)) ^ 2 := by
  have hI : I ^ 2 = -1 := I_sq
  field_simp
  linear_combination (4*k^3*I-8*κ*k^2-4*κ*k*I-4*k^2*I-8*k^2+4*κ*I-4*k*I+8*κ+4*I+8) * hAA +
      (4*k^3*I-4*κ*k*I+4*k^2*I-4*κ*I-4*k*I-4*I) * hBB +
      (2*A^2*κ^2*I-2*B^2*κ^2*I-4*A^2*κ*k*I-4*B^2*κ*k*I+2*A^2*k^2*I-2*B^2*k^2*I+4*A^2*κ^2
        -4*A*B*κ^2-8*A*B*κ*k-4*A^2*k^2-4*A*B*k^2+4*A^2*κ*I-4*B^2*κ*I-4*A^2*k*I-4*B^2*k*I
          +8*A^2*κ-8*A*B*κ-8*A*B*k+2*A^2*I-2*B^2*I+4*A^2-4*A*B) * hDD +
      (2*A^2*κ*I-2*B^2*κ*I-4*A^2*k*I-4*B^2*k*I+4*A^2*κ+4*A^2*I-4*B^2*I+8*A^2-4*κ^2-8*κ*k-8*κ
        -8*k-8) * hκκ +
      (-B^2*D^2*κ^2*I^2-2*B^2*D^2*κ*k*I^2-B^2*D^2*k^2*I^2-2*A*B*D^2*κ^2*I+2*B^2*D^2*κ^2*I
        -4*A*B*D^2*κ*k*I+4*B^2*D^2*κ*k*I-2*A*B*D^2*k^2*I+2*B^2*D^2*k^2*I-2*B^2*D^2*κ*I^2
          -2*B^2*D^2*k*I^2-A^2*D^2*κ^2+4*A*B*D^2*κ^2-2*A^2*D^2*κ*k+8*A*B*D^2*κ*k+3*A^2*D^2*k^2
            +4*A*B*D^2*k^2-4*A*B*D^2*κ*I+4*B^2*D^2*κ*I-4*A*B*D^2*k*I+4*B^2*D^2*k*I-B^2*D^2*I^2
              -2*A^2*D^2*κ+8*A*B*D^2*κ-2*A^2*D^2*k+8*A*B*D^2*k-2*A*B*D^2*I+2*B^2*D^2*I-A^2*D^2
                +4*A*B*D^2) * hI +
      (-4*κ^3-8*κ^2*k-4*κ*k^2-8*κ^2-8*κ*k-4*κ) * hAB

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = (K + iK')/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_half_completeEllipticK_add_I_mul_completeEllipticKPrime
    {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k =
        ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)) / (2 * k) ^ (1 / 2 : ℂ) ∧
      jacobiCn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k = (1 - I) *
          jacobiComodulus k ^
          (1 / 2 : ℂ) / (2 * k) ^ (1 / 2 : ℂ) ∧
      jacobiDn ((completeEllipticK k + I * completeEllipticKPrime k) / 2) k = (1 - I) / 2 *
          jacobiComodulus k ^
          (1 / 2 : ℂ) * ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)) := by
  obtain ⟨e1, e2, e3⟩ := jacobi_completeEllipticK_add_I_mul_completeEllipticKPrime_div_two hk
  rw [e1, e2, e3]
  obtain ⟨dS, dQ, dA, dD, dB, dC, dK, dN, hC0⟩ := differentiableOn_half_period_blocks
  have dId : DifferentiableOn ℂ (fun k : ℂ => k) jacobiModulusDomain := differentiableOn_id
  have hN := fun k (hk : k ∈ jacobiModulusDomain) => one_add_add_jacobiComodulus_ne_zero hk
  refine ⟨?_, ?_, ?_⟩
  · refine eqOn_of_sq_eq_of_re_pos
      (f := fun k => (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) * k ^ (-(1 / 2) : ℂ) * (1 + k) *
        (1 + jacobiComodulus k) / (1 + k + jacobiComodulus k) +
        I * ((1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) * k ^ (-(1 / 2) : ℂ) * jacobiComodulus k *
        (1 + jacobiComodulus k) / (1 + k + jacobiComodulus k)))
      (g := fun k => ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)) / (2 * k) ^ (1 / 2 : ℂ))
      ?_ ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · exact ((((dS.mul dQ).mul (dId.const_add 1)).mul (dK.const_add 1)).div dN hN).add
        (((((dS.mul dQ).mul dK).mul (dK.const_add 1)).div dN hN).const_mul I)
    · exact (dA.add (dB.const_mul I)).div dC hC0
    · obtain ⟨-, -, -, -, -, -, -, -, hAB⟩ := isPosReal_half_period_data h0 h1
      obtain ⟨hSS, hQQ⟩ := half_period_neg_half_pow_sq h0 h1
      have hx := ofReal_mem_jacobiModulusDomain h0 h1
      exact sn_half_period_sq hSS hQQ (Carlson.cpow_half_sq _) (Carlson.cpow_half_sq _)
        (Carlson.cpow_half_sq _) (jacobiComodulus_sq _) hAB (hN x hx) (hC0 x hx)
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      rw [re_add_I_mul_of_im_eq_zero
          (isPosReal_div (isPosReal_mul (isPosReal_mul (isPosReal_mul hS hQ) hκ)
        (isPosReal_add isPosReal_one hκ)) (isPosReal_add (isPosReal_add isPosReal_one hx) hκ)).1]
      exact (isPosReal_div (isPosReal_mul (isPosReal_mul (isPosReal_mul hS hQ)
        (isPosReal_add isPosReal_one hx)) (isPosReal_add isPosReal_one hκ))
        (isPosReal_add (isPosReal_add isPosReal_one hx) hκ)).2
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      rw [add_div, mul_div_assoc, re_add_I_mul_of_im_eq_zero (isPosReal_div hB hC).1]
      exact (isPosReal_div hA hC).2
  · refine eqOn_of_sq_eq_of_re_pos
      (f := fun k => (1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) * jacobiComodulus k ^ (1 / 2 : ℂ) *
        (1 + k) ^ (1 / 2 : ℂ) * k ^ (-(1 / 2) : ℂ) * (1 + jacobiComodulus k) /
        (1 + k + jacobiComodulus k) - I * ((1 + jacobiComodulus k) ^ (-(1 / 2) : ℂ) *
        jacobiComodulus k ^ (1 / 2 : ℂ) * (1 + k) ^ (1 / 2 : ℂ) * k ^ (-(1 / 2) : ℂ) *
        (1 + jacobiComodulus k) / (1 + k + jacobiComodulus k)))
      (g := fun k => (1 - I) * jacobiComodulus k ^ (1 / 2 : ℂ) / (2 * k) ^ (1 / 2 : ℂ))
      ?_ ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · have h := (((((dS.mul dD).mul dA).mul dQ).mul (dK.const_add 1)).div dN hN)
      exact h.sub (h.const_mul I)
    · exact (dD.const_mul (1 - I)).div dC hC0
    · obtain ⟨hSS, hQQ⟩ := half_period_neg_half_pow_sq h0 h1
      have hx := ofReal_mem_jacobiModulusDomain h0 h1
      exact cn_half_period_sq hSS hQQ (Carlson.cpow_half_sq _) (Carlson.cpow_half_sq _)
        (Carlson.cpow_half_sq _) (jacobiComodulus_sq _) (hN x hx) (hC0 x hx)
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      have h := isPosReal_div
          (isPosReal_mul (isPosReal_mul (isPosReal_mul (isPosReal_mul hS hD) hA) hQ)
        (isPosReal_add isPosReal_one hκ)) (isPosReal_add (isPosReal_add isPosReal_one hx) hκ)
      rw [re_sub_I_mul_of_im_eq_zero h.1]; exact h.2
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      rw [show ∀ a b : ℂ, (1 - I) * a / b = a / b - I * (a / b) from fun a b => by ring,
        re_sub_I_mul_of_im_eq_zero (isPosReal_div hD hC).1]
      exact (isPosReal_div hD hC).2
  · refine eqOn_of_sq_eq_of_re_pos
      (f := fun k => jacobiComodulus k ^ (1 / 2 : ℂ) * (1 + k) ^ (1 / 2 : ℂ) *
        (1 + jacobiComodulus k) / (1 + k + jacobiComodulus k) -
        I * (jacobiComodulus k ^ (1 / 2 : ℂ) * (1 + k) ^ (1 / 2 : ℂ) * k /
        (1 + k + jacobiComodulus k)))
      (g := fun k => (1 - I) / 2 * jacobiComodulus k ^ (1 / 2 : ℂ) *
        ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)))
      ?_ ?_ (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) (fun x h0 h1 => ?_) hk
    · exact ((((dD.mul dA).mul (dK.const_add 1)).div dN hN)).sub
        ((((dD.mul dA).mul dId).div dN hN).const_mul I)
    · exact (dD.const_mul ((1 - I) / 2)).mul (dA.add (dB.const_mul I))
    · obtain ⟨-, -, -, -, -, -, -, -, hAB⟩ := isPosReal_half_period_data h0 h1
      exact dn_half_period_sq (Carlson.cpow_half_sq _) (Carlson.cpow_half_sq _)
        (Carlson.cpow_half_sq _) (jacobiComodulus_sq _) hAB
        (hN x (ofReal_mem_jacobiModulusDomain h0 h1))
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      have h := isPosReal_div (isPosReal_mul (isPosReal_mul hD hA) (isPosReal_add isPosReal_one hκ))
        (isPosReal_add (isPosReal_add isPosReal_one hx) hκ)
      have h' := isPosReal_div (isPosReal_mul (isPosReal_mul hD hA) hx)
        (isPosReal_add (isPosReal_add isPosReal_one hx) hκ)
      rw [re_sub_I_mul_of_im_eq_zero h'.1]; exact h.2
    · obtain ⟨hx, hκ, hS, hQ, hA, hD, hB, hC, hAB⟩ := isPosReal_half_period_data h0 h1
      have e : ∀ D A B : ℂ, (1 - I) / 2 * D * (A + I * B) = D * (A + B) / 2 + I *
          (D * (B - A) / 2) :=
        fun D A B => by linear_combination (-(D * B) / 2) * I_sq
      have h2 : IsPosReal (2 : ℂ) := ⟨by simp, by norm_num⟩
      rw [e, re_add_I_mul_of_im_eq_zero
          (by simp only [div_ofNat_im, mul_im, sub_im, sub_re, hD.1, hA.1, hB.1]; ring)]
      exact (isPosReal_div (isPosReal_mul hD (isPosReal_add hA hB)) h2).2

/-- Table 22.5.2: `sn`, `cn`, `dn` at `z = 3(K + iK')/2` (principal powers). -/
@[dlmf 22.5.T2]
theorem jacobiSnCnDn_three_halves_completeEllipticK_add_I_mul_completeEllipticKPrime
    {k : ℂ} (hk : k ∈ jacobiModulusDomain) :
    jacobiSn (3 * (completeEllipticK k + I * completeEllipticKPrime k) / 2) k =
        ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)) / (2 * k) ^ (1 / 2 : ℂ) ∧
      jacobiCn (3 * (completeEllipticK k + I * completeEllipticKPrime k) / 2) k = (1 - I) *
          jacobiComodulus k ^
          (1 / 2 : ℂ) / (2 * k) ^ (1 / 2 : ℂ) ∧
      jacobiDn (3 * (completeEllipticK k + I * completeEllipticKPrime k) / 2) k = (I - 1) / 2 *
          jacobiComodulus
          k ^ (1 / 2 : ℂ) * ((1 + k) ^ (1 / 2 : ℂ) + I * (1 - k) ^ (1 / 2 : ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := jacobiSnCnDn_half_completeEllipticK_add_I_mul_completeEllipticKPrime hk
  have e : 3 * (completeEllipticK k + I * completeEllipticKPrime k) / 2 =
      -((completeEllipticK k + I * completeEllipticKPrime k) / 2) + 2 * completeEllipticK k +
        2 * (I * completeEllipticKPrime k) := by ring
  rw [e, (jacobiSn_shift hk _).2.2.2.2.1, (jacobiCn_shift hk _).2.2.2.2.1,
    (jacobiDn_shift hk _).2.2.2.2.1, jacobiSn, jacobiCn, jacobiDn, jacobiPQ_neg,
    jacobiPQ_neg, jacobiPQ_neg, ← jacobiSn, ← jacobiCn, ← jacobiDn, h1, h2, h3]
  refine ⟨by simp, by simp, ?_⟩
  simp only [ne_eq, reduceCtorEq, not_true_eq_false, ↓reduceIte]
  ring

/-- §22.5(ii): `K(k) → π/2` as real `k → 0+`. -/
@[dlmf 22.5.ii]
theorem tendsto_completeEllipticK_zero :
    Tendsto (fun k : ℝ => completeEllipticK k) (𝓝[>] 0) (𝓝 (π / 2)) := by
  have hc : ContinuousAt (fun k : ℝ => (completeEllipticKOfParameter (k ^ 2) : ℂ)) 0 := by
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    have h1 : ContinuousAt completeEllipticKOfParameter ((0 : ℝ) ^ 2) :=
      continuousAt_completeEllipticKOfParameter (by norm_num)
    exact h1.comp (f := fun k : ℝ => k ^ 2) (continuous_pow 2).continuousAt
  have h := hc.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      completeEllipticKOfParameter_zero,
    ofReal_div, ofReal_ofNat] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
  rw [completeEllipticK_ofReal (by nlinarith [hk.1, hk.2])]

/-- §22.5(ii): `K'(k) → π/2` as real `k → 1-`. -/
@[dlmf 22.5.ii]
theorem tendsto_completeEllipticKPrime_one :
    Tendsto (fun k : ℝ => completeEllipticKPrime k) (𝓝[<] 1) (𝓝 (π / 2)) := by
  have hc : ContinuousAt (fun k : ℝ => (completeEllipticKOfParameter (1 - k ^ 2) : ℂ)) 1 := by
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    have h1 : ContinuousAt completeEllipticKOfParameter (1 - (1 : ℝ) ^ 2) :=
      continuousAt_completeEllipticKOfParameter (by norm_num)
    exact h1.comp (f := fun k : ℝ => 1 - k ^ 2)
        (continuous_const.sub (continuous_pow 2)).continuousAt
  have h := hc.tendsto
  simp only [one_pow, sub_self, completeEllipticKOfParameter_zero, ofReal_div,
      ofReal_ofNat] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
  rw [completeEllipticKPrime_ofReal (by nlinarith [hk.1, hk.2])]

/-- Logarithmic lower bound `K(1 - δ²) ≥ log(π/(2δ))/√2` for `0 < δ < π/2`. -/
lemma log_div_sqrt_two_le_completeEllipticKOfParameter {δ : ℝ} (h0 : 0 < δ) (h1 : δ < π / 2) :
    Real.log (π / 2 / δ) / √2 ≤ completeEllipticKOfParameter (1 - δ ^ 2) := by
  have hm : 1 - δ ^ 2 < 1 := by nlinarith
  set f : ℝ → ℝ := fun θ => (1 - (1 - δ ^ 2) * Real.sin θ ^ 2) ^ (-(1 / 2) : ℝ) with hf
  have hfc : Continuous f := EllipticIntegrals.continuous_one_sub_mul_sin_sq_rpow hm _
  have hfpos : ∀ θ, 0 ≤ f θ := fun θ => Real.rpow_nonneg (TauCeti.one_sub_mul_sin_sq_pos hm θ).le _
  have hs2 : 0 < √2 := by positivity
  -- restrict to `[0, π/2 - δ]`
  have hsub : ∫ θ in (0 : ℝ)..(π / 2 - δ), f θ ≤ completeEllipticKOfParameter (1 - δ ^ 2) := by
    rw [completeEllipticKOfParameter]
    have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hfc.intervalIntegrable 0 (π / 2 - δ)) (hfc.intervalIntegrable (π / 2 - δ) (π / 2))
    rw [← this]
    have : 0 ≤ ∫ θ in (π / 2 - δ)..(π / 2), f θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => hfpos θ
    linarith
  have hlow : ∫ θ in (0 : ℝ)..(π / 2 - δ), 1 / (√2 * (π / 2 - θ)) ≤
      ∫ θ in (0 : ℝ)..(π / 2 - δ), f θ := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ (hfc.intervalIntegrable _ _) ?_
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (by fun_prop) fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have : 0 < π / 2 - θ := by linarith [hθ.2]
      positivity
    · intro θ hθ
      have hx : δ ≤ π / 2 - θ := by linarith [hθ.2]
      have hxpos : 0 < π / 2 - θ := by linarith
      have hc : Real.cos θ ≤ π / 2 - θ := by
        rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le hxpos.le
      have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
        by linarith [hθ.2]⟩
      have hp := TauCeti.one_sub_mul_sin_sq_pos hm θ
      have hle : 1 - (1 - δ ^ 2) * Real.sin θ ^ 2 ≤ 2 * (π / 2 - θ) ^ 2 := by
        have h := Real.sin_sq_add_cos_sq θ
        have : Real.cos θ ^ 2 ≤ (π / 2 - θ) ^ 2 := pow_le_pow_left₀ hc0 hc 2
        have : δ ^ 2 ≤ (π / 2 - θ) ^ 2 := pow_le_pow_left₀ h0.le hx 2
        nlinarith [Real.sin_sq_le_one θ, sq_nonneg δ]
      simp only [hf]
      rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, one_div]
      apply inv_anti₀ (Real.sqrt_pos.mpr hp)
      calc √(1 - (1 - δ ^ 2) * Real.sin θ ^ 2) ≤ √(2 * (π / 2 - θ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = √2 * (π / 2 - θ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hxpos.le]
  have hcalc : ∫ θ in (0 : ℝ)..(π / 2 - δ), 1 / (√2 * (π / 2 - θ)) = Real.log (π / 2 / δ) / √2 := by
    have : ∀ θ, 1 / (√2 * (π / 2 - θ)) = (1 / √2) * (π / 2 - θ)⁻¹ := fun θ => by
      field_simp
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
      (fun x => x⁻¹) (π / 2)]
    rw [show π / 2 - (π / 2 - δ) = δ by ring, sub_zero, integral_inv_of_pos h0 (by positivity)]
    ring
  linarith

/-- `log(π/(2δ))/√2 → ∞` as `δ → 0+`. -/
lemma tendsto_log_pi_div_two_div_div_sqrt_two :
    Tendsto (fun δ : ℝ => Real.log (π / 2 / δ) / √2) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun δ : ℝ => π / 2 / δ) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv (π / 2)]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  exact (Real.tendsto_log_atTop.comp h1).atTop_div_const (by positivity)

/-- §22.5(ii): `K'(k) → ∞` as real `k → 0+`. -/
@[dlmf 22.5.ii]
theorem tendsto_norm_completeEllipticKPrime_zero :
    Tendsto (fun k : ℝ => ‖completeEllipticKPrime k‖) (𝓝[>] 0) Filter.atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_log_pi_div_two_div_div_sqrt_two
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
  have hk2 : 0 < k ^ 2 := by nlinarith [hk.1]
  rw [completeEllipticKPrime_ofReal hk2, Complex.norm_real, Real.norm_eq_abs]
  exact (log_div_sqrt_two_le_completeEllipticKOfParameter hk.1
      (by linarith [hk.2, Real.pi_gt_three])).trans
      (le_abs_self _)

/-- §22.5(ii): `K(k) → ∞` as real `k → 1-`. -/
@[dlmf 22.5.ii]
theorem tendsto_norm_completeEllipticK_one :
    Tendsto (fun k : ℝ => ‖completeEllipticK k‖) (𝓝[<] 1) Filter.atTop := by
  have hδ : Tendsto (fun k : ℝ => √(1 - k ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun k : ℝ => √(1 - k ^ 2)) (𝓝 1) (𝓝 (√(1 - 1 ^ 2))) :=
        ((continuous_const.sub (continuous_pow 2)).sqrt).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
      exact Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2])
  refine tendsto_atTop_mono' _ ?_ (tendsto_log_pi_div_two_div_div_sqrt_two.comp hδ)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  have hpos : 0 < 1 - k ^ 2 := by linarith
  have hd0 : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr hpos
  have hd1 : √(1 - k ^ 2) < π / 2 := by
    have : √(1 - k ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    linarith [Real.pi_gt_three]
  have h := log_div_sqrt_two_le_completeEllipticKOfParameter hd0 hd1
  rw [Real.sq_sqrt hpos.le, show 1 - (1 - k ^ 2) = k ^ 2 by ring] at h
  rw [completeEllipticK_ofReal hk2, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

end DLMF.JacobiElliptic
end
end
