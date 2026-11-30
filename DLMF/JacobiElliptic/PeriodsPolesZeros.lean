/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.JacobiElliptic.Basic.ThetaShifts
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.Order
import DLMF.JacobiElliptic.ModulusInversion
import DLMF.JacobiElliptic.QuarterPeriods
import DLMF.Theta.Products.LogDerivativesAndDoubleProducts
import DLMF.Theta.SeriesAndZeros
import DLMF.Theta.Basic.Analytic
import DLMF.Theta.Basic.Periodicity
import DLMF.Elliptic.Basic.ThetaPeriodicity
import Mathlib.Analysis.Complex.CauchyIntegral
import DLMF.JacobiElliptic.QuarterPeriodShifts

/-!
# Jacobian elliptic functions: periods, poles and zeros (DLMF §22.4)

The periods of Tables 22.4.1–22.4.2 and the zeros and poles of the twelve Jacobian elliptic
functions, in lattice form and in modulus form. The quarter-period shifts of Table 22.4.3 live
in `DLMF.JacobiElliptic.QuarterPeriodShifts`.

## Main definitions

* `jacobiLetterPointk`: the corner `0, K, K + iK', iK'` of the fundamental cell labelled by a
  letter (DLMF §22.4(ii)).
* `jacobiCongruentk`: the points congruent to `a` modulo the lattice `2mK + 2niK'`.

## Main results

* `mem_jacobiCongruentk_iff_jacobiThetaOneTau_eq_zero`: the corners of a letter are the zeros
  of its theta function.
* `jacobiPQ_zeros_poles`: the zeros and poles, Tables 22.4.1–22.4.2 and DLMF §22.4(ii).
* `jacobiSn_periodic`, `jacobiCn_periodic`, `jacobiDn_periodic` and the nine companions:
  the periods of Tables 22.4.1–22.4.2.

## Implementation notes

The shifts `z ↦ z + K`, `z ↦ z + iK'` move the theta argument `ζ = πz/(2K)` by `π/2` and
`πτ/2`; on the normalized theta functions `θ_s, θ_c, θ_d, θ_n` they act by letter permutations
with explicit constant multipliers. The modulus form follows from the lattice form through the
inversion 22.2.2. The location and simplicity of the poles and zeros follow from the zeros of
`θ₁` (§20.2(iv)), Jacobi's `θ₁'(0) = θ₂θ₃θ₄(0)` and the half-period shifts, which write each
`θ_p` as a unit times a translate of `θ₁`.
-/

public section

open Complex DLMF.Elliptic
open scoped Real

noncomputable section

namespace DLMF.JacobiElliptic

open DLMF.EllipticIntegrals (completeEllipticK completeEllipticKPrime)

/-! ### Tables 22.4.1–22.4.2: periods, poles and zeros -/

/-- The corner of the fundamental unit cell labelled by a Glaisher letter (DLMF §22.4(ii),
Figure 22.4.2): `s = 0`, `c = K`, `d = K + iK'`, `n = iK'`. -/
@[expose]
def jacobiLetterPointk (p : JacobiLetter) (k : ℂ) : ℂ :=
  match p with
  | .s => 0
  | .c => completeEllipticK k
  | .d => completeEllipticK k + I * completeEllipticKPrime k
  | .n => I * completeEllipticKPrime k

/-- The points congruent to `a` modulo the lattice `2mK + 2niK'` (DLMF §22.4(i)). -/
@[expose]
def jacobiCongruentk (a k : ℂ) : Set ℂ :=
  {z | ∃ m n : ℤ, z = a + 2 * m * completeEllipticK k + 2 * n * (I * completeEllipticKPrime k)}

/-- Membership in `jacobiCongruentk`. -/
theorem mem_jacobiCongruentk (a k : ℂ) {z} :
    z ∈ jacobiCongruentk a k ↔ ∃ m n : ℤ, z = a + 2 * m * completeEllipticK k + 2 * n * (I *
        completeEllipticKPrime k) := Iff.rfl

/-! ### Simple zeros of the letter theta functions -/

/-- Real part of the corner of a letter, in units of `2K`. -/
@[expose]
def jacobiLetterCornerRe : JacobiLetter → ℝ
  | .s => 0
  | .c => 1 / 2
  | .d => 1 / 2
  | .n => 0

/-- Imaginary part of the corner of a letter, in units of `2iK'`. -/
@[expose]
def jacobiLetterCornerIm : JacobiLetter → ℝ
  | .s => 0
  | .c => 0
  | .d => 1 / 2
  | .n => 1 / 2

/-- The theta shift of a letter: `θ_p(ζ)` is a unit times `θ₁(ζ - jacobiLetterThetaShift p τ)`. -/
@[expose]
def jacobiLetterThetaShift (p : JacobiLetter) (τ : ℂ) : ℂ :=
    (jacobiLetterCornerRe p + jacobiLetterCornerIm p * τ) * π

/-- The defining equation of `jacobiLetterThetaShift`. -/
theorem jacobiLetterThetaShift_def (p : JacobiLetter) (τ : ℂ) :
    jacobiLetterThetaShift p τ = (jacobiLetterCornerRe p + jacobiLetterCornerIm p * τ) * π := rfl

/-- The (nonvanishing, entire) amplitude with `θ_p(ζ) = amp · θ₁(ζ - shift)`. -/
@[expose]
def jacobiLetterThetaAmplitude (p : JacobiLetter) (ζ τ : ℂ) : ℂ :=
  match p with
  | .s => jacobiThetaThreeTau 0 τ / (jacobiThetaTwoTau 0 τ * jacobiThetaFourTau 0 τ)
  | .c => -1 / jacobiThetaTwoTau 0 τ
  | .d => I * jacobiThetaShiftFactor (ζ - π / 2 - π * τ / 2) τ / jacobiThetaThreeTau 0 τ
  | .n => I * jacobiThetaShiftFactor (ζ - π * τ / 2) τ / jacobiThetaFourTau 0 τ

/-- Each normalized theta function of a letter is a nowhere-vanishing amplitude times `θ₁` at the
shifted argument `ζ - shift`. -/
theorem jacobiLetterTheta_eq_amplitude_mul (p : JacobiLetter) (ζ τ : ℂ) :
    jacobiLetterTheta p ζ τ = jacobiLetterThetaAmplitude p ζ τ *
        jacobiThetaOneTau (ζ - jacobiLetterThetaShift p τ) τ := by
  cases p
  · simp [jacobiLetterTheta, jacobiLetterThetaAmplitude, jacobiLetterThetaShift,
        jacobiLetterCornerRe, jacobiLetterCornerIm]
  · simp only [jacobiLetterTheta, jacobiLetterThetaAmplitude, jacobiLetterThetaShift,
        jacobiLetterCornerRe, jacobiLetterCornerIm]
    rw [jacobiThetaOneTau]
    push_cast
    rw [show ζ - (1 / 2 + 0 * τ) * π + π / 2 = ζ by ring]
    ring
  · simp only [jacobiLetterTheta, jacobiLetterThetaAmplitude, jacobiLetterThetaShift,
        jacobiLetterCornerRe, jacobiLetterCornerIm]
    have h1 := jacobiThetaThreeTau_add_pi_div_two (ζ - π / 2) τ
    have h2 := jacobiThetaFourTau_add_pi_mul_div_two (ζ - π / 2 - π * τ / 2) τ
    rw [show ζ - π / 2 + π / 2 = ζ by ring] at h1
    rw [show ζ - π / 2 - π * τ / 2 + π * τ / 2 = ζ - π / 2 by ring] at h2
    push_cast
    rw [show ζ - (1 / 2 + 1 / 2 * τ) * π = ζ - π / 2 - π * τ / 2 by ring, h1, h2]
    ring
  · simp only [jacobiLetterTheta, jacobiLetterThetaAmplitude, jacobiLetterThetaShift,
        jacobiLetterCornerRe, jacobiLetterCornerIm]
    have h2 := jacobiThetaFourTau_add_pi_mul_div_two (ζ - π * τ / 2) τ
    rw [show ζ - π * τ / 2 + π * τ / 2 = ζ by ring] at h2
    push_cast
    rw [show ζ - (0 + 1 / 2 * τ) * π = ζ - π * τ / 2 by ring, h2]
    ring

/-- The amplitude in `jacobiLetterTheta_eq_amplitude_mul` never vanishes, for `Im τ > 0`. -/
theorem jacobiLetterThetaAmplitude_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (p : JacobiLetter) (ζ : ℂ) :
    jacobiLetterThetaAmplitude p ζ τ ≠ 0 := by
  have h2 := jacobiThetaTwoTau_zero_ne_zero hτ
  have h3 := jacobiThetaThreeTau_zero_ne_zero hτ
  have h4 := jacobiThetaFourTau_zero_ne_zero hτ
  cases p <;> simp [jacobiLetterThetaAmplitude, h2, h3, h4, jacobiThetaShiftFactor_ne_zero]

/-- The amplitude in `jacobiLetterTheta_eq_amplitude_mul` is entire in `ζ`. -/
private lemma differentiable_jacobiLetterThetaAmplitude (p : JacobiLetter) (τ : ℂ) :
    Differentiable ℂ (fun ζ => jacobiLetterThetaAmplitude p ζ τ) := by
  cases p <;> simp only [jacobiLetterThetaAmplitude, jacobiThetaShiftFactor] <;> fun_prop

/-- The derivative of `θ₁` does not vanish at its zeros. -/
private lemma deriv_jacobiThetaOneTau_ne_zero_of_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {y : ℂ}
    (hy : jacobiThetaOneTau y τ = 0) :
    deriv (fun w => jacobiThetaOneTau w τ) y ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := ((DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ y).1).mp hy
  have hd : Differentiable ℂ (fun w => jacobiThetaOneTau w τ) :=
    DLMF.Theta.differentiable_jacobiThetaTau 1 hτ
  set c : ℂ := (-1 : ℂ) ^ (m + n) * cexp (-(π * I * τ * n ^ 2)) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (zpow_ne_zero _ (by norm_num)) (exp_ne_zero _)
  have hL : HasDerivAt (fun z => jacobiThetaOneTau (z + (m + n * τ) * π) τ)
      (deriv (fun w => jacobiThetaOneTau w τ) ((m + n * τ) * π)) 0 := by
    have := (hd ((0 : ℂ) + (m + n * τ) * π)).hasDerivAt.comp_add_const (0 : ℂ) ((m + n * τ) * π)
    simpa using this
  have hR : HasDerivAt (fun z => c * cexp (-2 * I * n * z) * jacobiThetaOneTau z τ)
      (c * (cexp (-2 * I * n * 0) * (-2 * I * n)) * jacobiThetaOneTau 0 τ +
        c * cexp (-2 * I * n * 0) * deriv (fun w => jacobiThetaOneTau w τ) 0) 0 := by
    have he : HasDerivAt (fun z : ℂ => cexp (-2 * I * n * z)) (cexp (-2 * I * n * 0) * (-2 * I * n))
        0 := by
      have := ((hasDerivAt_id (0 : ℂ)).const_mul (-2 * I * n)).cexp
      simpa using this
    exact (he.const_mul c).mul (hd 0).hasDerivAt
  have heq : (fun z => jacobiThetaOneTau (z + (m + n * τ) * π) τ) =
      fun z => c * cexp (-2 * I * n * z) * jacobiThetaOneTau z τ := by
    funext z; rw [DLMF.Theta.jacobiThetaOneTau_add_lattice]
  rw [heq] at hL
  rw [hL.unique hR, jacobiThetaOneTau_zero]
  have h1 : deriv (fun w => jacobiThetaOneTau w τ) 0 ≠ 0 := by
    have := DLMF.Theta.jacobiThetaOneDerivNullTau_eq_mul hτ
    rw [DLMF.Theta.jacobiThetaOneDerivNullTau] at this
    rw [this]
    obtain ⟨a, b, c⟩ := DLMF.Theta.jacobiThetaNullTau_ne_zero hτ
    exact mul_ne_zero (mul_ne_zero a b) c
  simpa [hc0] using h1

/-- The base point of a letter is `2aK + 2b iK'` for the corner coordinates `(a, b)` of the letter
(DLMF 22.4(ii)). -/
private lemma jacobiLetterPointk_eq_corner (p : JacobiLetter) (k : ℂ) :
    jacobiLetterPointk p k = 2 * jacobiLetterCornerRe p * completeEllipticK k +
      2 * jacobiLetterCornerIm p * (I * completeEllipticKPrime k) := by
  cases p <;> simp [jacobiLetterPointk, jacobiLetterCornerRe, jacobiLetterCornerIm]

/-- The corners of a letter are the zeros of its theta function. -/
theorem mem_jacobiCongruentk_iff_jacobiThetaOneTau_eq_zero {k : ℂ} (hk : k ∈ jacobiModulusDomain)
    (p : JacobiLetter) (z : ℂ) :
    z ∈ jacobiCongruentk (jacobiLetterPointk p k) k ↔
      jacobiThetaOneTau (jacobiThetaArgument z k - jacobiLetterThetaShift p (jacobiTau k))
          (jacobiTau k) = 0 := by
  have hτ := jacobiTau_im_pos hk
  have hK := completeEllipticK_ne_zero hk
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [((DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ _).1), jacobiCongruentk, Set.mem_ofPred_eq,
    jacobiLetterPointk_eq_corner]
  simp only [jacobiThetaArgument, jacobiLetterThetaShift, jacobiTau]
  refine exists₂_congr fun m n => ?_
  constructor
  · intro h
    rw [h]; field_simp; ring
  · intro h
    field_simp at h
    linear_combination h

/-- The theta function of a letter as a function of `w`. -/
private lemma jacobiLetterTheta_comp_eq_amplitude_mul {k : ℂ} (p : JacobiLetter) :
    (fun w => jacobiLetterTheta p (jacobiThetaArgument w k) (jacobiTau k)) =
      (fun w => jacobiLetterThetaAmplitude p (jacobiThetaArgument w k) (jacobiTau k)) *
        ((fun y => jacobiThetaOneTau y (jacobiTau k)) ∘
          fun w => jacobiThetaArgument w k - jacobiLetterThetaShift p (jacobiTau k)) := by
  funext w; simp [jacobiLetterTheta_eq_amplitude_mul]

/-- For `k ∈ jacobiModulusDomain`, the theta function of a letter, composed with the theta argument,
is entire in `w`. -/
theorem differentiable_jacobiLetterTheta_comp_jacobiThetaArgument {k : ℂ}
    (hk : k ∈ jacobiModulusDomain)
    (p : JacobiLetter) :
    Differentiable ℂ (fun w => jacobiLetterTheta p (jacobiThetaArgument w k) (jacobiTau k)) := by
  rw [jacobiLetterTheta_comp_eq_amplitude_mul]
  have h1 : Differentiable ℂ (fun y => jacobiThetaOneTau y (jacobiTau k)) :=
    DLMF.Theta.differentiable_jacobiThetaTau 1 (jacobiTau_im_pos hk)
  have h2 : Differentiable ℂ fun w => jacobiThetaArgument w k -
      jacobiLetterThetaShift p (jacobiTau k) := by
    unfold jacobiThetaArgument; fun_prop
  exact ((differentiable_jacobiLetterThetaAmplitude p _).comp
      (by unfold jacobiThetaArgument; fun_prop)).mul (h1.comp h2)

/-- The zeros of the letter theta functions are simple. -/
private lemma meromorphicOrderAt_jacobiLetterTheta_comp_eq_one {k : ℂ}
    (hk : k ∈ jacobiModulusDomain) (p : JacobiLetter) {z : ℂ}
    (hz : jacobiLetterTheta p (jacobiThetaArgument z k) (jacobiTau k) = 0) :
    meromorphicOrderAt (fun w =>
        jacobiLetterTheta p (jacobiThetaArgument w k) (jacobiTau k)) z = 1 := by
  have hτ := jacobiTau_im_pos hk
  have hK := completeEllipticK_ne_zero hk
  have h1 : Differentiable ℂ (fun y => jacobiThetaOneTau y (jacobiTau k)) :=
    DLMF.Theta.differentiable_jacobiThetaTau 1 hτ
  set g : ℂ → ℂ := fun w => jacobiThetaArgument w k - jacobiLetterThetaShift p (jacobiTau k) with hg
  have hgd : HasDerivAt g (π / (2 * completeEllipticK k)) z := by
    have := ((hasDerivAt_id z).const_mul (π / (2 * completeEllipticK k))).sub_const
      (jacobiLetterThetaShift p (jacobiTau k))
    convert this using 1
    · funext w; simp [hg, jacobiThetaArgument]; ring
    · simp
  have hg0 : jacobiThetaOneTau (g z) (jacobiTau k) = 0 := by
    rw [jacobiLetterTheta_eq_amplitude_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (jacobiLetterThetaAmplitude_ne_zero hτ _ _)
  have hamp : AnalyticAt ℂ
      (fun w => jacobiLetterThetaAmplitude p (jacobiThetaArgument w k) (jacobiTau k)) z :=
    Differentiable.analyticAt
        ((differentiable_jacobiLetterThetaAmplitude p _).comp
            (by unfold jacobiThetaArgument; fun_prop :
      Differentiable ℂ fun w => jacobiThetaArgument w k)) z
  rw [jacobiLetterTheta_comp_eq_amplitude_mul,
      meromorphicOrderAt_mul_of_ne_zero hamp (jacobiLetterThetaAmplitude_ne_zero hτ _ _)]
  have hga : AnalyticAt ℂ g z :=
    Differentiable.analyticAt (by rw [hg]; unfold jacobiThetaArgument; fun_prop) z
  rw [show (fun w => jacobiThetaArgument w k - jacobiLetterThetaShift p (jacobiTau k)) = g from rfl,
    meromorphicOrderAt_comp_of_deriv_ne_zero hga ?_]
  · have ha : AnalyticAt ℂ (fun y => jacobiThetaOneTau y (jacobiTau k)) (g z) :=
      h1.analyticAt (g z)
    have := ha.analyticOrderAt_sub_eq_one_of_deriv_ne_zero
        (deriv_jacobiThetaOneTau_ne_zero_of_eq_zero hτ hg0)
    simp only [hg0, sub_zero] at this
    rw [ha.meromorphicOrderAt_eq, this]
    rfl
  · rw [hgd.deriv]
    exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (mul_ne_zero two_ne_zero hK)

/-- `1/2 - j ≠ 0` for every integer `j`. -/
private lemma one_half_sub_intCast_ne_zero (j : ℤ) : (1 / 2 : ℝ) - j ≠ 0 := by
  intro h
  have : (2 * j : ℝ) = 1 := by linarith
  have : (2 * j : ℤ) = 1 := by exact_mod_cast this
  omega

/-- Distinct letters have disjoint zero sets. -/
private lemma jacobiLetterThetaShift_zeros_disjoint {τ : ℂ} (hτ : 0 < τ.im) {p q : JacobiLetter}
    (hpq : p ≠ q) (ζ : ℂ)
    (hp : jacobiThetaOneTau (ζ - jacobiLetterThetaShift p τ) τ = 0)
    (hq : jacobiThetaOneTau (ζ - jacobiLetterThetaShift q τ) τ = 0) : False := by
  obtain ⟨m, n, hmn⟩ := ((DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ _).1).mp hp
  obtain ⟨m', n', hmn'⟩ := ((DLMF.Theta.jacobiThetaTau_eq_zero_iff hτ _).1).mp hq
  have h := DLMF.Theta.eq_zero_of_lattice_point_eq_zero hτ
    (a := jacobiLetterCornerRe q - jacobiLetterCornerRe p - (m - m'))
        (b := jacobiLetterCornerIm q - jacobiLetterCornerIm p - (n - n'))
    (by simp only [jacobiLetterThetaShift] at hmn hmn'; push_cast; linear_combination hmn' - hmn)
  obtain ⟨ha, hb⟩ := h
  have e1 := one_half_sub_intCast_ne_zero (m - m')
  have e2 := one_half_sub_intCast_ne_zero (n - n')
  have e3 := one_half_sub_intCast_ne_zero (m' - m)
  have e4 := one_half_sub_intCast_ne_zero (n' - n)
  push_cast at e1 e2 e3 e4
  cases p <;> cases q <;> simp only [jacobiLetterCornerRe, jacobiLetterCornerIm] at ha hb <;>
    first | exact hpq rfl | (apply e1; linarith) | (apply e2; linarith) |
      (apply e3; linarith) | (apply e4; linarith)

/-- Zeros and poles of the Jacobian elliptic functions (Tables 22.4.1–22.4.2 and
the mnemonic of §22.4(ii)(a)): for distinct letters `p ≠ q`, `pq(z, k)` has simple zeros exactly at
the points congruent to the `p`-corner, simple poles exactly at the points congruent to the
`q`-corner, and is analytic and nonzero elsewhere. -/
@[dlmf 22.4.T1, dlmf 22.4.T2, dlmf 22.4.ii]
theorem jacobiPQ_zeros_poles {k : ℂ} (hk : k ∈ jacobiModulusDomain) {p q : JacobiLetter}
    (hpq : p ≠ q) (z : ℂ) :
    (meromorphicOrderAt (fun w => jacobiPQ p q w k) z = 1 ↔
        z ∈ jacobiCongruentk (jacobiLetterPointk p k) k) ∧
      (meromorphicOrderAt (fun w => jacobiPQ p q w k) z = -1 ↔
        z ∈ jacobiCongruentk (jacobiLetterPointk q k) k) ∧
      (z ∉ jacobiCongruentk (jacobiLetterPointk p k) k →
        z ∉ jacobiCongruentk (jacobiLetterPointk q k) k →
        AnalyticAt ℂ (fun w => jacobiPQ p q w k) z ∧ jacobiPQ p q z k ≠ 0) := by
  have hτ := jacobiTau_im_pos hk
  set F : JacobiLetter → ℂ → ℂ := fun r w =>
      jacobiLetterTheta r (jacobiThetaArgument w k) (jacobiTau k)
    with hF
  have hFd : ∀ r, Differentiable ℂ (F r) := fun r =>
      differentiable_jacobiLetterTheta_comp_jacobiThetaArgument hk r
  have hzero : ∀ r, F r z = 0 ↔ z ∈ jacobiCongruentk (jacobiLetterPointk r k) k := by
    intro r
    rw [mem_jacobiCongruentk_iff_jacobiThetaOneTau_eq_zero hk, hF]
    simp only [jacobiLetterTheta_eq_amplitude_mul, mul_eq_zero,
        jacobiLetterThetaAmplitude_ne_zero hτ, false_or]
  have hord : ∀ r, meromorphicOrderAt (F r) z = if F r z = 0 then 1 else 0 := by
    intro r
    split_ifs with h
    · exact meromorphicOrderAt_jacobiLetterTheta_comp_eq_one hk r h
    · rw [((hFd r).analyticAt z).meromorphicOrderAt_eq,
        ((hFd r).analyticAt z).analyticOrderAt_eq_zero.mpr h]
      rfl
  have heq : (fun w => jacobiPQ p q w k) = fun w => F p w / F q w := by
    funext w; simp [hF, jacobiPQ, jacobiGlaisher, hpq]
  have hdiv : meromorphicOrderAt (fun w => jacobiPQ p q w k) z =
      meromorphicOrderAt (F p) z - meromorphicOrderAt (F q) z := by
    rw [heq, show (fun w => F p w / F q w) = F p / F q from rfl]
    exact meromorphicOrderAt_div ((hFd p).analyticAt z).meromorphicAt
      ((hFd q).analyticAt z).meromorphicAt
  have hdisj : ¬ (F p z = 0 ∧ F q z = 0) := by
    rintro ⟨h1, h2⟩
    rw [hzero, mem_jacobiCongruentk_iff_jacobiThetaOneTau_eq_zero hk] at h1 h2
    exact jacobiLetterThetaShift_zeros_disjoint hτ hpq _ h1 h2
  rw [hdiv, hord p, hord q, ← hzero p, ← hzero q]
  refine ⟨?_, ?_, fun h1 h2 => ?_⟩
  · by_cases h1 : F p z = 0 <;> by_cases h2 : F q z = 0 <;> simp_all; decide
  · by_cases h1 : F p z = 0 <;> by_cases h2 : F q z = 0 <;> simp_all; decide
  · rw [heq, show jacobiPQ p q z k = F p z / F q z from congrFun heq z]
    exact ⟨((hFd p).analyticAt z).div ((hFd q).analyticAt z) h2, div_ne_zero h1 h2⟩

/-- Periods of `sn` (Tables 22.4.1 and 22.4.2): `4K`, `2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiSn_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSn (z + 4 * completeEllipticK k) k = jacobiSn z k ∧
      jacobiSn (z + 2 * (I * completeEllipticKPrime k)) k = jacobiSn z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiSn_shift hk _).2.2.2.1, (jacobiSn_shift hk z).2.2.2.1, neg_neg], (jacobiSn_shift hk
          z).2.2.2.2.2⟩

/-- Periods of `cd` (Tables 22.4.1 and 22.4.2): `4K`, `2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiCd_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCd (z + 4 * completeEllipticK k) k = jacobiCd z k ∧
      jacobiCd (z + 2 * (I * completeEllipticKPrime k)) k = jacobiCd z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiCd_shift hk _).2.2.2.1, (jacobiCd_shift hk z).2.2.2.1, neg_neg], (jacobiCd_shift hk
          z).2.2.2.2.2⟩

/-- Periods of `dc` (Tables 22.4.1 and 22.4.2): `4K`, `2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiDc_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDc (z + 4 * completeEllipticK k) k = jacobiDc z k ∧
      jacobiDc (z + 2 * (I * completeEllipticKPrime k)) k = jacobiDc z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiDc_shift hk _).2.2.2.1, (jacobiDc_shift hk z).2.2.2.1, neg_neg], (jacobiDc_shift hk
          z).2.2.2.2.2⟩

/-- Periods of `ns` (Tables 22.4.1 and 22.4.2): `4K`, `2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiNs_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNs (z + 4 * completeEllipticK k) k = jacobiNs z k ∧
      jacobiNs (z + 2 * (I * completeEllipticKPrime k)) k = jacobiNs z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiNs_shift hk _).2.2.2.1, (jacobiNs_shift hk z).2.2.2.1, neg_neg], (jacobiNs_shift hk
          z).2.2.2.2.2⟩

/-- Periods of `cn` (Tables 22.4.1 and 22.4.2): `4K`, `2K + 2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiCn_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCn (z + 4 * completeEllipticK k) k = jacobiCn z k ∧
      jacobiCn (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
          jacobiCn z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiCn_shift hk _).2.2.2.1, (jacobiCn_shift hk z).2.2.2.1, neg_neg], (jacobiCn_shift hk
          z).2.2.2.2.1⟩

/-- Periods of `sd` (Tables 22.4.1 and 22.4.2): `4K`, `2K + 2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiSd_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSd (z + 4 * completeEllipticK k) k = jacobiSd z k ∧
      jacobiSd (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
          jacobiSd z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiSd_shift hk _).2.2.2.1, (jacobiSd_shift hk z).2.2.2.1, neg_neg], (jacobiSd_shift hk
          z).2.2.2.2.1⟩

/-- Periods of `nc` (Tables 22.4.1 and 22.4.2): `4K`, `2K + 2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiNc_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNc (z + 4 * completeEllipticK k) k = jacobiNc z k ∧
      jacobiNc (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
          jacobiNc z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiNc_shift hk _).2.2.2.1, (jacobiNc_shift hk z).2.2.2.1, neg_neg], (jacobiNc_shift hk
          z).2.2.2.2.1⟩

/-- Periods of `ds` (Tables 22.4.1 and 22.4.2): `4K`, `2K + 2iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiDs_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDs (z + 4 * completeEllipticK k) k = jacobiDs z k ∧
      jacobiDs (z + 2 * completeEllipticK k + 2 * (I * completeEllipticKPrime k)) k =
          jacobiDs z k :=
  ⟨by rw [show z + 4 * completeEllipticK k = z + 2 * completeEllipticK k + 2 *
        completeEllipticK k by ring,
      (jacobiDs_shift hk _).2.2.2.1, (jacobiDs_shift hk z).2.2.2.1, neg_neg], (jacobiDs_shift hk
          z).2.2.2.2.1⟩

/-- Periods of `dn` (Tables 22.4.1 and 22.4.2): `2K`, `4iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiDn_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiDn (z + 2 * completeEllipticK k) k = jacobiDn z k ∧
      jacobiDn (z + 4 * (I * completeEllipticKPrime k)) k = jacobiDn z k :=
  ⟨(jacobiDn_shift hk z).2.2.2.1, by
    rw [show z + 4 * (I * completeEllipticKPrime k) =
        z + 2 * (I * completeEllipticKPrime k) + 2 * (I * completeEllipticKPrime k) by ring,
      (jacobiDn_shift hk _).2.2.2.2.2, (jacobiDn_shift hk z).2.2.2.2.2, neg_neg]⟩

/-- Periods of `nd` (Tables 22.4.1 and 22.4.2): `2K`, `4iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiNd_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiNd (z + 2 * completeEllipticK k) k = jacobiNd z k ∧
      jacobiNd (z + 4 * (I * completeEllipticKPrime k)) k = jacobiNd z k :=
  ⟨(jacobiNd_shift hk z).2.2.2.1, by
    rw [show z + 4 * (I * completeEllipticKPrime k) =
        z + 2 * (I * completeEllipticKPrime k) + 2 * (I * completeEllipticKPrime k) by ring,
      (jacobiNd_shift hk _).2.2.2.2.2, (jacobiNd_shift hk z).2.2.2.2.2, neg_neg]⟩

/-- Periods of `sc` (Tables 22.4.1 and 22.4.2): `2K`, `4iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiSc_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiSc (z + 2 * completeEllipticK k) k = jacobiSc z k ∧
      jacobiSc (z + 4 * (I * completeEllipticKPrime k)) k = jacobiSc z k :=
  ⟨(jacobiSc_shift hk z).2.2.2.1, by
    rw [show z + 4 * (I * completeEllipticKPrime k) =
        z + 2 * (I * completeEllipticKPrime k) + 2 * (I * completeEllipticKPrime k) by ring,
      (jacobiSc_shift hk _).2.2.2.2.2, (jacobiSc_shift hk z).2.2.2.2.2, neg_neg]⟩

/-- Periods of `cs` (Tables 22.4.1 and 22.4.2): `2K`, `4iK'`. -/
@[dlmf 22.4.T1, dlmf 22.4.T2]
theorem jacobiCs_periodic {k : ℂ} (hk : k ∈ jacobiModulusDomain) (z : ℂ) :
    jacobiCs (z + 2 * completeEllipticK k) k = jacobiCs z k ∧
      jacobiCs (z + 4 * (I * completeEllipticKPrime k)) k = jacobiCs z k :=
  ⟨(jacobiCs_shift hk z).2.2.2.1, by
    rw [show z + 4 * (I * completeEllipticKPrime k) =
        z + 2 * (I * completeEllipticKPrime k) + 2 * (I * completeEllipticKPrime k) by ring,
      (jacobiCs_shift hk _).2.2.2.2.2, (jacobiCs_shift hk z).2.2.2.2.2, neg_neg]⟩

end DLMF.JacobiElliptic
