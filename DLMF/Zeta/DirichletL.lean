/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Zeta.Hurwitz.SpecialValues
import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Dirichlet `L`-functions

Dirichlet `L`-functions (DLMF §25.15): the pole of the principal `L`-function, the
representation by Hurwitz zeta functions, the Gauss sum, the functional equation, zeros and
the values at `s = 0`.

## Main results

* `LFunction_one_residue`: the simple pole of `L(s, χ₁)` at `s = 1` (DLMF §25.15(i)).
* `LFunction_eq_sum_hurwitzZeta`: DLMF 25.15.3.
* `gaussSum_stdAddChar_eq_sum`: the Gauss sum of DLMF 25.15.6.
* `LFunction_one_sub_of_isPrimitive`: the functional equation DLMF 25.15.5.
* `LFunction_neg_two_mul_nat_eq_zero`: the trivial zeros for even characters (DLMF 25.15.7).
* `eq_trivial_zero_of_LFunction_eq_zero`, `infinite_LFunction_zeros_criticalStrip`,
  `LFunction_one_sub_conj_eq_zero`, `LFunction_one_sub_conj_eq_zero'`: the zeros of primitive
  `L`-functions (DLMF §25.15(ii)).
* `LFunction_zero_of_ne_one`, `LFunction_one_zero`: DLMF 25.15.10.

## Implementation notes

DLMF's `L(s, χ)` for a Dirichlet character `χ (mod k)` is Mathlib's
`DirichletCharacter.LFunction χ s` (`χ : DirichletCharacter ℂ k`), the meromorphic continuation
of `LSeries χ`; it is defined in Mathlib as `k^{-s} ∑_{j mod k} χ(j) ζ(s, j/k)` with Mathlib's
Hurwitz zeta function, which is DLMF 25.15.3. The principal character `χ₁ (mod k)` is `1`, the
complex conjugate character `χ̄` is `star χ` (`= χ⁻¹`, `MulChar.star_eq_inv`), and DLMF's Gauss
sum `G(χ) = ∑_{r=1}^{k-1} χ(r) e^{2πir/k}` (25.15.6) is `gaussSum χ ZMod.stdAddChar` for
`k ≥ 2` (`gaussSum_stdAddChar_eq_sum`).

Implicit conditions: for the modulus `k = 1` (the trivial character, which is primitive and
principal) DLMF's finite sums `∑_{r=1}^{k-1}` are empty, so 25.15.3, 25.15.6 (hence 25.15.5)
and the case `χ = χ₁` of 25.15.10 (`L(0, χ₁) = 0`; in fact `L(0, χ₁) = ζ(0) = -1/2` for
`k = 1`) need `k ≥ 2`; 25.15.7 at `n = 0` likewise. The functional equation 25.15.5 is stated
with Mathlib's Gauss sum, which makes it valid also for `k = 1`; it needs `s ≠ 0, -1, -2, …`
(implicit: there `Γ(s)` has a pole and the right side is a limit).

The proof of `infinite_LFunction_zeros_criticalStrip` uses the TauCeti Hadamard theory of the
entire completion `TauCeti.LFunctions.dirichletData`: if there were finitely many zeros, the
real part of its logarithmic derivative at real `σ → ∞` would stay bounded, while the digamma
term grows like `log σ`.

Upstream pointers for 25.15.1, 25.15.2, 25.15.4, 25.15.8, 25.15.9 and the analyticity
statements of §25.15(i) are in `DLMF.Zeta.MathlibCoverageB`.
-/

public section

open Complex Filter Set HurwitzZeta DirichletCharacter
open scoped ZMod
open scoped Real Topology ComplexConjugate

noncomputable section

namespace DLMF.Zeta

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- A Dirichlet character of modulus `N ≠ 1` vanishes at `0`. -/
private lemma dirichletCharacter_map_zero_of_ne_one {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) : χ 0
    = 0 := by
  have := ZMod.nontrivial_iff.mpr hN
  exact MulChar.map_zero χ

/-- Reindexing a sum over `ZMod N` as a sum over `0 ≤ r < N`. -/
private lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod N → M) :
    ∑ j : ZMod N, f j = ∑ r ∈ Finset.range N, f (r : ZMod N) := by
  refine Finset.sum_bij' (fun j _ => j.val) (fun r _ => (r : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro j _; simpa using ZMod.val_lt j
  · intro r _; simp
  · intro j _; simp
  · intro r hr; simpa using ZMod.val_cast_of_lt (Finset.mem_range.mp hr)
  · intro j _; simp

/-- **Pole of the principal `L`-function** (DLMF §25.15(i)): `L(s, χ₁)` has a simple pole at `s = 1`
with residue `φ(k)/k`. -/
@[dlmf 25.15.i]
theorem LFunction_one_residue :
    Tendsto (fun s => (s - 1) * LFunction (1 : DirichletCharacter ℂ N) s) (𝓝[≠] 1)
      (𝓝 ((N.totient : ℂ) / N)) := by
  have h := LFunctionTrivChar_residue_one (N := N)
  have hQ : ((N.totient : ℚ) / N) = ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hC : ((N.totient : ℂ) / N) = ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) := by
    have := congrArg (fun q : ℚ => (q : ℂ)) hQ
    push_cast at this
    exact this
  rw [hC]
  exact h

/-- **`L` as a combination of Hurwitz zeta functions** (DLMF 25.15.3): for `k ≥ 2` (implicit
condition), `L(s, χ) = k^{-s} ∑_{r=1}^{k-1} χ(r) ζ(s, r/k)`, for all `s` (Mathlib's definition; at
`s = 1` for `χ = χ₁` both sides carry the same junk value). -/
@[dlmf 25.15.E3]
theorem LFunction_eq_sum_hurwitzZeta (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) (s : ℂ) :
    LFunction χ s = (N : ℂ) ^ (-s) *
      ∑ r ∈ Finset.Ico 1 N, χ r * hurwitzZeta ((r / N : ℝ) : UnitAddCircle) s := by
  simp only [DirichletCharacter.LFunction, ZMod.LFunction]
  rw [sum_zmod_eq_sum_range (fun j => χ j * hurwitzZeta (ZMod.toAddCircle j) s),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero (NeZero.ne N))]
  simp only [Nat.cast_zero, dirichletCharacter_map_zero_of_ne_one hN, zero_mul, zero_add,
      ZMod.toAddCircle_natCast]

/-- **The Gauss sum** (DLMF 25.15.6): for `k ≥ 2`, Mathlib's `gaussSum χ ZMod.stdAddChar` is
`G(χ) = ∑_{r=1}^{k-1} χ(r) e^{2πir/k}`. -/
@[dlmf 25.15.E6]
theorem gaussSum_stdAddChar_eq_sum (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) :
    gaussSum χ ZMod.stdAddChar = ∑ r ∈ Finset.Ico 1 N, χ r * cexp (2 * π * I * r / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range (fun j => χ j * ZMod.stdAddChar j), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero (NeZero.ne N))]
  simp only [Nat.cast_zero, dirichletCharacter_map_zero_of_ne_one hN, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := ZMod.stdAddChar_coe (N := N) (r : ℤ)
  simp only [Int.cast_natCast] at this
  rw [this]

/-- **Functional equation** (DLMF 25.15.5): for a primitive character `χ (mod k)`,
`L(1-s, χ) = (k^{s-1} Γ(s)/(2π)^s)(e^{-πis/2} + χ(-1) e^{πis/2}) G(χ) L(s, χ̄)`, with
`G(χ) = gaussSum χ ZMod.stdAddChar` (25.15.6 for `k ≥ 2`). Conditions: `s ≠ 0, -1, -2, …`
(implicit) and, for `k = 1`, `s ≠ 1`. -/
@[dlmf 25.15.E5]
theorem LFunction_one_sub_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hN : N ≠ 1 ∨ s ≠ 1) :
    LFunction χ (1 - s) = (N : ℂ) ^ (s - 1) * Gamma s / (2 * π) ^ s *
      (cexp (-π * I * s / 2) + χ (-1) * cexp (π * I * s / 2)) * gaussSum χ ZMod.stdAddChar *
        LFunction (star χ) s := by
  have hs' : (χ : ZMod N → ℂ) 0 = 0 ∨ s ≠ 1 := hN.imp_left dirichletCharacter_map_zero_of_ne_one
  have h := ZMod.LFunction_one_sub (χ : ZMod N → ℂ) hs hs'
  have hm1 : χ⁻¹ (-1) = χ (-1) := by
    rw [MulChar.inv_apply_eq_inv']
    rcases χ.even_or_odd with he | ho
    · rw [show χ (-1) = 1 from he, inv_one]
    · rw [show χ (-1) = -1 from ho, inv_neg, inv_one]
  have hF1 : 𝓕 (χ : ZMod N → ℂ) =
      fun k => (χ (-1) * gaussSum χ ZMod.stdAddChar) * χ⁻¹ k := by
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, show -k = -1 * k by ring, map_mul, hm1]
    ring
  have hF2 : 𝓕 (fun x => (χ : ZMod N → ℂ) (-x)) =
      fun k => gaussSum χ ZMod.stdAddChar * χ⁻¹ k := by
    rw [ZMod.dft_comp_neg]
    funext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg]
    ring
  have hlin : ∀ (c : ℂ) (Φ : ZMod N → ℂ),
      ZMod.LFunction (fun k => c * Φ k) s = c * ZMod.LFunction Φ s := by
    intro c Φ
    simp only [ZMod.LFunction, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [DirichletCharacter.LFunction]
  rw [h, hF1, hF2, hlin, hlin, MulChar.star_eq_inv, cpow_neg]
  ring

/-! ### §25.15(ii) Zeros -/

/-- **Trivial zeros, even characters** (DLMF 25.15.7): `L(-2n, χ) = 0` for `n = 0, 1, 2, …` if
`χ(-1) = 1`, for every even character `χ (mod k)` with `k ≥ 2` (DLMF: `χ` primitive; stronger
than DLMF apart from the implicit condition `k ≥ 2`, needed at `n = 0`). -/
@[dlmf 25.15.E7]
theorem LFunction_neg_two_mul_nat_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ.Even)
    (hN : N ≠ 1) (n : ℕ) : LFunction χ (-(2 * n)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, neg_zero]
    simp only [DirichletCharacter.LFunction]
    rw [ZMod.LFunction_apply_zero_of_even hχ.to_fun, dirichletCharacter_map_zero_of_ne_one hN]
    simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact hχ.LFunction_neg_two_mul_nat n

/-- The Gauss sum of a primitive character does not vanish (Fourier inversion on `ZMod N`). -/
private lemma gaussSum_stdAddChar_ne_zero_of_isPrimitive {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 := by
  intro hG
  have hF : 𝓕 (χ : ZMod N → ℂ) = 0 := by
    funext k; rw [hχ.fourierTransform_eq_inv_mul_gaussSum, hG, mul_zero]; rfl
  have h2 := congrFun (ZMod.dft_dft (χ : ZMod N → ℂ)) (-1)
  rw [hF, map_zero] at h2
  simp only [Pi.zero_apply, neg_neg, MulChar.map_one, smul_eq_mul, mul_one] at h2
  exact (NeZero.ne N) (by exact_mod_cast h2.symm)

/-- **The only zeros in `Re s < 0`** (DLMF §25.15(ii)): for a primitive character `χ (mod k)`,
`k ≥ 2`, the zeros of `L(s, χ)` with `Re s < 0` are the trivial zeros `-2n` (`χ` even) and
`-2n - 1` (`χ` odd). -/
@[dlmf 25.15.ii]
theorem eq_trivial_zero_of_LFunction_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : N ≠ 1) {s : ℂ} (hs : s.re < 0) (h0 : LFunction χ s = 0) :
    (χ.Even ∧ ∃ n : ℕ, s = -(2 * n)) ∨ (χ.Odd ∧ ∃ n : ℕ, s = -(2 * n) - 1) := by
  set w := 1 - s with hw
  have hwre : 1 < w.re := by simp [hw]; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := fun n h => by
    have := congrArg Complex.re h; simp at this; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hFE := LFunction_one_sub_of_isPrimitive hχ hwn (Or.inl hN)
  rw [hw, sub_sub_cancel, ← hw, h0] at hFE
  have hL : LFunction (star χ) w ≠ 0 :=
    LFunction_ne_zero_of_one_le_re (star χ) (Or.inr fun h => by rw [h] at hwre; simp at hwre)
      hwre.le
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2π : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hE : cexp (-π * I * w / 2) + χ (-1) * cexp (π * I * w / 2) = 0 := by
    rcases mul_eq_zero.mp hFE.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exfalso
          rcases div_eq_zero_iff.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact cpow_ne_zero_iff.mpr (Or.inl hN0) h
            · exact Gamma_ne_zero_of_re_pos (by linarith) h
          · exact cpow_ne_zero_iff.mpr (Or.inl h2π) h
        · exact h
      · exact absurd h (gaussSum_stdAddChar_ne_zero_of_isPrimitive hχ)
    · exact absurd h hL
  rcases χ.even_or_odd with he | ho
  · left
    refine ⟨he, ?_⟩
    rw [show χ (-1) = 1 from he, one_mul] at hE
    have hc : Complex.cos (π * w / 2) = 0 := by
      have : Complex.cos (π * w / 2) = (cexp (-π * I * w / 2) + cexp (π * I * w / 2)) / 2 := by
        rw [Complex.cos]; ring_nf
      rw [this, hE, zero_div]
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
    have hwk : w = 2 * k + 1 := by
      have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      apply mul_left_cancel₀ hπ; linear_combination 2 * hk
    have hk0 : 0 < k := by
      have := congrArg Complex.re hwk; simp at this
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    refine ⟨k.toNat, ?_⟩
    rw [show ((k.toNat : ℕ) : ℂ) = (k : ℂ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0.le]]
    linear_combination -hwk + hw
  · right
    refine ⟨ho, ?_⟩
    rw [show χ (-1) = -1 from ho] at hE
    have hc : Complex.sin (π * w / 2) = 0 := by
      have : Complex.sin (π * w / 2) = (cexp (-π * I * w / 2) + -1 * cexp (π * I * w / 2)) *
          (I / 2) := by
        rw [Complex.sin]; ring_nf
      rw [this, hE, zero_mul]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hc
    have hwk : w = 2 * k := by
      have hπ : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      apply mul_left_cancel₀ hπ; linear_combination 2 * hk
    have hk0 : 0 < k := by
      have := congrArg Complex.re hwk; simp at this
      have : (0 : ℝ) < k := by linarith
      exact_mod_cast this
    refine ⟨(k - 1).toNat, ?_⟩
    rw [show (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring]
    linear_combination -hwk + hw

/-- `L(s̄, χ̄) = conj L(s, χ)` for a non-principal Dirichlet character. -/
private lemma LFunction_star_conj {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    LFunction (star χ) (conj s) = conj (LFunction χ s) := by
  have hχ' : star χ ≠ 1 := by
    rw [MulChar.star_eq_inv]; exact fun h => hχ (inv_eq_one.mp h)
  set F : ℂ → ℂ := conj ∘ LFunction χ ∘ conj
  have hF : Differentiable ℂ F := fun z => by
    have := (differentiable_LFunction hχ (conj z)).conj_conj
    simpa [F] using this
  have hG : Differentiable ℂ (LFunction (star χ)) := differentiable_LFunction hχ'
  have heq : LFunction (star χ) = F := by
    have hEq := (hG.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hF.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ (2 : ℂ)) ?_
    · funext z; exact hEq (mem_univ z)
    have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with t ht
    have ht' : 1 < (conj t).re := by simpa using ht
    simp only [F, Function.comp_apply]
    rw [LFunction_eq_LSeries _ ht, LFunction_eq_LSeries _ ht', LSeries, LSeries, conj_tsum]
    congr 1; funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀]
    congr 1
    rw [cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm]), conj_conj,
      Complex.conj_natCast]
  rw [heq]
  simp [F]

open TauCeti.LFunctions in
/-- A zero of the entire completion of a primitive `L`-function is a zero of `L` in the open
critical strip. -/
private theorem LZeros.LFunction_eq_zero_of_entireCompletion_eq_zero {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hρ : (dirichletData χ hχ).entireCompletion ρ = 0) :
    ρ.re ∈ Set.Ioo 0 1 ∧ LFunction χ ρ = 0 := by
  have hre := re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ
  refine ⟨hre, ?_⟩
  by_cases hne : χ ≠ 1
  · exact (dirichletData_entireCompletion_eq_zero_iff χ hχ hne hre.1).mp hρ
  · push Not at hne
    obtain rfl : N = 1 := hχ.eq_one_iff.mp hne
    have h0 : ρ ≠ 0 := by rintro rfl; simp at hre
    have h1 : ρ ≠ 1 := by rintro rfl; simp at hre
    rw [dirichletData_modOne, riemannZetaData_entireCompletion,
      zetaEntireCompletion_eq_mul h0 h1] at hρ
    have hΛ : completedRiemannZeta ρ = 0 := by simpa [h0, sub_ne_zero.mpr h1] using hρ
    rw [LFunction_modOne_eq, riemannZeta_def_of_ne_zero h0, hΛ, zero_div]

open TauCeti.LFunctions in
/-- The logarithmic derivative of `z (z - 1)` has nonnegative real part on `(1, ∞)`. -/
private theorem LZeros.re_logDeriv_mul_sub_one_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (logDeriv (fun z : ℂ => z * (z - 1)) σ).re := by
  have hd : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * ((σ : ℂ) - 1) + σ * 1) σ :=
    (hasDerivAt_id (σ : ℂ)).mul ((hasDerivAt_id (σ : ℂ)).sub_const 1)
  rw [logDeriv_apply, hd.deriv,
    show (1 * ((σ : ℂ) - 1) + σ * 1) / (σ * (σ - 1)) = (((2 * σ - 1) / (σ * (σ - 1)) : ℝ) : ℂ) by
      push_cast; ring, ofReal_re]
  have : 0 < σ - 1 := by linarith
  have : 0 < 2 * σ - 1 := by linarith
  positivity

open TauCeti.LFunctions in
/-- On `(1, ∞)` the real part of the logarithmic derivative of the entire completion is at least
that of `Γ-factor × L`. -/
private theorem LZeros.re_logDeriv_le {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv χ.gammaFactor σ + logDeriv χ.LFunction σ).re ≤
      (logDeriv (dirichletData χ hχ).entireCompletion σ).re := by
  have hs : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : 1 ≤ (σ : ℂ).re := by simp; linarith
  have hσ1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hσ0 : (σ : ℂ) ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  by_cases hne : χ ≠ 1
  · have hL := LFunction_ne_zero_of_one_le_re χ (.inl hne) hs1
    rw [logDeriv_dirichletData_entireCompletion χ hχ hne hs hL, add_assoc]
    simp only [add_re] at *
    have : 0 ≤ ((Real.log N : ℂ) / 2).re := by
      rw [div_ofNat_re, ofReal_re]
      exact div_nonneg (Real.log_natCast_nonneg N) zero_le_two
    linarith
  · push Not at hne
    obtain rfl : N = 1 := hχ.eq_one_iff.mp hne
    have hL := LFunction_ne_zero_of_one_le_re χ (.inr hσ1) hs1
    have hΛ : χ.completedLFunction σ ≠ 0 := by
      rw [χ.LFunction_eq_completed_div_gammaFactor σ (.inl hσ0)] at hL
      exact left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hL)
    have heq : (dirichletData χ hχ).entireCompletion =ᶠ[nhds (σ : ℂ)]
        (fun z : ℂ => z * (z - 1)) * χ.completedLFunction := by
      filter_upwards [eventually_ne_nhds hσ0, eventually_ne_nhds hσ1] with z hz0 hz1
      rw [Pi.mul_apply, dirichletData_modOne, riemannZetaData_entireCompletion,
        completedLFunction_modOne_eq, zetaEntireCompletion_eq_mul hz0 hz1]
    rw [(logDeriv_congr_nhds heq).eq_of_nhds,
      logDeriv_mul (σ : ℂ)
        (show (σ : ℂ) * ((σ : ℂ) - 1) ≠ 0 from mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1)) hΛ
        (by fun_prop)
        (χ.differentiableAt_completedLFunction σ (.inl hσ0) (.inl hσ1)),
      χ.logDeriv_completedLFunction hs (.inl hσ1) hL]
    simp only [add_re]
    linarith [LZeros.re_logDeriv_mul_sub_one_nonneg hσ]

open scoped LSeries.notation in
/-- For `σ ≥ 2`, `|L'/L(σ, χ)| ≤ Σ Λ(n) n^{-2}`. -/
private theorem LZeros.norm_logDeriv_LFunction_le (χ : DirichletCharacter ℂ N) {σ : ℝ}
    (hσ : 2 ≤ σ) :
    ‖logDeriv χ.LFunction σ‖ ≤
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖ := by
  have hs : 1 < (σ : ℂ).re := by simp; linarith
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have heq : logDeriv χ.LFunction σ = -LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) σ := by
    rw [LSeries_twist_vonMangoldt_eq χ hs, logDeriv_apply, deriv_LFunction_eq_deriv_LSeries χ hs,
      LFunction_eq_LSeries χ hs, neg_div, neg_neg]
  rw [heq, norm_neg, LSeries]
  have hsum1 := (summable_norm_iff.mpr (LSeriesSummable_twist_vonMangoldt χ hs))
  have hsum2 := (summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt h2))
  refine (norm_tsum_le_tsum_norm hsum1).trans (hsum1.tsum_le_tsum (fun n => ?_) hsum2)
  refine (LSeries.norm_term_le _ ?_).trans
    (LSeries.norm_term_le_of_re_le_re _ (by simpa using hσ) n)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

open TauCeti.LFunctions in
/-- **Infinitely many zeros in the critical strip** (DLMF §25.15(ii)), for primitive `χ`. -/
@[dlmf 25.15.ii]
theorem infinite_LFunction_zeros_criticalStrip {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) :
    {s : ℂ | 0 ≤ s.re ∧ s.re ≤ 1 ∧ LFunction χ s = 0}.Infinite := by
  classical
  intro hfin
  set E := (dirichletData χ hχ).entireCompletion with hE
  set D := MeromorphicOn.divisor E Set.univ
  have hsupp (ρ : ℂ) (hρ : ρ ∈ D.support) : E ρ = 0 :=
    ((dirichletData_hasMeromorphicContinuation χ hχ).analyticAt_entireCompletion ρ
      ).apply_eq_zero_of_divisor_ne_zero hρ
  have hDfin : D.support.Finite := hfin.subset fun ρ hρ => by
    obtain ⟨hre, hL⟩ := LZeros.LFunction_eq_zero_of_entireCompletion_eq_zero hχ (hsupp ρ hρ)
    exact ⟨hre.1.le, hre.2.le, hL⟩
  have : Finite D.support := hDfin.to_subtype
  set M : ℝ := ∑' ρ : D.support, ((D ρ).toNat : ℝ)
  have hupper (σ : ℝ) (hσ : 2 ≤ σ) : (logDeriv E σ).re ≤ M := by
    rw [hE, re_logDeriv_dirichletData_entireCompletion_eq_tsum χ hχ
      (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ (by simp; linarith))]
    refine Summable.tsum_le_tsum (fun ρ => ?_) (Summable.of_finite) (Summable.of_finite)
    have hρ := (LZeros.LFunction_eq_zero_of_entireCompletion_eq_zero hχ (hsupp ρ ρ.2)).1
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    have hw : 1 ≤ ((σ : ℂ) - ρ).re := by simp; linarith [hρ.2]
    calc (1 / ((σ : ℂ) - ρ)).re ≤ ‖1 / ((σ : ℂ) - ρ)‖ := re_le_norm _
      _ = 1 / ‖(σ : ℂ) - ρ‖ := by rw [norm_div, norm_one]
      _ ≤ 1 := by
        rw [div_le_one (by linarith [re_le_norm ((σ : ℂ) - ρ)])]
        exact hw.trans (re_le_norm _)
  set B := ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖
  have hlower (σ : ℝ) (hσ : 3 ≤ σ) :
      Real.log (σ / 2 - 1) / 2 - Real.log Real.pi / 2 - B ≤ (logDeriv E σ).re := by
    refine le_trans ?_ (LZeros.re_logDeriv_le hχ (by linarith))
    rw [add_re, χ.logDeriv_gammaFactor_eq_digamma
      (χ.gammaFactor_ne_zero_of_re_pos (by simp; linarith))]
    set d : ℝ := if χ.Even then 0 else 1 with hd
    have hd0 : 0 ≤ d := by rw [hd]; split_ifs <;> norm_num
    have harg : ((σ : ℂ) + if χ.Even then 0 else 1) / 2 = (((σ + d) / 2 : ℝ) : ℂ) := by
      rw [hd]; split_ifs <;> push_cast <;> ring
    have hψ : Real.log (σ / 2 - 1) ≤ Real.digamma ((σ + d) / 2) := by
      have hx : 0 < (σ + d) / 2 - 1 := by linarith
      have h := (Real.digamma_le_log_le hx).2
      rw [sub_add_cancel] at h
      exact (Real.log_le_log (by linarith) (by linarith)).trans h
    have hLb := LZeros.norm_logDeriv_LFunction_le χ (σ := σ) (by linarith)
    have hre := neg_abs_le (logDeriv χ.LFunction σ).re
    have habs := abs_re_le_norm (logDeriv χ.LFunction σ)
    rw [harg, digamma_ofReal, sub_re, div_ofNat_re, div_ofNat_re, ofReal_re, ofReal_re]
    linarith
  set K : ℝ := 2 * (M + Real.log Real.pi / 2 + B + 1) with hK
  have h1 := hupper (2 * Real.exp K + 3) (by linarith [Real.exp_pos K])
  have h2 := hlower (2 * Real.exp K + 3) (by linarith [Real.exp_pos K])
  have h3 : K ≤ Real.log ((2 * Real.exp K + 3) / 2 - 1) := by
    rw [show (2 * Real.exp K + 3) / 2 - 1 = Real.exp K + 1 / 2 by ring]
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos K) (by linarith)
  linarith [hK]

/-- **Symmetry about the critical line** (DLMF §25.15(ii)): for primitive `χ (mod k)`, `k ≥ 2`, if
`ρ ≠ 0` is a zero in the closed critical strip then so is `1 - ρ̄`. (Not necessarily symmetric
about the real axis: `ρ̄` is a zero of `L(s, χ̄)`.) Correction: DLMF states the symmetry for all
zeros in `0 ≤ ℜ s ≤ 1`, but for even `χ` the trivial zero `s = 0` lies in that strip while
`L(1, χ) ≠ 0`; see `LFunction_zero_eq_zero_and_LFunction_one_sub_conj_zero_ne_zero`. This is
stronger than DLMF, which assumes `ρ` in the closed critical strip `0 ≤ ℜ ρ ≤ 1`; the bound
`ℜ ρ ≤ 1` is not needed. -/
@[dlmf 25.15.ii]
theorem LFunction_one_sub_conj_eq_zero' {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : N ≠ 1) {ρ : ℂ} (h0 : 0 ≤ ρ.re) (hρ0 : ρ ≠ 0) (hρ : LFunction χ ρ = 0) :
    LFunction χ (1 - (starRingEnd ℂ) ρ) = 0 := by
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    apply hN
    rw [IsPrimitive, conductor_one] at hχ
    exact hχ.symm
  have hs : ∀ n : ℕ, conj ρ ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    have hn : (n : ℝ) = 0 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact hρ0 (Complex.ext (by simp; linarith) (by simpa using him))
  rw [LFunction_one_sub_of_isPrimitive hχ hs (Or.inl hN), LFunction_star_conj hχ1, hρ,
    map_zero, mul_zero]

/-- **Symmetry about the critical line** (DLMF §25.15(ii)): for primitive `χ (mod k)`, `k ≥ 2`, if
`ρ ≠ 0` is a zero in the closed critical strip then so is `1 - ρ̄`. (Not necessarily symmetric
about the real axis: `ρ̄` is a zero of `L(s, χ̄)`.) Correction: DLMF states the symmetry for all
zeros in `0 ≤ ℜ s ≤ 1`, but for even `χ` the trivial zero `s = 0` lies in that strip while
`L(1, χ) ≠ 0`; see `LFunction_zero_eq_zero_and_LFunction_one_sub_conj_zero_ne_zero`. -/
@[dlmf 25.15.ii]
theorem LFunction_one_sub_conj_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : N ≠ 1) {ρ : ℂ} (h0 : 0 ≤ ρ.re) (_h1 : ρ.re ≤ 1) (hρ0 : ρ ≠ 0)
    (hρ : LFunction χ ρ = 0) :
    LFunction χ (1 - (starRingEnd ℂ) ρ) = 0 :=
  LFunction_one_sub_conj_eq_zero' hχ hN h0 hρ0 hρ

/-- **Evidence that `LFunction_one_sub_conj_eq_zero` needs `ρ ≠ 0`** (DLMF's closed-strip
wording is too broad): for an even character
`χ ≠ χ₁ (mod k)`, `k ≥ 2` (e.g. a primitive even character such as the quadratic character
mod 5), `ρ = 0` is a zero with `0 ≤ Re ρ ≤ 1`, but `L(1 - ρ̄, χ) = L(1, χ) ≠ 0`. (The trivial zero
at `s = 0` lies on the boundary of the closed critical strip; hence the hypothesis `ρ ≠ 0`.) -/
private lemma LFunction_zero_eq_zero_and_LFunction_one_sub_conj_zero_ne_zero
    {χ : DirichletCharacter ℂ N} (hχ : χ.Even)
    (hN : N ≠ 1) (h1 : χ ≠ 1) :
    LFunction χ 0 = 0 ∧ LFunction χ (1 - (starRingEnd ℂ) 0) ≠ 0 := by
  refine ⟨by simpa using LFunction_neg_two_mul_nat_eq_zero hχ hN 0, ?_⟩
  rw [map_zero, sub_zero]
  exact LFunction_apply_one_ne_zero h1

/-- **`L(0, χ)`** (DLMF 25.15.10), non-principal case: `L(0, χ) = -(1/k) ∑_{r=1}^{k-1} r χ(r)` for
`χ ≠ χ₁`. -/
@[dlmf 25.15.E10]
theorem LFunction_zero_of_ne_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    LFunction χ 0 = -(1 / N) * ∑ r ∈ Finset.Ico 1 N, (r : ℂ) * χ r := by
  have hN : N ≠ 1 := fun h => hχ (level_one' χ h)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum : ∑ r ∈ Finset.Ico 1 N, χ r = 0 := by
    have h := MulChar.sum_eq_zero_of_ne_one hχ
    rw [sum_zmod_eq_sum_range (fun j => χ j), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero (NeZero.ne N))] at h
    simpa [dirichletCharacter_map_zero_of_ne_one hN] using h
  rw [LFunction_eq_sum_hurwitzZeta χ hN 0, neg_zero, cpow_zero, one_mul]
  have hterm : ∀ r ∈ Finset.Ico 1 N, χ r * hurwitzZeta ((r / N : ℝ) : UnitAddCircle) 0 =
      1 / 2 * χ r - 1 / N * ((r : ℂ) * χ r) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have h1 : (0 : ℝ) < r / N := by
      have : (0 : ℝ) < r := by exact_mod_cast hr.1
      positivity
    have h2 : (r : ℝ) / N ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hr.2.le
    rw [hurwitzZeta_zero_eq_one_half_sub h1 h2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum]
  ring

/-- **`L(0, χ₁) = 0`** (DLMF 25.15.10), principal case, for `k ≥ 2` (implicit condition; for
`k = 1`, `L(0, χ₁) = ζ(0) = -1/2`). -/
@[dlmf 25.15.E10]
theorem LFunction_one_zero (hN : N ≠ 1) : LFunction (1 : DirichletCharacter ℂ N) 0 = 0 := by
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := N) (by norm_num : (0 : ℂ) ≠ 1)
  simp only [LFunctionTrivChar] at h
  rw [h]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr
    (lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) (Ne.symm hN))
  rw [Finset.prod_eq_zero hp (by simp), zero_mul]

end DLMF.Zeta

end
