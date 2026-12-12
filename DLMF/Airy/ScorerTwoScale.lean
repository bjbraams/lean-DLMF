/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Asymptotics.LaplaceSectors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import DLMF.Airy.Basic.Scorer
import DLMF.Airy.IntegralTools
import DLMFMathlib.Analysis.SpecialFunctions.ImproperIntegralsExtra
import DLMF.Airy.Scorer.Expansions
import DLMF.Airy.Scorer.Representations
import DLMF.Airy.Asymptotics.RotatedBi
import DLMF.Gamma.IntegralRepresentations.FrullaniAndMoments
import DLMFMathlib.Analysis.SpecialFunctions.Complex.ArgLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Two-scale exponential asymptotics of Scorer functions

The two-scale exponential expansion of the Scorer function `Hi` in `|arg z| ≤ π - δ`.


## Main results

* `scorerHi_two_scale_expansion`: DLMF 9.12.29.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF.Confluent
open scoped Real Topology
open DLMF.Core

namespace DLMF.Airy

/-- The principal logarithm of a rotated point, when no branch cut is crossed. -/
theorem ScorerTwoScale.log_mul_exp {z : ℂ} (hz : z ≠ 0) {c : ℝ} (h1 : -π < arg z + c)
    (h2 : arg z + c ≤ π) : log (z * exp (c * I)) = log z + c * I := by
  rw [Complex.log, Complex.log, Complex.arg_mul_exp_ofReal_mul_I hz h1 h2, norm_mul,
    norm_exp_ofReal_mul_I, mul_one]
  push_cast; ring

/-- Principal powers of a rotated point, when no branch cut is crossed. -/
theorem ScorerTwoScale.cpow_mul_exp {z : ℂ} (hz : z ≠ 0) {c : ℝ} (h1 : -π < arg z + c)
    (h2 : arg z + c ≤ π) (s : ℂ) : (z * exp (c * I)) ^ s = z ^ s * exp (s * c * I) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero hz (exp_ne_zero _)), cpow_def_of_ne_zero hz,
    ScorerTwoScale.log_mul_exp hz h1 h2, ← Complex.exp_add]
  ring_nf

/-- Rotation by `c` maps a subset `S` of the sector `|arg z| ≤ α` into the sector
`|arg z| ≤ β` when `|arg z + c| ≤ β < π` on `S`. -/
theorem ScorerTwoScale.tendsto {α β c : ℝ} {S : Set ℂ}
    (h : ∀ z ∈ S, z ≠ 0 → |arg z| ≤ α → |arg z + c| ≤ β) (hβ : β < π) :
    Tendsto (fun z : ℂ => z * exp (c * I)) (DLMF.Core.sector α ⊓ 𝓟 S) (DLMF.Core.sector β) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ?_, tendsto_principal.mpr ?_⟩
  · refine (tendsto_comap.mono_left (inf_le_left.trans inf_le_left)).congr fun z => ?_
    simp only [Function.comp_apply, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  · have hA : ∀ᶠ z in DLMF.Core.sector α, z ≠ 0 ∧ |arg z| ≤ α :=
      mem_inf_of_right (mem_principal_self _)
    have hS : ∀ᶠ z in DLMF.Core.sector α ⊓ 𝓟 S, z ∈ S := mem_inf_of_right (mem_principal_self S)
    filter_upwards [hA.filter_mono inf_le_left, hS] with z ⟨hz0, hz⟩ hzS
    have hb := h z hzS hz0 hz
    refine ⟨mul_ne_zero hz0 (exp_ne_zero _), ?_⟩
    have := abs_le.mp hb
    rw [Complex.arg_mul_exp_ofReal_mul_I hz0 (by linarith) (by linarith)]; exact hb

/-- Eventual membership facts on a half-sector. -/
theorem ScorerTwoScale.eventually {α ε : ℝ} :
    ∀ᶠ z in DLMF.Core.sector α ⊓ 𝓟 {z : ℂ | 0 ≤ ε * arg z},
      z ≠ 0 ∧ |arg z| ≤ α ∧ 0 ≤ ε * arg z := by
  have hA : ∀ᶠ z in DLMF.Core.sector α, z ≠ 0 ∧ |arg z| ≤ α :=
    mem_inf_of_right (mem_principal_self _)
  have hS : ∀ᶠ z in DLMF.Core.sector α ⊓ 𝓟 {z : ℂ | 0 ≤ ε * arg z}, 0 ≤ ε * arg z :=
    mem_inf_of_right (mem_principal_self _)
  filter_upwards [hA.filter_mono inf_le_left, hS] with z h1 h2 using ⟨h1.1, h1.2, h2⟩

/-- On the half-sector `0 ≤ ε arg z` (`ε = ±1`), `arg z = ε |arg z|`. -/
private lemma ScorerTwoScale.arg_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hS : 0 ≤ ε * arg z) :
    arg z = ε * |arg z| := by
  rcases hε with rfl | rfl
  · rw [one_mul] at hS; rw [abs_of_nonneg hS]; ring
  · have : arg z ≤ 0 := by linarith
    rw [abs_of_nonpos this]; ring

/-- On the half-sector `0 ≤ ε arg z`, rotating by `-ε a` gives `|arg z - ε a| = ||arg z| - a|`. -/
private lemma ScorerTwoScale.abs_rotation {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z : ℂ} (hS : 0 ≤ ε * arg z)
    (a : ℝ) : |arg z + -ε * a| = |(|arg z| - a)| := by
  have habs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h := ScorerTwoScale.arg_eq hε hS
  calc |arg z + -ε * a| = |ε * (|arg z| - a)| := by congr 1; linear_combination h
    _ = _ := by rw [abs_mul, habs, one_mul]

/-- The rotation constants of 9.12.14 for `ε = ±1`, with `ω = e^{2πiε/3}`, `c' = -επ/3` and
`d = -2πε/3`: `ω = -e^{ic'}`, `ω³ = 1`, `e^{id/4} = e^{-πiε/6}`, `e^{3id/2} = -1` and
`e^{-2πiε/3} = e^{id}`. -/
private lemma ScorerTwoScale.constants {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    exp (ε * (2 * π * I / 3)) = -exp (((-ε * (π / 3) : ℝ) : ℂ) * I) ∧
      exp (ε * (2 * π * I / 3)) ^ 3 = 1 ∧
      exp ((1 / 4 : ℂ) * ((-ε * (2 * π / 3) : ℝ) : ℂ) * I) = exp (-ε * (π * I / 6)) ∧
      exp ((3 / 2 : ℂ) * ((-ε * (2 * π / 3) : ℝ) : ℂ) * I) = -1 ∧
      exp (-ε * (2 * π * I / 3)) = exp (((-ε * (2 * π / 3) : ℝ) : ℂ) * I) := by
  refine ⟨?_, ?_, by congr 1; push_cast; ring, ?_, by congr 1; push_cast; ring⟩
  · rcases hε with rfl | rfl
    · rw [show ((1 : ℝ) : ℂ) * (2 * π * I / 3) = ((-1 * (π / 3) : ℝ) : ℂ) * I + π * I by
        push_cast; ring, Complex.exp_add, exp_pi_mul_I]; ring
    · rw [show ((-1 : ℝ) : ℂ) * (2 * π * I / 3) = ((- -1 * (π / 3) : ℝ) : ℂ) * I - π * I by
        push_cast; ring, Complex.exp_sub, exp_pi_mul_I]; ring
  · rw [← Complex.exp_nat_mul]
    rcases hε with rfl | rfl
    · rw [show ((3 : ℕ) : ℂ) * (((1 : ℝ) : ℂ) * (2 * π * I / 3)) = 2 * π * I by push_cast; ring,
        exp_two_pi_mul_I]
    · rw [show ((3 : ℕ) : ℂ) * (((-1 : ℝ) : ℂ) * (2 * π * I / 3)) = -(2 * π * I) by
        push_cast; ring, Complex.exp_neg, exp_two_pi_mul_I, inv_one]
  · rcases hε with rfl | rfl
    · rw [show (3 / 2 : ℂ) * ((-1 * (2 * π / 3) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring,
        Complex.exp_neg, exp_pi_mul_I]; norm_num
    · rw [show (3 / 2 : ℂ) * ((- -1 * (2 * π / 3) : ℝ) : ℂ) * I = π * I by push_cast; ring,
        exp_pi_mul_I]

/-- On the half-sector `0 ≤ ε arg z` of `|arg z| ≤ π - δ`, rotation by `d = -2πε/3` turns the
`Ai` prefactor into the `Bi` prefactor, `2 e^{-πiε/6} P_Ai(z e^{id}) = P_Bi(z)`, and reverses
`ζ`. -/
private lemma ScorerTwoScale.prefactor {ε δ : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : 0 < δ)
    {z : ℂ} (hz0 : z ≠ 0)
    (hz : |arg z| ≤ π - δ) (hS : 0 ≤ ε * arg z) :
    2 * exp (-ε * (π * I / 6)) *
        airyPrefactor .ai (z * exp (((-ε * (2 * π / 3) : ℝ) : ℂ) * I)) = airyPrefactor .bi z ∧
      airyZetaComplex (z * exp (((-ε * (2 * π / 3) : ℝ) : ℂ) * I)) = -airyZetaComplex z := by
  have hπ := Real.pi_pos
  obtain ⟨-, -, hdq, hdh, -⟩ := ScorerTwoScale.constants hε
  have hb : |arg z + -ε * (2 * π / 3)| ≤ 2 * π / 3 := by
    rw [ScorerTwoScale.abs_rotation hε hS, abs_le]
    constructor <;> linarith [abs_nonneg (arg z)]
  have hb := abs_le.mp hb
  have e1 := ScorerTwoScale.cpow_mul_exp hz0 (c := -ε * (2 * π / 3)) (by linarith) (by linarith)
  have hz4 : z ^ (1 / 4 : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  have hzeta : airyZetaComplex (z * exp (((-ε * (2 * π / 3) : ℝ) : ℂ) * I)) =
      -airyZetaComplex z := by
    rw [airyZetaComplex, airyZetaComplex, e1, hdh]; ring
  refine ⟨?_, hzeta⟩
  rw [airyPrefactor, airyPrefactor, hzeta, neg_neg, e1, hdq]
  have : exp (-ε * (π * I / 6)) ≠ 0 := exp_ne_zero _
  have : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hπ).ne'
  field_simp

/-- DLMF 9.12.29 on the half-sector `0 ≤ ε arg z`, for `δ ≤ π/3`. -/
theorem ScorerTwoScale.half {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {δ : ℝ} (hδ : 0 < δ) (hδ3 : δ ≤ π / 3)
    (N M : ℕ) :
    IsBigO (DLMF.Core.sector (π - δ) ⊓ 𝓟 {z : ℂ | 0 ≤ ε * arg z})
      (fun z => scorerHi z + (1 / (π * z) *
        ∑ k ∈ Finset.range N, ((3 * k).factorial : ℂ) / (k.factorial * (3 * z ^ 3) ^ k)) -
          airyPrefactor .bi z * airyExponentialSum .bi M z)
      (fun z => ‖z‖ ^ (-(3 * N + 1 : ℤ)) + ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖) := by
  have hπ := Real.pi_pos
  set F := DLMF.Core.sector (π - δ) ⊓ 𝓟 {z : ℂ | 0 ≤ ε * arg z} with hF
  obtain ⟨hωc, hω3, -, -, hdω⟩ := ScorerTwoScale.constants hε
  set c' : ℝ := -ε * (π / 3) with hc'
  set d : ℝ := -ε * (2 * π / 3) with hd
  have ang1 : ∀ z : ℂ, 0 ≤ ε * arg z → |arg z| ≤ π - δ → |arg z + c'| ≤ 2 * π / 3 - δ := by
    intro z hS hz
    rw [hc', ScorerTwoScale.abs_rotation hε hS, abs_le]
    constructor <;> linarith [abs_nonneg (arg z)]
  have ang2 : ∀ z : ℂ, 0 ≤ ε * arg z → |arg z| ≤ π - δ → |arg z + d| ≤ 2 * π / 3 := by
    intro z hS hz
    rw [hd, ScorerTwoScale.abs_rotation hε hS, abs_le]
    constructor <;> linarith [abs_nonneg (arg z)]
  have T1 : Tendsto (fun z : ℂ => z * exp (c' * I)) F (DLMF.Core.sector (2 * π / 3 - δ)) :=
    ScorerTwoScale.tendsto (fun z hS _ hz => ang1 z hS hz) (by linarith)
  have T2 : Tendsto (fun z : ℂ => z * exp (d * I)) F (DLMF.Core.sector (π - δ)) :=
    ScorerTwoScale.tendsto (fun z hS _ hz => (ang2 z hS hz).trans (by linarith)) (by linarith)
  -- the rotation constants
  set ω : ℂ := exp (ε * (2 * π * I / 3)) with hω
  set C : ℂ := 2 * exp (-ε * (π * I / 6)) with hC
  have hωn : ‖ω‖ = 1 := by
    rw [hωc, norm_neg, norm_exp_ofReal_mul_I]
  have hω0 : ω ≠ 0 := by rw [hω]; exact exp_ne_zero _
  -- Hi part
  have T1' : Tendsto (fun z : ℂ => z * ω) F
      (comap (fun z : ℂ => -z) (DLMF.Core.sector (2 * π / 3 - δ))) :=
    tendsto_comap_iff.mpr (T1.congr fun z => by simp only [Function.comp_apply, hωc]; ring)
  have h1 := (ScorerExpansions.scorerHi_isBigO (α := 2 * π / 3 - δ) (by linarith) (by linarith)
    N).comp_tendsto T1'
  have h2 := (airyAi_poincare hδ (by linarith) M).comp_tendsto T2
  have hev := ScorerTwoScale.eventually (α := π - δ) (ε := ε)
  have hg1 : (fun z : ℂ => ((z * ω) ^ (3 * N + 0 + 1))⁻¹) =O[F]
      (fun z => ‖z‖ ^ (-(3 * N + 1 : ℤ)) + ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    rw [one_mul, norm_inv, norm_pow, norm_mul, hωn, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [zpow_neg, show ((3 * N + 1 : ℤ)) = ((3 * N + 0 + 1 : ℕ) : ℤ) by push_cast;
                                                                        ring, zpow_natCast]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hpref : ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → 0 ≤ ε * arg z →
      C * airyPrefactor .ai (z * exp (d * I)) = airyPrefactor .bi z ∧
      airyZetaComplex (z * exp (d * I)) = -airyZetaComplex z := fun z hz0 hz hS =>
    ScorerTwoScale.prefactor hε hδ hz0 hz hS
  have hg2 : (fun z : ℂ => airyPrefactor .ai (z * exp (d * I)) /
      airyZetaComplex (z * exp (d * I)) ^ M) =O[F]
      (fun z => ‖z‖ ^ (-(3 * N + 1 : ℤ)) + ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev] with z ⟨hz0, hz, hS⟩
    obtain ⟨p1, p2⟩ := hpref z hz0 hz hS
    have hCn : ‖C‖ = 2 := by
      rw [hC, norm_mul, show (-ε * (π * I / 6) : ℂ) = ((-ε * π / 6 : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]; norm_num
    have : airyPrefactor .ai (z * exp (d * I)) = airyPrefactor .bi z / C := by
      rw [← p1]; field_simp [show C ≠ 0 by rw [← norm_ne_zero_iff, hCn]; norm_num]
    have e : ‖airyPrefactor .bi z / C / (-airyZetaComplex z) ^ M‖ =
        ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖ / 2 := by
      rw [neg_pow, norm_div, norm_div, hCn, norm_mul, norm_pow, norm_pow, norm_neg,
          norm_one, one_pow,
        one_mul, norm_div, norm_pow]; ring
    rw [one_mul, Real.norm_of_nonneg (by positivity), this, p2, e]
    have h0 : 0 ≤ ‖z‖ ^ (-(3 * N + 1 : ℤ)) := by positivity
    have h3 : 0 ≤ ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖ := norm_nonneg _
    linarith
  refine (((h1.trans hg1).const_mul_left ω).add ((h2.trans hg2).const_mul_left C)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hev] with z ⟨hz0, hz, hS⟩
  obtain ⟨p1, p2⟩ := hpref z hz0 hz hS
  have hconn := scorerHi_connection z hε
  rw [hdω] at hconn
  simp only [Function.comp_apply, airyFunction]
  rw [hconn]
  have hsum : airyExponentialSum .ai M (z * exp (d * I)) = airyExponentialSum .bi M z := by
    simp only [airyExponentialSum, airyExpansionCoeff, p2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow (airyZetaComplex z),
        mul_div_mul_left _ _ (pow_ne_zero k (neg_ne_zero.2 one_ne_zero))]
  have hz3 : (z * ω) ^ 3 = z ^ 3 := by rw [mul_pow, hω3, mul_one]
  rw [mul_sub, mul_sub, ← mul_assoc C, p1, hsum, hz3]
  have hzπ : (π : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hπ.ne') hz0
  have : ω * (-1 / (π * (z * ω) ^ 1)) = -(1 / (π * z)) := by
    rw [pow_one]; field_simp
  rw [← mul_assoc ω (-1 / _), this]
  simp only [add_zero, div_div]
  ring

/-- The sector filter is monotone in the half-angle. -/
theorem ScorerTwoScale.sector_mono {α β : ℝ} (h : α ≤ β) :
    DLMF.Core.sector α ≤ DLMF.Core.sector β :=
  inf_le_inf_left _ (principal_mono.mpr fun _ hz => ⟨hz.1, hz.2.trans h⟩)

/-- In `|arg z| ≤ π - δ`, `Hi(z)` is `-(πz)⁻¹ ∑_{k<N} (3k)!/(k!(3z³)^k)` plus the `Bi`
exponential expansion `airyPrefactor .bi z · airyExponentialSum .bi M z`, up to
`O(|z|^{-3N-1} + |airyPrefactor .bi z / ζ^M|)` (DLMF 9.12.29). -/
@[dlmf 9.12.E29]
theorem scorerHi_two_scale_expansion {δ : ℝ} (hδ : 0 < δ) (N M : ℕ) :
    IsBigO (DLMF.Core.sector (π - δ))
      (fun z => scorerHi z + (1 / (π * z) *
        ∑ k ∈ Finset.range N, ((3 * k).factorial : ℂ) / (k.factorial * (3 * z ^ 3) ^ k)) -
          airyPrefactor .bi z * airyExponentialSum .bi M z)
      (fun z => ‖z‖ ^ (-(3 * N + 1 : ℤ)) + ‖airyPrefactor .bi z / airyZetaComplex z ^ M‖) := by
  have hπ := Real.pi_pos
  set δ' := min δ (π / 3)
  have h0 : 0 < δ' := lt_min hδ (by positivity)
  have h3 : δ' ≤ π / 3 := min_le_right _ _
  refine IsBigO.mono ?_ (ScorerTwoScale.sector_mono (by linarith [min_le_left δ (π / 3)] :
    π - δ ≤ π - δ'))
  have hsplit : DLMF.Core.sector (π - δ') ≤
      (DLMF.Core.sector (π - δ') ⊓ 𝓟 {z : ℂ | 0 ≤ (1 : ℝ) * arg z}) ⊔
      (DLMF.Core.sector (π - δ') ⊓ 𝓟 {z : ℂ | 0 ≤ (-1 : ℝ) * arg z}) := by
    rw [← inf_sup_left, sup_principal]
    refine le_inf le_rfl (le_principal_iff.mpr (univ_mem' fun z => ?_))
    rcases le_total 0 (arg z) with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  exact ((ScorerTwoScale.half (Or.inl rfl) h0 h3 N M).sup
    (ScorerTwoScale.half (Or.inr rfl) h0 h3 N M)).mono hsplit

end DLMF.Airy

end
