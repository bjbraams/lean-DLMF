/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.SecondSolutions.PeriodicParts
import DLMF.Mathieu.SecondSolutions.Ince
import DLMF.Mathieu.SecondSolutionContinuity
import DLMF.Mathieu.SpectralContinuity
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.Spectra
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.Floquet
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Normalization, uniqueness and limits of second Mathieu solutions

For real nonzero `q`, the normalization factors of `fe` and `ge` do not vanish.
The normalized periodic corrections satisfy DLMF §28.5, including the stated
exception at index zero when `q` tends to zero.

## Main results

* `mathieuFeC_ne_zero`.
* `mathieuGeS_ne_zero`.
* `mathieuFeF_unique`.
* `mathieuGeG_unique`.
* `mathieuCe_mathieuFe_wronskian`.
-/

public noncomputable section

open Complex Set Filter ComplexConjugate
open scoped Topology Real

namespace DLMF.Mathieu

/-- `∫₀^{2π} ‖f‖² > 0` for an entire function `f ≢ 0`. -/
private lemma integral_norm_sq_pos_of_differentiable_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) : 0 < ∫ x in (0 : ℝ)..2 * π, ‖f x‖ ^ 2 := by
  rcases (hf.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso; apply hne
    funext z
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => hf.analyticAt z) isPreconnected_univ (mem_univ 0) h (mem_univ z)
  · apply integral_norm_sq_pos_of_eventually_ne_zero hf.continuous
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    exact ht.eventually h

/-- If `w_II(z) = μ z w_I(z)` for all `z`, then `q = 0`. -/
private lemma q_eq_zero_of_mathieuWII_eq_mul_mathieuWI {a q μ : ℂ}
    (h : ∀ z, mathieuWII a q z = μ * z * mathieuWI a q z) : q = 0 := by
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec a q
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec a q
  have hd : ∀ z, HasDerivAt (mathieuWII a q)
      (μ * mathieuWI a q z + μ * z * deriv (mathieuWI a q) z) z := by
    intro z
    rw [show mathieuWII a q = fun z => μ * z * mathieuWI a q z from funext h]
    have := ((hasDerivAt_id' z).const_mul μ).mul (h1.differentiable z).hasDerivAt
    simp only [mul_one] at this
    exact this
  have hμ : μ = 1 := by
    have := (hd 0).deriv; rw [h21, h10, h11] at this; simpa using this.symm
  subst hμ
  have hdd : ∀ z, deriv (mathieuWI a q) z = 0 := by
    intro z
    have e1 : deriv (mathieuWII a q) = fun z =>
        mathieuWI a q z + z * deriv (mathieuWI a q) z := by
      funext z; rw [(hd z).deriv]; ring
    have e2 := h2.hasDerivAt_deriv z
    rw [e1] at e2
    have e3 := ((h1.differentiable z).hasDerivAt.add
      ((hasDerivAt_id z).mul (h1.hasDerivAt_deriv z)))
    have := e2.unique e3
    rw [h z] at this
    simp only [id] at this
    linear_combination -this / 2
  have hc : ∀ z, mathieuWI a q z = 1 := by
    intro z
    rw [← h10]
    exact is_const_of_deriv_eq_zero h1.differentiable hdd z 0
  have hz : ∀ z, (2 * q * Complex.cos (2 * z) - a) = 0 := by
    intro z
    have := h1.deriv_deriv z
    rw [show deriv (mathieuWI a q) = fun _ => 0 from funext hdd, deriv_const, hc] at this
    linear_combination -this
  have e0 := hz 0
  have e1 := hz (π / 2)
  rw [show 2 * ((π : ℂ) / 2) = π by ring, Complex.cos_pi] at e1
  simp at e0
  linear_combination (e0 - e1) / 4

/-- `C_n(q) ≠ 0` for real `q ≠ 0` (a consequence of Ince's theorem, DLMF §28.5(i)). -/
@[dlmf 28.5.i]
theorem mathieuFeC_ne_zero (n : ℕ) {q : ℝ} (hq : q ≠ 0) : mathieuFeC n q ≠ 0 := by
  have hince := @mathieu_ince
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hnq : ¬ (n = 0 ∧ q = 0) := fun h => hq h.2
  set a : ℂ := (mathieuA n q : ℂ)
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec a q
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec a q
  have hW := mathieuWI_wronskian a q (π / 2)
  -- the coexistence of two periodic solutions is impossible
  have hco : ¬ ∀ z, mathieuWII a q (z + 2 * π) = mathieuWII a q z := by
    intro hp
    have hp1 : ∀ z, mathieuWI a q (z + 2 * π) = mathieuWI a q z := by
      intro z
      rw [show z + 2 * π = z + π + π by ring, mathieuWI_mathieuA_add_pi,
        mathieuWI_mathieuA_add_pi, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
      rfl
    obtain ⟨c, hc⟩ := hince hq' h1 (fun h => by simpa [h10] using congrFun h 0) hp1 h2 hp
    have := congrFun hc 0
    rw [h20, h10, mul_one] at this
    rw [← this] at hc
    have := congrArg (fun f => deriv f 0) hc
    simp [h21] at this
  intro hC
  simp only [mathieuFeC, hnq, ↓reduceIte] at hC
  have hc0 : (mathieuCeZero n q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos n q).ne'
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hC).resolve_right hc0) with hd | hμ
  · have hpos := integral_norm_sq_pos_of_differentiable_ne_zero (f := fun z => mathieuFeU n z q)
      (by
        unfold mathieuFeU
        have := h1.differentiable; have := h2.differentiable
        fun_prop)
      (by
        intro h0
        apply hq'
        refine q_eq_zero_of_mathieuWII_eq_mul_mathieuWI (a := a)
            (μ := mathieuFeMu n q) (fun z => ?_)
        have := congrFun h0 z
        simp only [mathieuFeU, Pi.zero_apply] at this
        linear_combination this)
    have hd' : mathieuFeDerivZero n q = 0 := by exact_mod_cast hd
    rw [mathieuFeDerivZero, Real.sqrt_eq_zero'] at hd'
    have := div_pos Real.pi_pos hpos
    linarith
  · have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mathieuFeMu, div_eq_zero_iff, or_iff_left hπ0] at hμ
    have hI : mathieuWI a q π = (-1) ^ n := by
      have := mathieuWI_mathieuA_add_pi n q 0; rwa [zero_add, h10, mul_one] at this
    rw [hI] at hμ
    have hB : mathieuWII a q π = 0 := (mul_eq_zero.mp hμ).resolve_left (pow_ne_zero _ (by norm_num))
    rw [mathieuWII_pi] at hB
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · have hA' : deriv (mathieuWI a q) (π / 2) = 0 := by
        have := deriv_mathieuWI_half_pi_mathieuA_even k q; rw [← hk] at this; exact this
      rcases mul_eq_zero.mp hB with hB | hB
      · rcases mul_eq_zero.mp hB with hB | hB
        · norm_num at hB
        · apply hco; intro z
          rw [show z + 2 * π = z + π + π by ring, mathieuWII_add_pi_of_half_pi_eq_zero hB,
            mathieuWII_add_pi_of_half_pi_eq_zero hB]
      · rw [hA', hB] at hW; simp at hW
    · have hA : mathieuWI a q (π / 2) = 0 := by
        have := mathieuWI_half_pi_mathieuA_odd k q; rw [← hk] at this; exact this
      rcases mul_eq_zero.mp hB with hB | hB
      · rcases mul_eq_zero.mp hB with hB | hB
        · norm_num at hB
        · rw [hA, hB] at hW; simp at hW
      · apply hco; intro z
        rw [show z + 2 * π = z + π + π by ring, mathieuWII_add_pi_of_deriv_half_pi_eq_zero hB,
          mathieuWII_add_pi_of_deriv_half_pi_eq_zero hB, neg_neg]

/-- `S_n(q) ≠ 0` for real `q ≠ 0` and `n ≥ 1` (Ince's theorem, DLMF §28.5(i)). -/
@[dlmf 28.5.i]
theorem mathieuGeS_ne_zero {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : q ≠ 0) : mathieuGeS n q ≠ 0 := by
  have hince := @mathieu_ince
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  set b : ℂ := (mathieuB n q : ℂ)
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec b q
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec b q
  have hW := mathieuWI_wronskian b q (π / 2)
  have hco : ¬ ∀ z, mathieuWI b q (z + 2 * π) = mathieuWI b q z := by
    intro hp
    have hp2 : ∀ z, mathieuWII b q (z + 2 * π) = mathieuWII b q z := by
      intro z
      rw [show z + 2 * π = z + π + π by ring, mathieuWII_mathieuB_add_pi hn,
        mathieuWII_mathieuB_add_pi hn, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
      rfl
    obtain ⟨c, hc⟩ := hince hq' h2 (fun h => by
      have := congrArg (fun f => deriv f 0) h; simp [h21] at this) hp2 h1 hp
    have := congrFun hc 0
    rw [h20, h10, mul_zero] at this
    exact one_ne_zero this
  intro hS
  simp only [mathieuGeS] at hS
  have hs0 : (mathieuSeDerivZero n q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos n q).ne'
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hS).resolve_right hs0) with hd | hμ
  · have hpos := integral_norm_sq_pos_of_differentiable_ne_zero (f := fun z => mathieuGeU n z q)
      (by
        unfold mathieuGeU
        have := h1.differentiable; have := h2.differentiable
        fun_prop)
      (by
        intro h0
        have := congrFun h0 0
        simp only [mathieuGeU, Pi.zero_apply, mul_zero, zero_mul, sub_zero] at this
        exact one_ne_zero ((mathieuWI_spec _ _).2.1.symm.trans this))
    have hd' : mathieuGeZero n q = 0 := by exact_mod_cast hd
    rw [mathieuGeZero, Real.sqrt_eq_zero'] at hd'
    have := div_pos Real.pi_pos hpos
    linarith
  · have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [mathieuGeMu, div_eq_zero_iff, or_iff_left hπ0] at hμ
    have hBπ : mathieuWII b q π = 0 := by
      have := mathieuWII_mathieuB_add_pi hn q 0; rwa [zero_add, h20, mul_zero] at this
    have hWπ := mathieuWI_wronskian b q π
    rw [hBπ, mul_zero, sub_zero, mathieuWI_pi_eq_deriv_mathieuWII_pi] at hWπ
    have hB'π : deriv (mathieuWII b q) π ≠ 0 := fun h => by rw [h] at hWπ; simp at hWπ
    have hA'π := (mul_eq_zero.mp hμ).resolve_right hB'π
    rw [deriv_mathieuWI_pi] at hA'π
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hB : mathieuWII b q (π / 2) = 0 := by
        have := mathieuWII_half_pi_mathieuB_even j q
        rw [show 2 * j + 2 = 2 * (j + 1) by ring, ← hk] at this; exact this
      rcases mul_eq_zero.mp hA'π with hA | hA
      · rcases mul_eq_zero.mp hA with hA | hA
        · norm_num at hA
        · rw [hA, hB] at hW; simp at hW
      · apply hco; intro z
        rw [show z + 2 * π = z + π + π by ring, mathieuWI_add_pi_of_deriv_half_pi_eq_zero hA,
          mathieuWI_add_pi_of_deriv_half_pi_eq_zero hA]
    · have hB' : deriv (mathieuWII b q) (π / 2) = 0 := by
        have := deriv_mathieuWII_half_pi_mathieuB_odd k q; rw [← hk] at this; exact this
      rcases mul_eq_zero.mp hA'π with hA | hA
      · rcases mul_eq_zero.mp hA with hA | hA
        · norm_num at hA
        · apply hco; intro z
          rw [show z + 2 * π = z + π + π by ring, mathieuWI_add_pi_of_half_pi_eq_zero hA,
            mathieuWI_add_pi_of_half_pi_eq_zero hA, neg_neg]
      · rw [hA, hB'] at hW; simp at hW

/-- **DLMF 28.5.3**: `f_{2m}(z, q)` is `π`-periodic and odd, `f_{2m+1}(z, q)` is
`π`-antiperiodic and odd (real `q ≠ 0`). -/
@[dlmf 28.5.E3]
theorem mathieuFeF_periodicity (m : ℕ) {q : ℝ} (hq : q ≠ 0) (z : ℂ) :
    mathieuFeF (2 * m) (z + π) q = mathieuFeF (2 * m) z q ∧
      mathieuFeF (2 * m) (-z) q = -mathieuFeF (2 * m) z q ∧
      mathieuFeF (2 * m + 1) (z + π) q = -mathieuFeF (2 * m + 1) z q ∧
      mathieuFeF (2 * m + 1) (-z) q = -mathieuFeF (2 * m + 1) z q := by
  have h0 := mathieuFeC_ne_zero (2 * m) hq
  have h1 := mathieuFeC_ne_zero (2 * m + 1) hq
  refine ⟨?_, mathieuFeF_neg hq h0 z, ?_, mathieuFeF_neg hq h1 z⟩
  · rw [mathieuFeF_add_pi hq h0, pow_mul]; simp
  · rw [mathieuFeF_add_pi hq h1, pow_succ, pow_mul]; simp

/-- **DLMF 28.5.4**: `g_{2m+1}(z, q)` is `π`-antiperiodic and even, `g_{2m+2}(z, q)` is
`π`-periodic and even (real `q ≠ 0`). -/
@[dlmf 28.5.E4]
theorem mathieuGeG_periodicity (m : ℕ) {q : ℝ} (hq : q ≠ 0) (z : ℂ) :
    mathieuGeG (2 * m + 1) (z + π) q = -mathieuGeG (2 * m + 1) z q ∧
      mathieuGeG (2 * m + 1) (-z) q = mathieuGeG (2 * m + 1) z q ∧
      mathieuGeG (2 * m + 2) (z + π) q = mathieuGeG (2 * m + 2) z q ∧
      mathieuGeG (2 * m + 2) (-z) q = mathieuGeG (2 * m + 2) z q := by
  have h1 := mathieuGeS_ne_zero (n := 2 * m + 1) (by omega) hq
  have h2 := mathieuGeS_ne_zero (n := 2 * m + 2) (by omega) hq
  refine ⟨?_, SecondSolutionNormalization.mathieuGeG_neg h1 z, ?_,
    SecondSolutionNormalization.mathieuGeG_neg h2 z⟩
  · rw [mathieuGeG_add_pi (by omega) h1, pow_succ, pow_mul]; simp
  · rw [mathieuGeG_add_pi (by omega) h2, pow_succ, pow_succ, pow_mul]; simp

/-- **Uniqueness of `f_n`** (DLMF §28.5(i)): for real `q ≠ 0`, if
`fe_n = c (z ce_n + h)` with `h` odd and `π`-periodic (`n` even) or `π`-antiperiodic (`n` odd),
then `c = C_n(q)` and `h = f_n(·, q)`. -/
@[dlmf 28.5.i]
theorem mathieuFeF_unique {n : ℕ} {q : ℝ} (hq : q ≠ 0) {c : ℂ} {h : ℂ → ℂ}
    (hh : ∀ z, h (z + π) = (-1) ^ n * h z) (hodd : ∀ z, h (-z) = -h z)
    (he : ∀ z, mathieuFe n z q = c * (z * mathieuCe n z q + h z)) :
    c = mathieuFeC n q ∧ h = fun z => mathieuFeF n z q := by
  have hC := mathieuFeC_ne_zero n hq
  have hfe := mathieuFe_eq hC
  have hσ : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h0 : h 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linear_combination this / 2
  have f0 : mathieuFeF n 0 q = 0 := by
    have := mathieuFeF_neg hq hC 0; rw [neg_zero] at this; linear_combination this / 2
  have hπ' : h π = 0 := by rw [show (π : ℂ) = 0 + π by ring, hh, h0, mul_zero]
  have fπ : mathieuFeF n π q = 0 := by
    rw [show (π : ℂ) = 0 + π by ring, mathieuFeF_add_pi hq hC, f0, mul_zero]
  have ceπ : mathieuCe n π q ≠ 0 := by
    rw [mathieuCe, show (π : ℂ) = 0 + π by ring, mathieuWI_mathieuA_add_pi,
      (mathieuWI_spec _ _).2.1, mul_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos n q).ne') hσ
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have e := (he π).symm.trans (hfe π)
  rw [hπ', fπ] at e
  simp only [add_zero] at e
  have hc : c = mathieuFeC n q := mul_right_cancel₀ (mul_ne_zero hπ0 ceπ) e
  refine ⟨hc, funext fun z => ?_⟩
  have e2 := (he z).symm.trans (hfe z)
  rw [hc] at e2
  have := mul_left_cancel₀ hC e2
  linear_combination this

/-- **Uniqueness of `g_n`** (DLMF §28.5(i)): for real `q ≠ 0`, `n ≥ 1`, if
`ge_n = c (z se_n + h)` with `h` even and `π`-(anti)periodic like `se_n`, then `c = S_n(q)` and
`h = g_n(·, q)`. -/
@[dlmf 28.5.i]
theorem mathieuGeG_unique {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : q ≠ 0) {c : ℂ} {h : ℂ → ℂ}
    (hh : ∀ z, h (z + π) = (-1) ^ n * h z)
    (he : ∀ z, mathieuGe n z q = c * (z * mathieuSe n z q + h z)) :
    c = mathieuGeS n q ∧ h = fun z => mathieuGeG n z q := by
  have hS := mathieuGeS_ne_zero hn hq
  have hge := mathieuGe_eq hS
  set σ : ℂ := (-1) ^ n
  have hσ2 : σ * σ = 1 := by rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; simp
  have hse : ∀ z, mathieuSe n (z + π) q = σ * mathieuSe n z q := by
    intro z; simp only [mathieuSe]; rw [mathieuWII_mathieuB_add_pi hn]; ring
  have key : ∀ z, (c - mathieuGeS n q) * π * mathieuSe n z q = 0 := by
    intro z
    have E1 := (he z).symm.trans (hge z)
    have E2 := (he (z + π)).symm.trans (hge (z + π))
    rw [hse, hh, mathieuGeG_add_pi hn hS] at E2
    linear_combination σ * E2 - E1 - (c * ((z + π) * mathieuSe n z q + h z) -
      mathieuGeS n q * ((z + π) * mathieuSe n z q + mathieuGeG n z q)) * hσ2
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : c = mathieuGeS n q := by
    by_contra hne
    have h0 : (fun z => mathieuSe n z q) = fun _ => 0 := by
      funext z
      have := key z
      rcases mul_eq_zero.mp this with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd (sub_eq_zero.mp h2) hne
        · exact absurd h2 hπ
      · exact h1
    have := deriv_mathieuSe_zero n q
    rw [h0, deriv_const] at this
    exact (mathieuSeDerivZero_pos n q).ne' (by exact_mod_cast this.symm)
  refine ⟨hc, funext fun z => ?_⟩
  have E1 := (he z).symm.trans (hge z)
  rw [hc] at E1
  have := mul_left_cancel₀ hS E1
  linear_combination this

/-- **DLMF 28.5.5**: `C_n(q)² ∫₀^{2π} f_n(x, q)² dx = S_n(q)² ∫₀^{2π} g_n(x, q)² dx = π`
(real `q ≠ 0`, `n ≥ 1` for the second). -/
@[dlmf 28.5.E5]
theorem mathieuFe_mathieuGe_normalization {n : ℕ} {q : ℝ} (hq : q ≠ 0) :
    mathieuFeC n q ^ 2 * ∫ x in (0 : ℝ)..2 * π, mathieuFeF n x q ^ 2 = π ∧
      (n ≠ 0 → mathieuGeS n q ^ 2 * ∫ x in (0 : ℝ)..2 * π, mathieuGeG n x q ^ 2 = π) :=
  ⟨SecondSolutionNormalization.mathieuFeC_sq_mul_integral_mathieuFeF_sq hq (mathieuFeC_ne_zero n
    hq),
    fun hn => SecondSolutionNormalization.mathieuGeS_sq_mul_integral_mathieuGeG_sq
      (mathieuGeS_ne_zero hn hq)⟩

/-- **DLMF 28.5.6** (first relation): `C_{2m}(-q) = C_{2m}(q)`. -/
@[dlmf 28.5.E6]
theorem mathieuFeC_even_neg (m : ℕ) (q : ℝ) : mathieuFeC (2 * m) (-q) = mathieuFeC (2 * m) q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hnq : ¬ (2 * m = 0 ∧ q = 0) := fun h => hq h.2
  have hnq' : ¬ (2 * m = 0 ∧ -q = 0) := fun h => hq (neg_eq_zero.mp h.2)
  simp only [mathieuFeC, hnq, hnq', ↓reduceIte]
  rw [SecondSolutionNormalization.mathieuCeZero_even_neg_q,
    SecondSolutionNormalization.mathieuFeDerivZero_even_neg_q]
  set a : ℂ := (mathieuA (2 * m) q : ℂ)
  have hA' := deriv_mathieuWI_half_pi_mathieuA_even m q
  have hW := mathieuWI_wronskian a q (π / 2)
  rw [hA', zero_mul, sub_zero] at hW
  have hμ1 : mathieuFeMu (2 * m) (-q) =
      mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) *
        (2 * mathieuWII a q (π / 2) * mathieuWI a q (π / 2)) / π := by
    rw [mathieuFeMu, mathieuA_even_neg, Complex.ofReal_neg, ← mathieuWI_pi_neg_q,
      mathieuWII_pi _ (-(q : ℂ)), mathieuWII_half_pi_neg_q,
      deriv_mathieuWII_half_pi_neg_q, mathieuWI_pi, hA']
    ring
  have hμ2 : mathieuFeMu (2 * m) q =
      mathieuWI a q (π / 2) * deriv (mathieuWII a q) (π / 2) *
        (2 * mathieuWII a q (π / 2) * deriv (mathieuWII a q) (π / 2)) / π := by
    rw [mathieuFeMu, mathieuWI_pi, mathieuWII_pi, hA']
    ring
  rw [hμ1, hμ2]
  have hAr : conj (mathieuWI a q (π / 2)) = mathieuWI a q (π / 2) := by
    have := conj_mathieuWI_ofReal (mathieuA (2 * m) q) q (π / 2); push_cast at this; exact this
  have hBr : conj (deriv (mathieuWII a q) (π / 2)) = deriv (mathieuWII a q) (π / 2) := by
    have := conj_deriv_mathieuWII_ofReal (mathieuA (2 * m) q) q (π / 2)
    push_cast at this; exact this
  have hr := SecondSolutionNormalization.mul_norm_div_norm_eq_of_real hAr hBr hW
  have hA0 : (‖mathieuWI a q (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one hW))
  have hB0 : (‖deriv (mathieuWII a q) (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (right_ne_zero_of_mul_eq_one hW))
  have hc : (mathieuCeZero (2 * m) q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos _ q).ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr' : mathieuWI a q (π / 2) * (‖deriv (mathieuWII a q) (π / 2)‖ : ℂ) =
      deriv (mathieuWII a q) (π / 2) * ‖mathieuWI a q (π / 2)‖ := by
    rw [div_eq_iff hA0] at hr; exact hr
  push_cast
  generalize mathieuWI a q (π / 2) = A at *
  generalize deriv (mathieuWII a q) (π / 2) = Bp at *
  generalize mathieuWII a q (π / 2) = B at *
  field_simp
  linear_combination ((mathieuFeDerivZero (2 * m) q : ℂ) * A * Bp * B) * hr'

/-- **DLMF 28.5.6** (second relation, **corrected sign**): `C_{2m+1}(-q) = -S_{2m+1}(q)`
(DLMF prints `C_{2m+1}(-q) = S_{2m+1}(q)`, which contradicts its own sign rule; see the module
docstring). -/
@[dlmf 28.5.E6]
theorem mathieuFeC_odd_neg (m : ℕ) (q : ℝ) :
    mathieuFeC (2 * m + 1) (-q) = -mathieuGeS (2 * m + 1) q := by
  have hnq' : ¬ (2 * m + 1 = 0 ∧ -q = 0) := fun h => by omega
  simp only [mathieuFeC, hnq', ↓reduceIte, mathieuGeS]
  rw [SecondSolutionNormalization.mathieuCeZero_odd_neg_q,
    SecondSolutionNormalization.mathieuFeDerivZero_odd_neg_q]
  set b : ℂ := (mathieuB (2 * m + 1) q : ℂ)
  have hB' := deriv_mathieuWII_half_pi_mathieuB_odd m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB', mul_zero, zero_sub] at hW
  have hμ1 : mathieuFeMu (2 * m + 1) (-q) =
      deriv (mathieuWI b q) (π / 2) * mathieuWII b q (π / 2) *
        (2 * mathieuWII b q (π / 2) * mathieuWI b q (π / 2)) / π := by
    rw [mathieuFeMu, mathieuA_odd_neg, Complex.ofReal_neg, ← mathieuWI_pi_neg_q,
      mathieuWII_pi _ (-(q : ℂ)), mathieuWII_half_pi_neg_q,
      deriv_mathieuWII_half_pi_neg_q, mathieuWI_pi, hB']
    ring
  have hμ2 : mathieuGeMu (2 * m + 1) q =
      2 * mathieuWI b q (π / 2) * deriv (mathieuWI b q) (π / 2) *
        (deriv (mathieuWI b q) (π / 2) * mathieuWII b q (π / 2)) / π := by
    rw [mathieuGeMu, deriv_mathieuWI_pi, deriv_mathieuWII_pi, hB']
    ring
  rw [hμ1, hμ2]
  have hAr : conj (-deriv (mathieuWI b q) (π / 2)) = -deriv (mathieuWI b q) (π / 2) := by
    have := conj_deriv_mathieuWI_ofReal (mathieuB (2 * m + 1) q) q (π / 2)
    push_cast at this; rw [map_neg, this]
  have hBr : conj (mathieuWII b q (π / 2)) = mathieuWII b q (π / 2) := by
    have := conj_mathieuWII_ofReal (mathieuB (2 * m + 1) q) q (π / 2)
    push_cast at this; exact this
  have hW' : -deriv (mathieuWI b q) (π / 2) * mathieuWII b q (π / 2) = 1 := by
    rw [neg_mul]; exact hW
  have hA0 : (‖deriv (mathieuWI b q) (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (fun h => by rw [h] at hW; simp at hW))
  have hB0 : (‖mathieuWII b q (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (fun h => by rw [h] at hW; simp at hW))
  have hr := SecondSolutionNormalization.mul_norm_div_norm_eq_of_real hAr hBr hW'
  rw [norm_neg, div_eq_iff hA0] at hr
  have hs : (mathieuSeDerivZero (2 * m + 1) q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos _ q).ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  generalize mathieuWI b q (π / 2) = A at *
  generalize deriv (mathieuWI b q) (π / 2) = Ap at *
  generalize mathieuWII b q (π / 2) = B at *
  field_simp
  linear_combination (-((mathieuGeZero (2 * m + 1) q : ℂ) * Ap * B * A)) * hr

/-- **DLMF 28.5.6** (third relation): `S_{2m+2}(-q) = S_{2m+2}(q)`. -/
@[dlmf 28.5.E6]
theorem mathieuGeS_even_neg (m : ℕ) (q : ℝ) :
    mathieuGeS (2 * m + 2) (-q) = mathieuGeS (2 * m + 2) q := by
  rw [mathieuGeS, mathieuGeS, SecondSolutionNormalization.mathieuGeZero_even_neg_q,
    SecondSolutionNormalization.mathieuSeDerivZero_even_neg_q]
  set b : ℂ := (mathieuB (2 * m + 2) q : ℂ)
  have hB := mathieuWII_half_pi_mathieuB_even m q
  have hW := mathieuWI_wronskian b q (π / 2)
  rw [hB, mul_zero, sub_zero] at hW
  have hμ1 : mathieuGeMu (2 * m + 2) (-q) =
      2 * deriv (mathieuWII b q) (π / 2) * deriv (mathieuWI b q) (π / 2) *
        (mathieuWI b q (π / 2) * deriv (mathieuWII b q) (π / 2)) / π := by
    rw [mathieuGeMu, mathieuB_even_neg, Complex.ofReal_neg,
      ← mathieuWI_pi_eq_deriv_mathieuWII_pi _ (-(q : ℂ)), ← mathieuWI_pi_neg_q,
      deriv_mathieuWI_pi _ (-(q : ℂ)), mathieuWI_half_pi_neg_q,
      deriv_mathieuWI_half_pi_neg_q, mathieuWI_pi, hB]
    ring
  have hμ2 : mathieuGeMu (2 * m + 2) q =
      2 * mathieuWI b q (π / 2) * deriv (mathieuWI b q) (π / 2) *
        (mathieuWI b q (π / 2) * deriv (mathieuWII b q) (π / 2)) / π := by
    rw [mathieuGeMu, deriv_mathieuWI_pi, deriv_mathieuWII_pi, hB]
    ring
  rw [hμ1, hμ2]
  have hAr : conj (mathieuWI b q (π / 2)) = mathieuWI b q (π / 2) := by
    have := conj_mathieuWI_ofReal (mathieuB (2 * m + 2) q) q (π / 2); push_cast at this; exact this
  have hBr : conj (deriv (mathieuWII b q) (π / 2)) = deriv (mathieuWII b q) (π / 2) := by
    have := conj_deriv_mathieuWII_ofReal (mathieuB (2 * m + 2) q) q (π / 2)
    push_cast at this; exact this
  have hW' : deriv (mathieuWII b q) (π / 2) * mathieuWI b q (π / 2) = 1 := by
    rw [mul_comm]; exact hW
  have hA0 : (‖mathieuWI b q (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (left_ne_zero_of_mul_eq_one hW))
  have hB0 : (‖deriv (mathieuWII b q) (π / 2)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (right_ne_zero_of_mul_eq_one hW))
  have hr := SecondSolutionNormalization.mul_norm_div_norm_eq_of_real hBr hAr hW'
  rw [div_eq_iff hB0] at hr
  have hs : (mathieuSeDerivZero (2 * m + 2) q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos _ q).ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  generalize mathieuWI b q (π / 2) = A at *
  generalize deriv (mathieuWI b q) (π / 2) = Ap at *
  generalize deriv (mathieuWII b q) (π / 2) = Bp at *
  field_simp
  linear_combination ((mathieuGeZero (2 * m + 2) q : ℂ) * Bp * Ap * A) * hr

/-- **DLMF 28.5.7**: `fe_0(z, 0) = z`. -/
@[dlmf 28.5.E7]
theorem mathieuFe_zero_zero (z : ℂ) : mathieuFe 0 z 0 = z := by
  simp [mathieuFe]

/-- **DLMF 28.5.7**: `fe_n(z, 0) = sin nz`, `n = 1, 2, 3, …`. -/
@[dlmf 28.5.E7]
theorem mathieuFe_q_zero {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    mathieuFe n z 0 = Complex.sin (n * z) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hμ : mathieuFeMu n 0 = 0 := by
    rw [mathieuFeMu, mathieuA_zero, mathieuWII_natCast_sq_q_zero hn]
    simp [Complex.sin_nat_mul_pi]
  have hU : ∀ x : ℂ, mathieuFeU n x 0 = Complex.sin (n * x) / n := by
    intro x; rw [mathieuFeU, hμ, mathieuA_zero, mathieuWII_natCast_sq_q_zero hn]; ring
  simp only [mathieuFe, hn, false_and, ↓reduceIte, mathieuFeDerivZero, hU,
    norm_sin_natCast_mul_ofReal_div_sq]
  rw [mathieuA_zero, mathieuWII_natCast_sq_q_zero hn, intervalIntegral.integral_div,
    integral_sin_natCast_mul_sq hn,
    show π / (π / (n : ℝ) ^ 2) = (n : ℝ) ^ 2 by field_simp, Real.sqrt_sq (Nat.cast_nonneg n)]
  push_cast; field_simp

/-- **DLMF 28.5.7**: `ge_n(z, 0) = cos nz`, `n = 1, 2, 3, …`. -/
@[dlmf 28.5.E7]
theorem mathieuGe_q_zero {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    mathieuGe n z 0 = Complex.cos (n * z) := by
  have hμ : mathieuGeMu n 0 = 0 := by
    rw [mathieuGeMu, mathieuB_zero hn, mathieuWI_natCast_sq_q_zero n]
    rw [(hasDerivAt_cos_const_mul (n : ℂ) π).deriv]
    simp [Complex.sin_nat_mul_pi]
  have hU : ∀ x : ℂ, mathieuGeU n x 0 = Complex.cos (n * x) := by
    intro x; rw [mathieuGeU, hμ, mathieuB_zero hn, mathieuWI_natCast_sq_q_zero n]; ring
  simp only [mathieuGe, mathieuGeZero, hU, norm_cos_natCast_mul_ofReal_sq]
  rw [mathieuB_zero hn, mathieuWI_natCast_sq_q_zero n, integral_cos_natCast_mul_sq hn,
    div_self Real.pi_ne_zero, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- **Unboundedness** (DLMF §28.5(i)): for real `q ≠ 0`, every real-axis solution of Mathieu's
equation with `a = a_n(q)` that is not a multiple of `ce_n` is unbounded as `z → +∞` and as
`z → -∞` on `ℝ`; likewise for `a = b_n(q)`, `n ≥ 1`, and `se_n`. -/
@[dlmf 28.5.i]
theorem mathieu_secular_unbounded {n : ℕ} {q : ℝ} (hq : q ≠ 0) {w : ℂ → ℂ}
    (hw : IsMathieuSolution (mathieuA n q) q w)
    (hind : ∀ c : ℂ, w ≠ fun z => c * mathieuCe n z q) :
    ¬ BddAbove (Set.range fun x : Ici (0 : ℝ) => ‖w (x : ℝ)‖) ∧
      ¬ BddAbove (Set.range fun x : Iic (0 : ℝ) => ‖w (x : ℝ)‖) := by
  have hC := mathieuFeC_ne_zero n hq
  set a : ℂ := (mathieuA n q : ℂ)
  have hnq : ¬ (n = 0 ∧ q = 0) := fun h => hq h.2
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec a q
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec a q
  set μ := mathieuFeMu n q
  have hμ : μ ≠ 0 := by
    intro h; apply hC; simp only [mathieuFeC, hnq, ↓reduceIte]
    rw [show mathieuFeMu n q = 0 from h]; simp
  have hw1 : deriv w 0 ≠ 0 := by
    intro h0
    apply hind (w 0 / mathieuCeZero n q)
    have hc : (mathieuCeZero n q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos n q).ne'
    funext z
    conv_lhs => rw [hw.eq_combination]
    simp only [h0, mathieuCe, zero_mul, add_zero]
    field_simp
    rfl
  set σ : ℂ := (-1) ^ n
  have hσ : ‖σ‖ = 1 := by simp [σ]
  have hI : ∀ k : ℕ, mathieuWI a q (k * π) = σ ^ k := by
    intro k; induction k with
    | zero => simp [h10]
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℂ) * π = k * π + π by push_cast; ring,
        mathieuWI_mathieuA_add_pi, ih, pow_succ, mul_comm]
  have hU : ∀ k : ℕ, mathieuFeU n (k * π) q = 0 := by
    intro k; induction k with
    | zero => simp [mathieuFeU]; exact h20
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℂ) * π = k * π + π by push_cast; ring,
        SecondSolutionNormalization.mathieuFeU_add_pi, ih, mul_zero]
  have hII : ∀ k : ℕ, mathieuWII a q (k * π) = μ * (k * π) * σ ^ k := by
    intro k
    have := hU k
    simp only [mathieuFeU] at this
    rw [← hI k]; linear_combination this
  have hval : ∀ k : ℕ, ‖w (k * π)‖ = ‖w 0 + deriv w 0 * μ * π * k‖ := by
    intro k
    conv_lhs => rw [hw.eq_combination]
    beta_reduce
    rw [hI, hII, show w 0 * σ ^ k + deriv w 0 * (μ * (k * π) * σ ^ k) =
      σ ^ k * (w 0 + deriv w 0 * μ * π * k) by ring, norm_mul, norm_pow, hσ, one_pow, one_mul]
  have hval' : ∀ k : ℕ, ‖w (-(k * π))‖ = ‖w 0 - deriv w 0 * μ * π * k‖ := by
    intro k
    conv_lhs => rw [hw.eq_combination]
    beta_reduce
    rw [mathieuWI_neg, mathieuWII_neg, hI, hII, show w 0 * σ ^ k + deriv w 0 * -(μ * (k * π) *
      σ ^ k) = σ ^ k * (w 0 - deriv w 0 * μ * π * k) by ring, norm_mul, norm_pow, hσ, one_pow,
      one_mul]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hK : 0 < ‖deriv w 0 * μ * π‖ := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hw1 hμ) hπ)
  have grow : ∀ M : ℝ, ∃ k : ℕ, M < ‖w 0 + deriv w 0 * μ * π * k‖ ∧
      M < ‖w 0 - deriv w 0 * μ * π * k‖ := by
    intro M
    obtain ⟨k, hk⟩ := exists_nat_gt ((M + ‖w 0‖) / ‖deriv w 0 * μ * π‖)
    refine ⟨k, ?_, ?_⟩
    · have h1 := norm_sub_norm_le (deriv w 0 * μ * π * k) (-w 0)
      rw [sub_neg_eq_add, norm_neg, add_comm] at h1
      have h2 : ‖deriv w 0 * μ * π * (k : ℂ)‖ = ‖deriv w 0 * μ * π‖ * k := by
        rw [norm_mul]; simp
      rw [div_lt_iff₀ hK] at hk
      nlinarith
    · have h1 := norm_sub_norm_le (deriv w 0 * μ * π * k) (w 0)
      rw [norm_sub_rev] at h1
      have h2 : ‖deriv w 0 * μ * π * (k : ℂ)‖ = ‖deriv w 0 * μ * π‖ * k := by
        rw [norm_mul]; simp
      rw [div_lt_iff₀ hK] at hk
      nlinarith
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨k, hk, -⟩ := grow M
    have := hM ⟨⟨k * π, Set.mem_Ici.mpr (by positivity)⟩, rfl⟩
    simp only at this
    rw [show ((k * π : ℝ) : ℂ) = k * π by push_cast; ring, hval] at this
    linarith
  · rintro ⟨M, hM⟩
    obtain ⟨k, -, hk⟩ := grow M
    have := hM ⟨⟨-(k * π), Set.mem_Iic.mpr (neg_nonpos.mpr (by positivity))⟩, rfl⟩
    simp only at this
    rw [show ((-(k * π) : ℝ) : ℂ) = -(k * π) by push_cast; ring, hval'] at this
    linarith

/-- **DLMF 28.5.8**: `𝒲{ce_n, fe_n} = ce_n(0, q) fe_n'(0, q)` (real `q`, `(n, q) ≠ (0, 0)`). -/
@[dlmf 28.5.E8]
theorem mathieuCe_mathieuFe_wronskian {n : ℕ} {q : ℝ} (h : ¬ (n = 0 ∧ q = 0)) (z : ℂ) :
    mathieuCe n z q * deriv (fun z => mathieuFe n z q) z -
        deriv (fun z => mathieuCe n z q) z * mathieuFe n z q =
      mathieuCe n 0 q * deriv (fun z => mathieuFe n z q) 0 := by
  rw [(isMathieuSolution_mathieuCe n q).wronskian_eq (isMathieuSolution_mathieuFe h) z 0]
  have h0 : deriv (fun z => mathieuCe n z q) 0 = 0 := by
    simp only [mathieuCe]
    rw [show deriv (fun z => (mathieuCeZero n q : ℂ) * mathieuWI (mathieuA n q) q z) 0 =
        (mathieuCeZero n q : ℂ) * deriv (mathieuWI (mathieuA n q) q) 0 from
      (((isMathieuSolution_mathieuWI _ _).differentiable 0).hasDerivAt.const_mul _).deriv,
      (mathieuWI_spec _ _).2.2, mul_zero]
  rw [h0, zero_mul, sub_zero]

/-- **DLMF 28.5.9**: `𝒲{se_n, ge_n} = -se_n'(0, q) ge_n(0, q)` (real `q`). -/
@[dlmf 28.5.E9]
theorem mathieuSe_mathieuGe_wronskian (n : ℕ) (q : ℝ) (z : ℂ) :
    mathieuSe n z q * deriv (fun z => mathieuGe n z q) z -
        deriv (fun z => mathieuSe n z q) z * mathieuGe n z q =
      -(deriv (fun z => mathieuSe n z q) 0 * mathieuGe n 0 q) := by
  rw [(isMathieuSolution_mathieuSe n q).wronskian_eq (isMathieuSolution_mathieuGe n q) z 0]
  have h0 : mathieuSe n 0 q = 0 := by simp [mathieuSe, (mathieuWII_spec _ _).2.1]
  rw [h0, zero_mul, zero_sub]

/-- **Limits as `q → 0`** (DLMF §28.5(i)): for `n ≠ 0`, `C_n(q) → 0`, `S_n(q) → 0`,
`C_n(q) f_n(z, q) → sin nz` and `S_n(q) g_n(z, q) → cos nz`. -/
@[dlmf 28.5.i]
theorem mathieuFeC_mathieuGeS_tendsto {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    Tendsto (fun q : ℝ => mathieuFeC n q) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun q : ℝ => mathieuGeS n q) (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun q : ℝ => mathieuFeC n q * mathieuFeF n z q) (𝓝[≠] 0)
        (𝓝 (Complex.sin (n * z))) ∧
      Tendsto (fun q : ℝ => mathieuGeS n q * mathieuGeG n z q) (𝓝[≠] 0)
        (𝓝 (Complex.cos (n * z))) := by
  have hC : Tendsto (fun q : ℝ => mathieuFeC n q) (𝓝 0) (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_mathieuFeDerivZero_zero hn)).mul
      (continuous_mathieuFeMu n).continuousAt).div
      (Complex.continuous_ofReal.continuousAt.comp (continuous_mathieuCeZero n).continuousAt)
      (Complex.ofReal_ne_zero.mpr (mathieuCeZero_pos n 0).ne')
    simpa [mathieuFeC, hn, mathieuFeMu_zero hn, Pi.mul_def, Pi.div_def,
      Function.comp_def] using h.tendsto
  have hS : Tendsto (fun q : ℝ => mathieuGeS n q) (𝓝 0) (𝓝 0) := by
    have h := ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_mathieuGeZero_zero hn)).mul
      (continuous_mathieuGeMu n).continuousAt).div
      (Complex.continuous_ofReal.continuousAt.comp (continuous_mathieuSeDerivZero n).continuousAt)
      (Complex.ofReal_ne_zero.mpr (mathieuSeDerivZero_pos n 0).ne')
    simpa [mathieuGeS, mathieuGeMu_zero hn, Pi.mul_def, Pi.div_def,
      Function.comp_def] using h.tendsto
  obtain ⟨hWI, hWII⟩ := continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuA n)
  have hFe : Tendsto (fun q : ℝ => mathieuFe n z q) (𝓝 0)
      (𝓝 (Complex.sin (n * z))) := by
    rw [← mathieuFe_q_zero hn z]
    simpa only [mathieuFe, hn, false_and, ↓reduceIte, Pi.mul_def,
      Function.comp_def, id_eq] using
      ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_mathieuFeDerivZero_zero hn)).mul
        ((hWII.comp (continuous_id.prodMk continuous_const)).continuousAt)).tendsto
  obtain ⟨hWI', hWII'⟩ := continuous_mathieuWI_mathieuWII_of_continuous (continuous_mathieuB n)
  have hGe : Tendsto (fun q : ℝ => mathieuGe n z q) (𝓝 0)
      (𝓝 (Complex.cos (n * z))) := by
    rw [← mathieuGe_q_zero hn z]
    simpa only [mathieuGe, Pi.mul_def, Function.comp_def, id_eq] using
      ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_mathieuGeZero_zero hn)).mul
        ((hWI'.comp (continuous_id.prodMk continuous_const)).continuousAt)).tendsto
  have hce : Continuous (fun q : ℝ => mathieuCe n z q) :=
    (Complex.continuous_ofReal.comp (continuous_mathieuCeZero n)).mul
      (hWI.comp (continuous_id.prodMk continuous_const))
  have hse : Continuous (fun q : ℝ => mathieuSe n z q) :=
    (Complex.continuous_ofReal.comp (continuous_mathieuSeDerivZero n)).mul
      (hWII'.comp (continuous_id.prodMk continuous_const))
  refine ⟨hC.mono_left nhdsWithin_le_nhds, hS.mono_left nhdsWithin_le_nhds, ?_, ?_⟩
  · have ht := (hFe.sub (hC.mul (hce.tendsto 0 |>.const_mul z))).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [mathieuFe_eq (mathieuFeC_ne_zero n hq) z]
    ring
  · have ht := (hGe.sub (hS.mul (hse.tendsto 0 |>.const_mul z))).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_mul, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [mathieuGe_eq (mathieuGeS_ne_zero hn hq) z]
    ring

end DLMF.Mathieu
