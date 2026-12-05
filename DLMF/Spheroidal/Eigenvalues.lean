/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.Ferrers
public import DLMF.Spheroidal.Spectrum.Perturbation
public import DLMF.Core.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.Spheroidal.Angular.FirstKind
import DLMF.Spheroidal.Existence
import DLMF.Spheroidal.Parity
import all DLMF.Spheroidal.Spectrum.LargeDegree
import DLMF.Legendre.FourierTools
import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria
import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
import DLMF.Spheroidal.FerrersSeries.Recurrences
import DLMF.Spheroidal.FerrersSeries.RatiosAndSecondKind
import Mathlib.Analysis.Complex.TaylorSeries
import DLMF.Spheroidal.ContinuedFractionRoots

/-!
# Eigenvalues of the spheroidal equation (DLMF §30.3, §30.9)

This file proves the properties of the spheroidal eigenvalues `λ^m_n(γ²)`: ordering,
analyticity, large-degree behavior and derivative bounds (§30.3(ii)), the continued-fraction
equation (§30.3(iii)), the power series in `γ²` (§30.3(iv)) and the asymptotic expansions for
`γ² → ±∞` (§30.9).

## Main results

* `spheroidalEigenvalue_lt_succ`, `spheroidalEigenvalue_lt`: the ordering DLMF 30.3.1.
* `analyticAt_spheroidalEigenvalue`: real-analyticity in `γ²` (§30.3(ii)).
* `spheroidalEigenvalue_isBigO_atTop`: the large-degree behavior DLMF 30.3.2.
* `spheroidalEigenvalue_zero`: `λ^m_n(0) = n(n+1)` (DLMF 30.3.3).
* `spheroidalEigenvalue_deriv_bounds`: the derivative bounds DLMF 30.3.4.
* `spheroidal_cf_of_eigenvalue`, `spheroidal_eigenvalue_of_cf`: the two directions of the
  continued-fraction characterization DLMF 30.3.5 with the coefficients 30.3.6 or 30.3.7.
* `hasSum_spheroidalEigenvalueCoeff`: the power series DLMF 30.3.8.
* `spheroidalEigenvalueCoeff_zero`, `spheroidalEigenvalueCoeff_one`,
  `spheroidalEigenvalueCoeff_two`, `spheroidalEigenvalueCoeff_three`,
  `spheroidalEigenvalueCoeff_four`: the coefficients DLMF 30.3.9–30.3.12.
* `spheroidalEigenvalue_prolate_asymptotic`, `spheroidalEigenvalue_oblate_asymptotic`: the
  asymptotic expansions DLMF 30.9.1–30.9.6.

## Implementation notes

The continued fraction 30.3.5 is written with the project's continuants
(`DLMF.Core.continuedFractionTail`, `DLMF.Core.HasContinuedFraction`, which assert convergence of
the finite truncations). The equivalence "`λ` solves 30.3.5 iff `λ` is an eigenvalue of the right
parity" is split into two directions with explicit nondegeneracy hypotheses (nonvanishing finite
continuant, nonvanishing expansion coefficient), which DLMF leaves implicit.

The printed formulas of §§30.3 and 30.9 agree numerically with the eigenvalues of the
recurrences 30.8.4 and 30.3.5 computed in high precision and with SciPy's `pro_cv`/`obl_cv`.
-/

public noncomputable section

open Complex Set Filter Asymptotics MeasureTheory
open scoped Topology Real

namespace DLMF.Spheroidal


/-- If two elements of a set have `a < b` smaller elements in the set, they are ordered. -/
private lemma lt_of_encard_inter_Iio_lt {S : Set ℝ} {x y : ℝ} {a b : ℕ∞}
    (hx : (S ∩ Iio x).encard = a) (hy : (S ∩ Iio y).encard = b) (hab : a < b) : x < y := by
  by_contra h
  have hsub : S ∩ Iio y ⊆ S ∩ Iio x :=
    inter_subset_inter_right _ (Iio_subset_Iio (not_lt.mp h))
  have := Set.encard_le_encard hsub
  rw [hx, hy] at this
  exact absurd hab (not_lt.mpr this)

/-! ### §30.3(ii) Properties -/

/-- **Ordering of the eigenvalues** (DLMF 30.3.1):
`λ^m_m(γ²) < λ^m_{m+1}(γ²) < λ^m_{m+2}(γ²) < ⋯`. Proved from `exists_spheroidalEigenvalue`. -/
@[dlmf 30.3.E1]
theorem spheroidalEigenvalue_lt_succ {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    spheroidalEigenvalue n m γ2 < spheroidalEigenvalue (n + 1) m γ2 := by
  have h1 := (spheroidalEigenvalue_spec hmn γ2).2
  have h2 := (spheroidalEigenvalue_spec (hmn.trans (Nat.le_succ n)) γ2).2
  refine lt_of_encard_inter_Iio_lt h1 h2 ?_
  have : n - m < n + 1 - m := by omega
  exact_mod_cast this

/-- **Ordering of the eigenvalues** (DLMF 30.3.1), strict monotonicity on `n ≥ m`. Proved from
`exists_spheroidalEigenvalue`. -/
@[dlmf 30.3.E1]
theorem spheroidalEigenvalue_lt {n n' m : ℕ} (hmn : m ≤ n) (hn : n < n') (γ2 : ℝ) :
    spheroidalEigenvalue n m γ2 < spheroidalEigenvalue n' m γ2 := by
  have h1 := (spheroidalEigenvalue_spec hmn γ2).2
  have h2 := (spheroidalEigenvalue_spec (hmn.trans hn.le) γ2).2
  refine lt_of_encard_inter_Iio_lt h1 h2 ?_
  have : n - m < n' - m := by omega
  exact_mod_cast this

/-- **Large degree** (DLMF 30.3.2): `λ^m_n(γ²) = n(n+1) - γ²/2 + O(n⁻²)` as `n → ∞`. -/
@[dlmf 30.3.E2]
theorem spheroidalEigenvalue_isBigO_atTop (m : ℕ) (γ2 : ℝ) :
    (fun n : ℕ => spheroidalEigenvalue n m γ2 - ((n : ℝ) * (n + 1) - γ2 / 2)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
  spheroidalEigenvalue_largeDegree_isBigO m γ2

/-- **The Legendre case** (DLMF 30.3.3): `λ^m_n(0) = n(n+1)`. -/
@[dlmf 30.3.E3]
theorem spheroidalEigenvalue_zero {n m : ℕ} (hmn : m ≤ n) :
    spheroidalEigenvalue n m 0 = (n : ℝ) * (n + 1) :=
  spheroidalEigenvalue_gamma_zero hmn

/-- **Derivative bounds** (DLMF 30.3.4): `-1 < dλ^m_n(γ²)/d(γ²) < 0`. -/
@[dlmf 30.3.E4]
theorem spheroidalEigenvalue_deriv_bounds {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t => spheroidalEigenvalue n m t) d γ2 ∧ -1 < d ∧ d < 0 := by
  let l := spheroidalEigenvalue n m γ2
  let G (j : ℕ) := frobeniusRealGreenIntegral m j γ2 l γ2 l
  have hG₀ : 0 < G m := frobeniusRealGreenIntegral_pos m m γ2 l
  have hG₁ : 0 < G (m + 1) := frobeniusRealGreenIntegral_pos m (m + 1) γ2 l
  have hGlt : G (m + 1) < G m := frobeniusRealGreenIntegral_succ_lt m m γ2 l
  refine ⟨-G (m + 1) / G m, hasDerivAt_spheroidalEigenvalue_greenIntegral hmn γ2, ?_,
    div_neg_of_neg_of_pos (neg_neg_of_pos hG₁) hG₀⟩
  rw [lt_div_iff₀ hG₀]
  linarith

/-! ### §30.3(iii) Transcendental equation -/

/-- Pincherle's criterion with a divergent ratio: for a backward solution `w` of
`w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` with `w₀ ≠ 0`, nonvanishing `a_k`, `w_k` eventually nonzero
and `|w_k/(a_{k+1} w_{k+2})| → ∞`, the continued fraction `a₀/(b₀ + a₁/(b₁ + ⋯))` has the value
`a₀ w₁/w₀`. -/
theorem hasContinuedFraction_of_norm_ratio_tendsto_atTop {a b w : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hw : ∀ k, w k = b k * w (k + 1) + a (k + 1) * w (k + 2)) (hw0 : w 0 ≠ 0)
    (hwev : ∀ᶠ k in atTop, w k ≠ 0)
    (hlim : Tendsto (fun k => ‖w k / (a (k + 1) * w (k + 2))‖) atTop atTop) :
    DLMF.Core.HasContinuedFraction a b (a 0 * w 1 / w 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hwev
  have hshift := (hlim.comp (tendsto_add_atTop_nat (N + 1))).eventually_ge_atTop 3
  obtain ⟨M, hM⟩ := eventually_atTop.mp hshift
  have hsum := GenContFract.tendsto_norm_sum_of_ratio_ge (T := GenContFract.telescopeTerm a w N)
    (q := 3) (by norm_num) (N := M)
    (GenContFract.telescopeTerm_ne_zero hw0 ha hN M) fun i hi => by
      rw [GenContFract.telescopeTerm_succ ha hN i, norm_mul, norm_neg]
      have := hM i hi
      simp only [Function.comp_apply] at this
      rw [show i + (N + 1) = N + i + 1 by ring, show N + i + 1 + 1 = N + i + 2 by ring,
        show N + i + 1 + 2 = N + i + 3 by ring] at this
      nlinarith [norm_nonneg (GenContFract.telescopeTerm a w N i)]
  have h := GenContFract.tendsto_ofFun_convs_of_sum (h := (0 : ℂ)) hw hw0 ha hN hsum
  rw [zero_add] at h
  unfold DLMF.Core.HasContinuedFraction
  refine h.congr fun K => ?_
  have := DLMF.Legendre.ContinuedFraction.continuants_eq (b := b) (K := K) (fun k _ _ => ha k) K
    le_rfl
  simp only [DLMF.Core.continuedFractionTail, this]
  rfl

/-- The right side of 30.3.5 for a minimal solution `d` of
`α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0`: the continued fraction
`α_pγ_{p+2}/(β_{p+2} - λ - α_{p+2}γ_{p+4}/(⋯))` has the value `-α_p d_{p+2}/d_p`. -/
theorem hasContinuedFraction_of_minimal {α β γ : ℕ → ℝ} {lam : ℝ} {d : ℕ → ℝ} {p : ℕ}
    (hrec : ∀ i : ℕ, α (p + 2 * i + 2) * d (p + 2 * i + 4) +
      (β (p + 2 * i + 2) - lam) * d (p + 2 * i + 2) + γ (p + 2 * i + 2) * d (p + 2 * i) = 0)
    (hα : ∀ j, α j ≠ 0) (hγ : ∀ j, 2 ≤ j → γ j ≠ 0) (hdp : d p ≠ 0)
    (hev : ∀ᶠ i in atTop, d (p + 2 * i) ≠ 0)
    (hratio : Tendsto (fun i => ‖d (p + 2 * i) * γ (p + 2 * i + 2) /
      (α (p + 2 * i + 2) * d (p + 2 * i + 4))‖) atTop atTop) :
    DLMF.Core.HasContinuedFraction
      (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
      (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) ((-(α p * d (p + 2) / d p) : ℝ) : ℂ) := by
  set T : ℕ → ℝ := fun i => ∏ l ∈ Finset.range i, -(γ (p + 2 * l + 2))⁻¹
  have hTs : ∀ i, T (i + 1) = T i * -(γ (p + 2 * i + 2))⁻¹ := fun i =>
    Finset.prod_range_succ _ _
  have hTne : ∀ i, T i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun l _ => neg_ne_zero.2 (inv_ne_zero (hγ _ (by omega)))
  have e1 : ∀ k, p + 2 * (k + 1) = p + 2 * k + 2 := fun k => by ring
  have e2 : ∀ k, p + 2 * (k + 1) + 2 = p + 2 * k + 4 := fun k => by ring
  have hR : ∀ k, d (p + 2 * k) * T k = (β (p + 2 * k + 2) - lam) * (d (p + 2 * k + 2) * T (k + 1)) +
      -1 * (α (p + 2 * k + 2) * γ (p + 2 * k + 4)) * (d (p + 2 * k + 4) * T (k + 2)) := by
    intro k
    have h := hrec k
    have hi1 := mul_inv_cancel₀ (hγ (p + 2 * k + 2) (by omega))
    have hi2 := mul_inv_cancel₀ (hγ (p + 2 * k + 4) (by omega))
    rw [hTs (k + 1), hTs k, e2]
    linear_combination (T k * (γ (p + 2 * k + 2))⁻¹) * h - d (p + 2 * k) * T k * hi1 +
      α (p + 2 * k + 2) * d (p + 2 * k + 4) * T k * (γ (p + 2 * k + 2))⁻¹ * hi2
  set a : ℕ → ℂ := fun i => (if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2) : ℂ)
  set w : ℕ → ℂ := fun i => ((d (p + 2 * i) * T i : ℝ) : ℂ)
  have ha : ∀ i, a i ≠ 0 := fun i => by
    refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero ?_ ?_) <;> norm_cast
    · exact hα _
    · exact hγ _ (by omega)
  have hw : ∀ k, w k = ((β (p + 2 * k + 2) - lam : ℝ) : ℂ) * w (k + 1) + a (k + 1) * w (k + 2) := by
    intro k
    simp only [w, a, ite_eq_right (Nat.succ_ne_zero k), e1]
    exact_mod_cast hR k
  have hw0 : w 0 ≠ 0 := by
    simp only [w]; exact_mod_cast mul_ne_zero (by simpa using hdp) (hTne 0)
  have hwev : ∀ᶠ k in atTop, w k ≠ 0 := hev.mono fun k hk => by
    simp only [w]; exact_mod_cast mul_ne_zero hk (hTne k)
  have hlim : Tendsto (fun k => ‖w k / (a (k + 1) * w (k + 2))‖) atTop atTop := by
    refine hratio.congr fun k => ?_
    have hg1 := hγ (p + 2 * k + 2) (by omega)
    have hg2 := hγ (p + 2 * k + 4) (by omega)
    have hr : d (p + 2 * k) * T k / (-1 * (α (p + 2 * k + 2) * γ (p + 2 * k + 4)) *
        (d (p + 2 * k + 4) * T (k + 2))) = -(d (p + 2 * k) * γ (p + 2 * k + 2) /
          (α (p + 2 * k + 2) * d (p + 2 * k + 4))) := by
      rw [hTs (k + 1), hTs k, e2]
      have := hα (p + 2 * k + 2)
      have := hTne k
      by_cases hd : d (p + 2 * k + 4) = 0
      · simp [hd]
      field_simp
    have : w k / (a (k + 1) * w (k + 2)) = ((d (p + 2 * k) * T k / (-1 * (α (p + 2 * k + 2) *
        γ (p + 2 * k + 4)) * (d (p + 2 * k + 4) * T (k + 2))) : ℝ) : ℂ) := by
      simp only [w, a, ite_eq_right (Nat.succ_ne_zero k), e1]
      push_cast
      ring
    rw [this, hr, Complex.norm_real, norm_neg]
  have hcf := hasContinuedFraction_of_norm_ratio_tendsto_atTop ha hw hw0 hwev hlim
  convert hcf using 1
  simp only [w, a, mul_zero, add_zero, ↓reduceIte, one_mul]
  have hT1 : T 1 = -(γ (p + 2))⁻¹ := by simp [T]
  have hT0 : T 0 = 1 := by simp [T]
  have hg := hγ (p + 2) (by omega)
  rw [hT1, hT0, show p + 2 * 1 = p + 2 by ring]
  have hg' : (γ (p + 2) : ℂ) ≠ 0 := by exact_mod_cast hg
  have hd' : (d p : ℂ) ≠ 0 := by exact_mod_cast hdp
  push_cast
  field_simp

/-- The left side of 30.3.5 for a solution `d` of `α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0`
(`2 ≤ j ≤ p`, same parity as `p`) with the bottom equation at `j = p mod 2`: for `p ≥ 2` the
finite continued fraction `α_{p-2}γ_p/(β_{p-2} - λ - ⋯/(β_{p mod 2} - λ))` equals
`-γ_p d_{p-2}/d_p`. -/
theorem continuedFractionTail_of_solution {α β γ : ℕ → ℝ} {lam : ℝ} {d : ℕ → ℝ} {p : ℕ}
    (hp : 2 ≤ p)
    (hrec : ∀ j, 2 ≤ j → j + 2 ≤ p → j % 2 = p % 2 →
      α j * d (j + 2) + (β j - lam) * d j + γ j * d (j - 2) = 0)
    (hbot : α (p % 2) * d (p % 2 + 2) + (β (p % 2) - lam) * d (p % 2) = 0)
    (hα : ∀ j, α j ≠ 0) (hγ : ∀ j, 2 ≤ j → γ j ≠ 0) (hdp : d p ≠ 0) :
    DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) =
      ((-(γ p * d (p - 2) / d p)) : ℝ) := by
  set N := p / 2
  set aL : ℕ → ℂ := fun i => (if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i) : ℂ)
  set bL : ℕ → ℂ := fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)
  have haL : ∀ k, 1 ≤ k → k < N → aL k ≠ 0 := fun k _ hk => by
    refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero ?_ ?_) <;> norm_cast
    · exact hα _
    · exact hγ _ (by omega)
  set S : ℕ → ℝ := fun i => ∏ l ∈ Finset.range i, -(α (p - 2 - 2 * l))⁻¹
  have hSs : ∀ i, S (i + 1) = S i * -(α (p - 2 - 2 * i))⁻¹ := fun i => Finset.prod_range_succ _ _
  set w : ℕ → ℂ := fun i => if i ≤ N then ((d (p - 2 * i) * S i : ℝ) : ℂ) else 0
  have hw : ∀ k ≤ N - 1, w k = bL k * w (k + 1) + aL (k + 1) * w (k + 2) := by
    intro k hk
    have hi1 := mul_inv_cancel₀ (hα (p - 2 - 2 * k))
    rcases Nat.lt_or_ge (k + 1) N with hlt | hge
    · have hi2 := mul_inv_cancel₀ (hα (p - 2 - 2 * (k + 1)))
      have h := hrec (p - 2 - 2 * k) (by omega) (by omega) (by omega)
      rw [show p - 2 - 2 * k + 2 = p - 2 * k by omega,
        show p - 2 - 2 * k - 2 = p - 2 * (k + 2) by omega] at h
      have hR : d (p - 2 * k) * S k =
          (β (p - 2 - 2 * k) - lam) * (d (p - 2 * (k + 1)) * S (k + 1)) +
          -1 * (α (p - 2 - 2 * (k + 1)) * γ (p - 2 * (k + 1))) *
            (d (p - 2 * (k + 2)) * S (k + 2)) := by
        rw [hSs (k + 1), hSs k, show p - 2 * (k + 1) = p - 2 - 2 * k by omega]
        linear_combination (S k * (α (p - 2 - 2 * k))⁻¹) * h - d (p - 2 * k) * S k * hi1 +
          S k * (α (p - 2 - 2 * k))⁻¹ * γ (p - 2 - 2 * k) * d (p - 2 * (k + 2)) * hi2
      simp only [w, aL, bL, ite_eq_right (Nat.succ_ne_zero k), ite_eq_left (by omega : k ≤ N),
        ite_eq_left (by omega : k + 1 ≤ N), ite_eq_left (by omega : k + 2 ≤ N)]
      exact_mod_cast hR
    · have hk1 : k + 1 = N := by omega
      have h := hbot
      rw [show p % 2 + 2 = p - 2 * k by omega, show p % 2 = p - 2 - 2 * k by omega] at h
      have hR : d (p - 2 * k) * S k =
          (β (p - 2 - 2 * k) - lam) * (d (p - 2 * (k + 1)) * S (k + 1)) := by
        rw [hSs k, show p - 2 * (k + 1) = p - 2 - 2 * k by omega]
        linear_combination (S k * (α (p - 2 - 2 * k))⁻¹) * h - d (p - 2 * k) * S k * hi1
      simp only [w, bL, ite_eq_left (by omega : k ≤ N), ite_eq_left (by omega : k + 1 ≤ N),
        ite_eq_right (by omega : ¬ k + 2 ≤ N), mul_zero, add_zero]
      exact_mod_cast hR
  obtain ⟨inv1, inv2⟩ := GenContFract.ofFun_backward_invariant_of_le (h := (0 : ℂ)) (N - 1) hw
  rw [show N - 1 + 1 = N by omega, show N - 1 + 2 = N + 1 by omega] at inv1 inv2
  have hwN1 : w (N + 1) = 0 := ite_eq_right (by omega)
  have hw0 : w 0 = ((d p : ℝ) : ℂ) := by simp [w, S]
  have hw1 : w 1 = ((d (p - 2) * -(α (p - 2))⁻¹ : ℝ) : ℂ) := by
    simp only [w, ite_eq_left (by omega : 1 ≤ N)]
    simp [S]
  rw [hwN1, mul_zero, add_zero, zero_mul, add_zero] at inv1
  rw [hwN1, mul_zero, add_zero] at inv2
  have hd0 : (d p : ℂ) ≠ 0 := by exact_mod_cast hdp
  have hα2 : (α (p - 2) : ℂ) ≠ 0 := by exact_mod_cast hα (p - 2)
  rw [hw0] at inv2
  have hwN : w N ≠ 0 := fun h => hd0 (by rw [← inv2, h, mul_zero])
  have := DLMF.Legendre.ContinuedFraction.continuants_eq (b := bL) haL N le_rfl
  simp only [DLMF.Core.continuedFractionTail, this]
  change (GenContFract.ofFun 0 aL bL).nums N / (GenContFract.ofFun 0 aL bL).dens N = _
  rw [← mul_div_mul_right _ _ hwN, inv1, inv2, hw1]
  simp only [aL, ↓reduceIte, one_mul, mul_zero, Nat.sub_zero]
  push_cast
  field_simp

/-- **The continued-fraction equation** 30.3.5 for a minimal solution `d` of
`α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0` (`j ≥ 2` of the parity of `p`, with the bottom
equation at `j = p mod 2`), `d_p ≠ 0`, `d` eventually nonzero along `p + 2ℕ` and
`|d_{p+2i}γ_{p+2i+2}/(α_{p+2i+2} d_{p+2i+4})| → ∞`. -/
theorem cf_equation_of_minimal {α β γ : ℕ → ℝ} {lam : ℝ} {d : ℕ → ℝ} {p : ℕ}
    (hrec : ∀ j, 2 ≤ j → j % 2 = p % 2 →
      α j * d (j + 2) + (β j - lam) * d j + γ j * d (j - 2) = 0)
    (hbot : α (p % 2) * d (p % 2 + 2) + (β (p % 2) - lam) * d (p % 2) = 0)
    (hα : ∀ j, α j ≠ 0) (hγ : ∀ j, 2 ≤ j → γ j ≠ 0) (hdp : d p ≠ 0)
    (hev : ∀ᶠ i in atTop, d (p + 2 * i) ≠ 0)
    (hratio : Tendsto (fun i => ‖d (p + 2 * i) * γ (p + 2 * i + 2) /
      (α (p + 2 * i + 2) * d (p + 2 * i + 4))‖) atTop atTop) :
    ∃ v : ℂ, DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v ∧
      ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v := by
  refine ⟨_, hasContinuedFraction_of_minimal (fun i => ?_) hα hγ hdp hev hratio, ?_⟩
  · have h := hrec (p + 2 * i + 2) (by omega) (by omega)
    rwa [show p + 2 * i + 2 + 2 = p + 2 * i + 4 by ring,
      show p + 2 * i + 2 - 2 = p + 2 * i by omega] at h
  rcases Nat.lt_or_ge p 2 with hp | hp
  · rw [show p / 2 = 0 by omega, DLMF.Core.continuedFractionTail,
      DLMF.Core.continuedFractionContinuants_zero]
    rw [show p % 2 = p by omega] at hbot
    have key : β p - lam = -(α p * d (p + 2) / d p) := by
      field_simp; linear_combination hbot
    simp only [zero_div, sub_zero]
    exact_mod_cast key
  · rw [continuedFractionTail_of_solution hp (fun j hj _ hjp => hrec j hj hjp) hbot hα hγ hdp]
    have h := hrec p hp rfl
    have key : β p - lam - -(γ p * d (p - 2) / d p) = -(α p * d (p + 2) / d p) := by
      field_simp; linear_combination h
    exact_mod_cast key



/-- For `γ² ≠ 0` the Ferrers coefficients are eventually nonzero and
`|a^m_{n,c+t}/a^m_{n,c+t+1}| → ∞` as `t → ∞` (from 30.8.7). -/
theorem tendsto_abs_spheroidalCoeff_ratio {n m : ℕ} (hmn : m ≤ n) {γ2 : ℝ} (hγ : γ2 ≠ 0)
    (c : ℤ) :
    (∀ᶠ t : ℕ in atTop, spheroidalCoeff n m γ2 (c + t) ≠ 0) ∧
      Tendsto (fun t : ℕ => |spheroidalCoeff n m γ2 (c + t) / spheroidalCoeff n m γ2 (c + t + 1)|)
        atTop atTop := by
  set a := spheroidalCoeff n m γ2
  set f : ℕ → ℝ := fun K => (K : ℝ) ^ 2 * a K / a ((K : ℤ) - 1)
  have hf : Tendsto f atTop (𝓝 (γ2 / 16)) := by
    have h0 := (spheroidalCoeff_ratio_isBigO hmn γ2).trans_tendsto
      tendsto_inv_atTop_nhds_zero_nat
    simpa using h0.add_const (γ2 / 16)
  have hne : ∀ᶠ K in atTop, f K ≠ 0 :=
    hf.eventually_ne (div_ne_zero hγ (by norm_num))
  have hK : ∀ᶠ K : ℕ in atTop, a K ≠ 0 ∧ a ((K : ℤ) - 1) ≠ 0 := hne.mono fun K hK => by
    refine ⟨fun h => hK ?_, fun h => hK ?_⟩ <;> simp [f, h]
  have hlim : Tendsto (fun K : ℕ => |a ((K : ℤ) - 1) / a K|) atTop atTop := by
    have h1 : Tendsto (fun K : ℕ => (K : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun K => |f K|⁻¹) atTop (𝓝 (|γ2 / 16|⁻¹)) :=
      (continuous_abs.tendsto _ |>.comp hf).inv₀ (by positivity)
    refine (h1.atTop_mul_pos (by positivity) h2).congr' ?_
    filter_upwards [hK, eventually_ge_atTop 1] with K ⟨h1, h2⟩ hK1
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    simp only [f, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    field_simp
  have hs : Tendsto (fun t : ℕ => (c + t + 1).toNat) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b + c.natAbs, fun t ht => by omega⟩
  have he : ∀ᶠ t : ℕ in atTop, (((c + t + 1).toNat : ℕ) : ℤ) = c + t + 1 :=
    eventually_atTop.2 ⟨c.natAbs, fun t ht => by omega⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hs.eventually hK, he] with t ht he
    have := ht.2
    rwa [he, add_sub_cancel_right] at this
  · refine (hlim.comp hs).congr' ?_
    filter_upwards [he] with t he
    simp only [Function.comp_apply, he, add_sub_cancel_right]


/-- `|γ_J/α_J| ≥ 1/4` for the coefficients 30.3.7 when `J ≥ 2m + 3`. -/
theorem one_quarter_le_abs_spheroidalLegendreGamma_div_alpha {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0)
    {J : ℕ} (hJ : 2 * m + 3 ≤ J) :
    1 / 4 ≤ |spheroidalLegendreGamma m γ2 J / spheroidalLegendreAlpha m γ2 J| := by
  have hJr : 2 * (m : ℝ) + 3 ≤ J := by exact_mod_cast hJ
  have h1 : ((J : ℝ) + 2 * m + 1) * ((J : ℝ) + 2 * m + 2) ≤ (2 * ((J : ℝ) - 1)) * (2 * J) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h2 : (2 * (J : ℝ) + 2 * m - 3) * (2 * (J : ℝ) + 2 * m - 1) ≤
      (2 * (J : ℝ) + 2 * m + 3) * (2 * (J : ℝ) + 2 * m + 5) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h3 := mul_le_mul h1 h2 (by nlinarith) (by nlinarith)
  have hu : 0 < ((J : ℝ) - 1) * J := by nlinarith
  have hv : 0 < (2 * (J : ℝ) + 2 * m - 3) * (2 * (J : ℝ) + 2 * m - 1) := by nlinarith
  have he : spheroidalLegendreGamma m γ2 J / spheroidalLegendreAlpha m γ2 J =
      (((J : ℝ) - 1) * J * ((2 * (J : ℝ) + 2 * m + 3) * (2 * (J : ℝ) + 2 * m + 5))) /
        ((2 * (J : ℝ) + 2 * m - 3) * (2 * (J : ℝ) + 2 * m - 1) *
          (((J : ℝ) + 2 * m + 1) * ((J : ℝ) + 2 * m + 2))) := by
    rw [spheroidalLegendreGamma, spheroidalLegendreAlpha]
    field_simp
  rw [he, abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- The ratio condition of `cf_equation_of_minimal` for the coefficients 30.3.7, from
`|a_{c+t}/a_{c+t+1}| → ∞` for `d_{p+2e} = ±a_{c+e}`. -/
theorem tendsto_norm_legendre_ratio_of_abs_ratio {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0) {p : ℕ}
    {d : ℕ → ℝ} {a : ℤ → ℝ} {c : ℤ}
    (hdt : ∀ e : ℕ, d (p + 2 * e) = (-1) ^ ((p + 2 * e) / 2) * a (c + e))
    (hev0 : ∀ᶠ t : ℕ in atTop, a (c + t) ≠ 0)
    (hlim : Tendsto (fun t : ℕ => |a (c + t) / a (c + t + 1)|) atTop atTop) :
    Tendsto (fun t => ‖d (p + 2 * t) * spheroidalLegendreGamma m γ2 (p + 2 * t + 2) /
      (spheroidalLegendreAlpha m γ2 (p + 2 * t + 2) * d (p + 2 * t + 4))‖) atTop atTop := by
  have hprod := (Filter.Tendsto.atTop_mul_atTop₀ hlim
    (hlim.comp (tendsto_add_atTop_nat 1))).atTop_div_const
    (by norm_num : (0 : ℝ) < 4)
  refine tendsto_atTop_mono' _ ?_ hprod
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hev0, eventually_ge_atTop (m + 1)]
    with t h1 ht
  have hq := one_quarter_le_abs_spheroidalLegendreGamma_div_alpha hγ (m := m)
    (J := p + 2 * t + 2) (by omega)
  rw [abs_div] at hq
  have h1' : a (c + t + 1) ≠ 0 := by simpa [add_assoc] using h1
  rw [show p + 2 * t + 4 = p + 2 * (t + 2) by ring, hdt, hdt]
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  push_cast
  simp only [← add_assoc]
  rw [show c + (t : ℤ) + 2 = c + t + 1 + 1 by ring]
  have key : ∀ x y z g al : ℝ, 0 < y → 0 ≤ x → 0 ≤ z → 1 / 4 ≤ g / al →
      x / y * (y / z) / 4 ≤ x * g / (al * z) := fun x y z g al hy hx hz0 hg => by
    rcases eq_or_ne z 0 with hz | hz
    · simp [hz]
    rw [show x / y * (y / z) / 4 = x / z * (1 / 4) by field_simp,
      show x * g / (al * z) = x / z * (g / al) by ring]
    exact mul_le_mul_of_nonneg_left hg (div_nonneg hx hz0)
  exact key _ _ _ _ _ (abs_pos.2 h1') (abs_nonneg _) (abs_nonneg _) hq

/-- **The continued-fraction equation** 30.3.5 with the coefficients 30.3.7: the Ferrers
coefficients `(-1)^{⌊i/2⌋} a^m_{n,k}` (`n + 2k = m + i`) form a minimal solution of the
three-term recurrence, so Pincherle's theorem gives 30.3.5 at `λ = λ^m_n(γ²)`. -/
theorem spheroidal_cf_of_eigenvalue_legendre {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0) (p j : ℕ)
    (hcoef : spheroidalCoeff (m + p % 2 + 2 * j) m γ2
      (((p : ℤ) + m - (m + p % 2 + 2 * j)) / 2) ≠ 0) :
    ∃ v : ℂ, DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (spheroidalLegendreAlpha m γ2 (p + 2 * i) *
          spheroidalLegendreGamma m γ2 (p + 2 * i + 2)) : ℂ))
        (fun i => ((spheroidalLegendreBeta m γ2 (p + 2 * i + 2) -
          spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ)) v ∧
      ((spheroidalLegendreBeta m γ2 p - spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ) -
        DLMF.Core.continuedFractionTail
          (fun i => ((if i = 0 then 1 else -1) * (spheroidalLegendreAlpha m γ2 (p - 2 - 2 * i) *
            spheroidalLegendreGamma m γ2 (p - 2 * i)) : ℂ))
          (fun i => ((spheroidalLegendreBeta m γ2 (p - 2 - 2 * i) -
            spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ)) 0 (p / 2) = v := by
  set n := m + p % 2 + 2 * j
  have hmn : m ≤ n := by omega
  set a := spheroidalCoeff n m γ2
  set lam := spheroidalEigenvalue n m γ2
  set d : ℕ → ℝ := fun i => (-1) ^ (i / 2) * a (((i : ℤ) + m - n) / 2)
  have hR : (((n - m) / 2 : ℕ) : ℤ) = j := by omega
  -- the coefficients of 30.8.4 at `n + 2k = m + i` are those of 30.3.7 at `i`
  have hcoefs : ∀ (i : ℕ) (k : ℤ), (n : ℝ) + 2 * k = m + i →
      spheroidalRecurrenceA n m γ2 k = -spheroidalLegendreGamma m γ2 i ∧
      spheroidalRecurrenceB n m γ2 k = spheroidalLegendreBeta m γ2 i ∧
      spheroidalRecurrenceC n m γ2 k = -spheroidalLegendreAlpha m γ2 i := by
    intro i k hk
    have hn' : (n : ℝ) = m + i - 2 * k := by linarith
    simp only [spheroidalRecurrenceA, spheroidalRecurrenceB, spheroidalRecurrenceC,
      spheroidalLegendreAlpha, spheroidalLegendreBeta, spheroidalLegendreGamma, hn']
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hα : ∀ i, spheroidalLegendreAlpha m γ2 i ≠ 0 := fun i => by
    rw [spheroidalLegendreAlpha]
    exact div_ne_zero (mul_ne_zero hγ (by positivity)) (by positivity)
  have hγ' : ∀ i, 2 ≤ i → spheroidalLegendreGamma m γ2 i ≠ 0 := fun i hi => by
    have hir : (2 : ℝ) ≤ i := by exact_mod_cast hi
    rw [spheroidalLegendreGamma]
    refine div_ne_zero (mul_ne_zero hγ (mul_ne_zero ?_ ?_)) (mul_ne_zero ?_ ?_) <;>
      exact ne_of_gt (by linarith)
  have hcn : ∀ i : ℕ, i % 2 = p % 2 → (n : ℝ) + 2 * ((((i : ℤ) + m - n) / 2 : ℤ) : ℝ) = m + i :=
    fun i hi => by
      have : (n : ℤ) + 2 * (((i : ℤ) + m - n) / 2) = m + i := by omega
      exact_mod_cast this
  have hidx : ∀ i : ℕ, i % 2 = p % 2 → ∀ e : ℕ,
      (((i + 2 * e : ℕ) : ℤ) + m - n) / 2 = ((i : ℤ) + m - n) / 2 + e := fun i hi e => by omega
  set c := ((p : ℤ) + m - n) / 2
  have hdt : ∀ e : ℕ, d (p + 2 * e) = (-1) ^ ((p + 2 * e) / 2) * a (c + e) := fun e => by
    simp only [d]; rw [hidx p rfl e]
  obtain ⟨hev0, hlim⟩ := tendsto_abs_spheroidalCoeff_ratio hmn hγ c
  refine cf_equation_of_minimal (d := d) (fun i hi hpar => ?_) ?_ hα hγ' ?_ ?_ ?_
  · -- the recurrence for `i ≥ 2`
    set k := ((i : ℤ) + m - n) / 2
    have h := spheroidalCoeff_recurrence_of_le hmn γ2 (k := k) (by omega)
    rw [ite_eq_left (by omega)] at h
    obtain ⟨hA, hB, hC⟩ := hcoefs i k (hcn i hpar)
    rw [hA, hB, hC] at h
    have e2 : (((i + 2 : ℕ) : ℤ) + m - n) / 2 = k + 1 := by omega
    have e0 : (((i - 2 : ℕ) : ℤ) + m - n) / 2 = k - 1 := by omega
    have s2 : (i + 2) / 2 = (i - 2) / 2 + 2 := by omega
    have s0 : i / 2 = (i - 2) / 2 + 1 := by omega
    simp only [d, e2, e0, s2, s0, pow_succ]
    linear_combination (-(-1 : ℝ) ^ ((i - 2) / 2)) * h
  · -- the bottom equation at `i = p mod 2`
    have h := spheroidalCoeff_recurrence_of_le hmn γ2 (k := -(((n - m) / 2 : ℕ) : ℤ)) le_rfl
    rw [ite_eq_right (by omega), mul_zero, zero_add] at h
    obtain ⟨-, hB, hC⟩ := hcoefs (p % 2) (-(((n - m) / 2 : ℕ) : ℤ)) (by
      have h1 : (n : ℝ) = m + ((p % 2 : ℕ) : ℝ) + 2 * (((n - m) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show n = m + p % 2 + 2 * ((n - m) / 2) by omega)
      rw [h1, Int.cast_neg, Int.cast_natCast]
      ring)
    rw [hB, hC] at h
    have e2 : (((p % 2 + 2 : ℕ) : ℤ) + m - n) / 2 = -(((n - m) / 2 : ℕ) : ℤ) + 1 := by omega
    have e0 : (((p % 2 : ℕ) : ℤ) + m - n) / 2 = -(((n - m) / 2 : ℕ) : ℤ) := by omega
    have s2 : (p % 2 + 2) / 2 = 1 := by omega
    have s0 : p % 2 / 2 = 0 := by omega
    simp only [d, e2, e0, s2, s0, pow_one, pow_zero]
    linear_combination h
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hcoef
  · filter_upwards [hev0] with t ht
    rw [hdt]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ht
  exact tendsto_norm_legendre_ratio_of_abs_ratio hγ hdt hev0 hlim


/-- A solution of `A_t v_{t+2} + D_t v_{t+1} + C_t v_t = 0` with `D_t/A_t → -1`, `C_t/A_t → 0`,
`C_t ≠ 0`, `v_0 ≠ 0` and `v_t 2^t` bounded is the minimal solution: it is eventually nonzero and
`|v_t C_t/(A_t v_{t+2})| → ∞`. -/
theorem minimal_of_bounded_of_recurrence {A D C v : ℕ → ℝ} (hA : ∀ t, A t ≠ 0)
    (hC : ∀ t, C t ≠ 0) (hD : Tendsto (fun t => D t / A t) atTop (𝓝 (-1)))
    (hCA : Tendsto (fun t => C t / A t) atTop (𝓝 0))
    (hrec : ∀ t, A t * v (t + 2) + D t * v (t + 1) + C t * v t = 0) (hv0 : v 0 ≠ 0)
    {K : ℝ} (hbdd : ∀ t, ‖v t * 2 ^ t‖ ≤ K) :
    (∀ᶠ t in atTop, v t ≠ 0) ∧
      Tendsto (fun t => ‖v t * C t / (A t * v (t + 2))‖) atTop atTop := by
  set x : ℕ → ℝ := fun t => v t * 2 ^ t
  have hrx : ∀ t, x (t + 2) + 2 * (D t / A t) * x (t + 1) + 4 * (C t / A t) * x t = 0 := by
    intro t
    have hA' := hA t
    simp only [x, pow_succ]
    field_simp
    linear_combination (2 : ℝ) ^ t * 4 * hrec t
  have ha : Tendsto (fun t => 2 * (D t / A t)) atTop (𝓝 (-((0 : ℝ) + 2))) := by
    simpa using hD.const_mul 2
  have hb : Tendsto (fun t => 4 * (C t / A t)) atTop (𝓝 ((0 : ℝ) * 2)) := by
    simpa using hCA.const_mul 4
  have hρ : ‖(0 : ℝ)‖ < ‖(2 : ℝ)‖ := by norm_num
  -- `v` does not vanish eventually: backward recursion
  have hne : ∃ᶠ t in atTop, x t ≠ 0 := by
    rw [frequently_atTop]
    intro N
    by_contra hcon
    push Not at hcon
    have hz : ∀ t, v (N + t) = 0 := by
      intro t
      have := hcon (N + t) (by omega)
      simpa [x] using this
    have hdown : ∀ k, k ≤ N → v (N - k) = 0 ∧ v (N - k + 1) = 0 := by
      intro k
      induction k with
      | zero => intro _; exact ⟨by simpa using hz 0, by simpa using hz 1⟩
      | succ k ih =>
        intro hk
        obtain ⟨h0, h1⟩ := ih (by omega)
        have h := hrec (N - (k + 1))
        rw [show N - (k + 1) + 2 = N - k + 1 by omega, show N - (k + 1) + 1 = N - k by omega,
          h0, h1, mul_zero, mul_zero, zero_add, zero_add] at h
        refine ⟨(mul_eq_zero.1 h).resolve_left (hC _), ?_⟩
        rwa [show N - (k + 1) + 1 = N - k by omega]
    exact hv0 (by simpa using (hdown N le_rfl).1)
  obtain ⟨hnz, -⟩ := exists_ratio_limit_of_recurrence hρ ha hb (Eventually.of_forall hrx) hne
  have hlim := tendsto_succ_div_of_recurrence_of_bounded hρ (by norm_num) ha hb
    (Eventually.of_forall hrx) hbdd hne
  have hvnz : ∀ᶠ t in atTop, v t ≠ 0 := hnz.mono fun t ht h => ht (by simp [x, h])
  -- `ρ_t = v_{t+1}/v_t → 0`
  have hρ0 : Tendsto (fun t => v (t + 1) / v t) atTop (𝓝 0) := by
    have := hlim.div_const 2
    rw [zero_div] at this
    refine this.congr' ?_
    filter_upwards [hvnz] with t ht
    simp only [x, pow_succ]
    field_simp
  refine ⟨hvnz, ?_⟩
  have hinv : Tendsto (fun t => ‖v (t + 2) / v (t + 1)‖⁻¹) atTop atTop := by
    have h1 := (hρ0.comp (tendsto_add_atTop_nat 1)).norm
    simp only [norm_zero] at h1
    refine Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hvnz,
      (tendsto_add_atTop_nat 2).eventually hvnz] with t h1 h2
    exact norm_pos_iff.2 (div_ne_zero h2 h1)
  have hlow : Tendsto (fun t => 1 / 2 * ‖v (t + 2) / v (t + 1)‖⁻¹ - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hinv.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [(tendsto_add_atTop_nat 2).eventually hvnz,
    hD.norm.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < ‖(-1 : ℝ)‖ by norm_num))] with t h2 h3
  have hA' := hA t
  have he : v t * C t / (A t * v (t + 2)) = -(D t / A t) * (v (t + 2) / v (t + 1))⁻¹ - 1 := by
    rw [inv_div]
    field_simp
    linear_combination hrec t
  rw [he]
  calc 1 / 2 * ‖v (t + 2) / v (t + 1)‖⁻¹ - 1
      ≤ ‖D t / A t‖ * ‖v (t + 2) / v (t + 1)‖⁻¹ - 1 := by
        gcongr
    _ = ‖-(D t / A t) * (v (t + 2) / v (t + 1))⁻¹‖ - ‖(1 : ℝ)‖ := by
        rw [norm_mul, norm_neg, norm_inv, norm_one]
    _ ≤ _ := norm_sub_norm_le _ _


/-- Iterated derivatives of an entire function real on `ℝ` are real on `ℝ`. -/
theorem differentiable_iteratedDeriv_and_im_eq_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hreal : ∀ x : ℝ, (g x).im = 0) (j : ℕ) :
    Differentiable ℂ (iteratedDeriv j g) ∧ ∀ x : ℝ, (iteratedDeriv j g x).im = 0 := by
  induction j with
  | zero => simpa using ⟨hg, hreal⟩
  | succ j ih =>
    rw [iteratedDeriv_succ]
    refine ⟨fun z => ((ih.1.analyticAt z).deriv).differentiableAt, fun x => ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => (iteratedDeriv j g t).im)
        (deriv (iteratedDeriv j g) x).im x := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((ih.1 x).hasDerivAt.comp_ofReal)
      simpa only [Function.comp_def, Complex.imCLM_apply] using h
    have h0 : HasDerivAt (fun t : ℝ => (iteratedDeriv j g t).im) 0 x := by
      simp only [ih.2]; exact hasDerivAt_const x 0
    exact h1.unique h0

/-- The Taylor coefficients `g_k = g^{(k)}(0)/k!` of an entire function satisfy `|g_k| 2^k ≤ K`. -/
theorem exists_abs_taylorCoeff_mul_two_pow_le {G : ℂ → ℂ} (hG : Differentiable ℂ G) :
    ∃ K : ℝ, ∀ k : ℕ, |(iteratedDeriv k G 0).re / (k.factorial : ℝ)| * 2 ^ k ≤ K := by
  have hs := (Complex.hasSum_taylorSeries_of_entire hG 0 2).summable
  obtain ⟨K, hK⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨K, fun k => le_trans ?_ (hK ⟨k, rfl⟩)⟩
  simp only [sub_zero, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    Complex.norm_two, abs_div, Nat.abs_cast]
  have := Complex.abs_re_le_norm (iteratedDeriv k G 0)
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hf]
  field_simp
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]

/-- The limits `(β_J - λ)/α_J → -1` and `γ_J/α_J → 0` (coefficients 30.3.6) along
`J = p + 2t + 2`. -/
theorem tendsto_spheroidalPower_ratios (m : ℕ) (γ2 lam : ℝ) (p : ℕ) :
    Tendsto (fun t => (spheroidalPowerBeta m γ2 (p + 2 * t + 2) - lam) /
        spheroidalPowerAlpha m γ2 (p + 2 * t + 2)) atTop (𝓝 (-1)) ∧
      Tendsto (fun t => γ2 / spheroidalPowerAlpha m γ2 (p + 2 * t + 2)) atTop (𝓝 0) := by
  set J : ℕ → ℕ := fun t => p + 2 * t + 2
  have hJ : Tendsto J atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun t ht => by simp only [J]; omega⟩
  have hJr : Tendsto (fun t => ((J t : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hJ
  have i1 : Tendsto (fun t => 1 / ((J t : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hJ
  have i2 : Tendsto (fun t => 1 / ((J t : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_atTop_add_const_right _ 2 hJr).inv_tendsto_atTop).congr fun t => ?_
    simp [one_div]
  have i3 : Tendsto (fun t => (J t : ℝ) / ((J t : ℝ) + 1)) atTop (𝓝 1) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).comp hJ
  have hDA : Tendsto (fun t => (spheroidalPowerBeta m γ2 (J t) - lam) /
      spheroidalPowerAlpha m γ2 (J t)) atTop (𝓝 (-1)) := by
    -- `D/A → -1`
    have e : ∀ t, (spheroidalPowerBeta m γ2 (J t) - lam) / spheroidalPowerAlpha m γ2 (J t) =
        -1 - ((2 * (m : ℝ) - 2) * ((J t : ℝ) / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2)) +
          ((m : ℝ) ^ 2 + m - 2 - γ2 - lam) * (1 / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2))) := by
      intro t
      simp only [spheroidalPowerBeta, spheroidalPowerAlpha]
      field_simp
      ring
    simp only [e]
    simpa using ((((i3.const_mul _).mul i2).add ((i1.const_mul _).mul i2)).const_sub (-1))
  have hCA : Tendsto (fun t => γ2 / spheroidalPowerAlpha m γ2 (J t)) atTop (𝓝 0) := by
    -- `C/A → 0`
    have e : ∀ t, γ2 / spheroidalPowerAlpha m γ2 (J t) =
        -γ2 * (1 / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2)) := by
      intro t
      simp only [spheroidalPowerAlpha]
      field_simp
    simp only [e]
    simpa using (i1.const_mul (-γ2)).mul i2
  exact ⟨hDA, hCA⟩

/-- **The continued-fraction equation** 30.3.5 with the coefficients 30.3.6: the Taylor
coefficients `g_i` of the entire factor (30.4.4) form a minimal solution of the three-term
recurrence 30.4.5, so Pincherle's theorem gives 30.3.5 at `λ = λ^m_n(γ²)`. -/
theorem spheroidal_cf_of_eigenvalue_power {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0) (p j : ℕ)
    (hcoef : iteratedDeriv p (spheroidalPsFactor (m + p % 2 + 2 * j) m γ2) 0 ≠ 0) :
    ∃ v : ℂ, DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (spheroidalPowerAlpha m γ2 (p + 2 * i) *
          spheroidalPowerGamma m γ2 (p + 2 * i + 2)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p + 2 * i + 2) -
          spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ)) v ∧
      ((spheroidalPowerBeta m γ2 p - spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ) -
        DLMF.Core.continuedFractionTail
          (fun i => ((if i = 0 then 1 else -1) * (spheroidalPowerAlpha m γ2 (p - 2 - 2 * i) *
            spheroidalPowerGamma m γ2 (p - 2 * i)) : ℂ))
          (fun i => ((spheroidalPowerBeta m γ2 (p - 2 - 2 * i) -
            spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 : ℝ) : ℂ)) 0 (p / 2) = v := by
  set n := m + p % 2 + 2 * j
  have hmn : m ≤ n := by omega
  have hG := spheroidalPsFactor_spec hmn γ2
  set G := spheroidalPsFactor n m γ2
  set lam := spheroidalEigenvalue n m γ2
  obtain ⟨hrec, -⟩ := spheroidalPs_coeff_recurrence hmn γ2
  set g : ℕ → ℝ := fun k => (iteratedDeriv k G 0).re / (k.factorial : ℝ)
  have hα : ∀ k, spheroidalPowerAlpha m γ2 k ≠ 0 := fun k => by
    rw [spheroidalPowerAlpha]
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)
  have hgp : g p ≠ 0 := by
    refine div_ne_zero (fun h => hcoef (Complex.ext h ?_)) (by positivity)
    simpa using (differentiable_iteratedDeriv_and_im_eq_zero hG.factor.differentiable hG.real p).2 0
  obtain ⟨K, hK⟩ := exists_abs_taylorCoeff_mul_two_pow_le hG.factor.differentiable
  set J : ℕ → ℕ := fun t => p + 2 * t + 2
  obtain ⟨hDA, hCA⟩ := tendsto_spheroidalPower_ratios m γ2 lam p
  have hrv : ∀ t, spheroidalPowerAlpha m γ2 (J t) * g (p + 2 * (t + 2)) +
      (spheroidalPowerBeta m γ2 (J t) - lam) * g (p + 2 * (t + 1)) + γ2 * g (p + 2 * t) = 0 := by
    intro t
    have h := hrec (J t)
    rw [ite_eq_left (by simp only [J]; omega)] at h
    simp only [J, spheroidalPowerGamma] at h ⊢
    rw [show p + 2 * t + 2 + 2 = p + 2 * (t + 2) by ring,
      show p + 2 * t + 2 - 2 = p + 2 * t by omega,
      show p + 2 * t + 2 = p + 2 * (t + 1) by ring] at h
    linear_combination h
  have hbd : ∀ t, ‖g (p + 2 * t) * 2 ^ t‖ ≤ K := by
    intro t
    have h := hK (p + 2 * t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (abs_nonneg _)) h
  obtain ⟨hev, hratio⟩ := minimal_of_bounded_of_recurrence
    (A := fun t => spheroidalPowerAlpha m γ2 (J t))
    (D := fun t => spheroidalPowerBeta m γ2 (J t) - lam)
    (C := fun _ => γ2) (v := fun t => g (p + 2 * t)) (fun t => hα _) (fun _ => hγ) hDA hCA
    hrv (by simpa using hgp) (K := K) hbd
  refine cf_equation_of_minimal (d := g) (fun i hi _ => ?_) ?_ hα (fun _ _ => hγ) hgp hev ?_
  · have h := hrec i
    rwa [ite_eq_left hi] at h
  · have h := hrec (p % 2)
    rwa [ite_eq_right (by omega), add_zero] at h
  · refine hratio.congr fun t => ?_
    simp only [J, spheroidalPowerGamma, show p + 2 * (t + 2) = p + 2 * t + 4 by ring]

/-- **The continued-fraction equation** (DLMF 30.3.5 with the coefficients 30.3.6 or 30.3.7),
for nonzero coupling `γ²`, the eigenvalue `λ = λ^m_n(γ²)` at `n = m + p mod 2 + 2j` satisfies
`β_p - λ - α_{p-2}γ_p/(β_{p-2} - λ - ⋯) = α_pγ_{p+2}/(β_{p+2} - λ - α_{p+2}γ_{p+4}/(⋯))`, the
right side converging. The left side is a finite continued fraction with last denominator
`β_0 - λ` or `β_1 - λ` (it is `0` for `p = 0, 1`). Nondegeneracy hypotheses (added; implicit in
DLMF): the finite continuant on the left is nonzero, and the coefficient of the expansion with
index `p` is nonzero (for 30.3.6 the Taylor coefficient `g_p` of the entire factor, 30.4.4; for
30.3.7 the Ferrers coefficient `a^m_{n,k}` with `n + 2k = m + p`, 30.8.1). -/
@[dlmf 30.3.E5, dlmf 30.3.E6, dlmf 30.3.E7]
theorem spheroidal_cf_of_eigenvalue {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0)
    (alt : Bool) (p j : ℕ) (hcoef : if alt then
        spheroidalCoeff (m + p % 2 + 2 * j) m γ2 (((p : ℤ) + m - (m + p % 2 + 2 * j)) / 2) ≠ 0
      else iteratedDeriv p (spheroidalPsFactor (m + p % 2 + 2 * j) m γ2) 0 ≠ 0)
    (hden :
      let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
      let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
      let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
      let lam : ℝ := spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2
      (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    let lam : ℝ := spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2
    ∃ v : ℂ, DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v ∧
      ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v := by
  cases alt <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcoef ⊢
  · exact spheroidal_cf_of_eigenvalue_power hγ p j hcoef
  · exact spheroidal_cf_of_eigenvalue_legendre hγ p j hcoef

/-- **The continued-fraction equation** (DLMF 30.3.5–30.3.7), roots are eigenvalues: a real root
`λ` of 30.3.5 (with the coefficients 30.3.6 or 30.3.7, a nonzero finite continuant on the left
and a convergent right side) is `λ^m_{m+p mod 2+2j}(γ²)` for some `j`. -/
@[dlmf 30.3.E5, dlmf 30.3.E6, dlmf 30.3.E7]
theorem spheroidal_eigenvalue_of_cf {m : ℕ} {γ2 : ℝ} (alt : Bool) (p : ℕ) (lam : ℝ) (v : ℂ) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0 →
    DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v →
    ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v →
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  exact spheroidal_eigenvalue_of_cf_aux alt p lam v

/-! ### §30.9 Asymptotic expansions of the eigenvalues -/

/-- **Prolate asymptotics** (DLMF 30.9.1–30.9.3): as `γ → +∞` (`γ² → +∞`), with
`q = 2(n-m)+1`, `λ^m_n(γ²) ∼ -γ² + γq + β_0 + β_1γ⁻¹ + β_2γ⁻² + ⋯`, with `β_0, …, β_5` as in
30.9.2–30.9.3 (`spheroidalProlateBeta`); the further coefficients exist but are not given. -/
@[dlmf 30.9.E1, dlmf 30.9.E2, dlmf 30.9.E3]
theorem spheroidalEigenvalue_prolate_asymptotic {n m : ℕ} (hmn : m ≤ n) :
    ∃ β : ℕ → ℝ, (∀ j ≤ 5, β j = spheroidalProlateBeta n m j) ∧
      HasAsymptoticExpansion atTop (fun (i : ℕ) (γ : ℝ) => γ ^ (-(i : ℝ))) β
        (fun γ => spheroidalEigenvalue n m (γ ^ 2) + γ ^ 2 - γ * (2 * ((n : ℝ) - m) + 1)) := by
  sorry

/-- **Oblate asymptotics** (DLMF 30.9.4–30.9.6): as `γ² → -∞`, writing `γ² = -κ²` with
`κ = |γ| → +∞` and `q = n + 1` (`n - m` even) or `q = n` (`n - m` odd),
`λ^m_n(γ²) ∼ 2qκ + c_0 + c_1κ⁻¹ + c_2κ⁻² + ⋯`, with `c_0, …, c_5` as in 30.9.5–30.9.6
(`spheroidalOblateC`). -/
@[dlmf 30.9.E4, dlmf 30.9.E5, dlmf 30.9.E6]
theorem spheroidalEigenvalue_oblate_asymptotic {n m : ℕ} (hmn : m ≤ n) :
    ∃ c : ℕ → ℝ, (∀ j ≤ 5, c j = spheroidalOblateC n m j) ∧
      HasAsymptoticExpansion atTop (fun (i : ℕ) (κ : ℝ) => κ ^ (-(i : ℝ))) c
        (fun κ => spheroidalEigenvalue n m (-κ ^ 2) - 2 * spheroidalOblateQ n m * κ) := by
  sorry

/-! ### Recessive coefficients (§30.8(ii)) through the continued-fraction equation -/

/-- `(c + βp)/(p + 2) → β` as `p → ∞`. -/
theorem tendsto_affine_div_natCast_add_two (c β : ℝ) :
    Tendsto (fun p : ℕ => (c + β * p) / ((p : ℝ) + 2)) atTop (𝓝 β) := by
  have h : Tendsto (fun p : ℕ => ((p : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have := (h.const_mul (c - 2 * β)).const_add β
  rw [mul_zero, add_zero] at this
  refine this.congr fun p => ?_
  have : (p : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The limits of the coefficients of 30.8.4 at `k = -N - 2 - p` as `p → ∞`. -/
theorem tendsto_spheroidalRecurrence_neg (n m : ℕ) (γ2 lam : ℝ) (N : ℕ) :
    Tendsto (fun p : ℕ => spheroidalRecurrenceA n m γ2 (-(N : ℤ) - 2 - p)) atTop
        (𝓝 (-γ2 / 4)) ∧
      Tendsto (fun p : ℕ => spheroidalRecurrenceC n m γ2 (-(N : ℤ) - 2 - p)) atTop
        (𝓝 (-γ2 / 4)) ∧
      Tendsto (fun p : ℕ => (spheroidalRecurrenceB n m γ2 (-(N : ℤ) - 2 - p) - lam) /
        ((p : ℝ) + 2) ^ 2) atTop (𝓝 4) := by
  have hinv : Tendsto (fun p : ℕ => ((p : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have L := tendsto_affine_div_natCast_add_two
  have hodd : ∀ (p : ℕ) (j : ℤ), Odd j → 2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) + j ≠ 0 := by
    intro p j hj
    obtain ⟨t, rfl⟩ := hj
    have : 2 * (n : ℤ) + 4 * (-(N : ℤ) - 2 - p) + (2 * t + 1) ≠ 0 := by omega
    exact_mod_cast this
  have hd : ∀ p : ℕ, ∀ j : ℤ, Odd j → ∀ x : ℝ, x = 2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) + j →
      x ≠ 0 := fun p j hj x hx => hx ▸ hodd p j hj
  set c : ℝ := (n : ℝ) - 2 * N - 4 with hc
  refine ⟨?_, ?_, ?_⟩
  · have := (((L (c - m - 1) (-2)).mul (L (c - m) (-2))).div
      ((L (2 * c - 3) (-4)).mul (L (2 * c - 1) (-4))) (by norm_num)).const_mul (-γ2)
    rw [show -γ2 * (-2 * -2 / (-4 * -4)) = -γ2 / 4 by ring] at this
    refine this.congr fun p => ?_
    have h1 := hd p (-3) (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) - 3) (by push_cast; ring)
    have h2 := hd p (-1) (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) - 1) (by push_cast; ring)
    have : (p : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalRecurrenceA, Pi.div_apply, hc]
    push_cast
    field_simp [h1, h2]
    ring
  · have := (((L (c + m + 1) (-2)).mul (L (c + m + 2) (-2))).div
      ((L (2 * c + 3) (-4)).mul (L (2 * c + 5) (-4))) (by norm_num)).const_mul (-γ2)
    rw [show -γ2 * (-2 * -2 / (-4 * -4)) = -γ2 / 4 by ring] at this
    refine this.congr fun p => ?_
    have h1 := hd p 3 (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) + 3) (by push_cast; ring)
    have h2 := hd p 5 (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) + 5) (by push_cast; ring)
    have : (p : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalRecurrenceC, Pi.div_apply, hc]
    push_cast
    field_simp [h1, h2]
    ring
  · have P := (L c (-2)).mul (L (c + 1) (-2))
    have I0 := hinv.mul hinv
    have T := (P.add (I0.const_mul ((m : ℝ) ^ 2 - 1))).div
      ((L (2 * c - 1) (-4)).mul (L (2 * c + 3) (-4))) (by norm_num)
    have := (P.sub ((T.const_mul (2 * γ2)).mul I0)).sub (I0.const_mul lam)
    rw [show -2 * -2 - 2 * γ2 * ((-2 * -2 + ((m : ℝ) ^ 2 - 1) * (0 * 0)) / (-4 * -4)) * (0 * 0) -
      lam * (0 * 0) = 4 by ring] at this
    refine this.congr fun p => ?_
    have h1 := hd p (-1) (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) - 1) (by push_cast; ring)
    have h2 := hd p 3 (by decide) (2 * (n : ℝ) + 4 * (-(N : ℝ) - 2 - p) + 3) (by push_cast; ring)
    have : (p : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalRecurrenceB, Pi.div_apply, hc]
    push_cast
    field_simp [h1, h2]
    ring

/-- A recessive solution of `A_p u_{p+2} + D_p u_{p+1} + C_p u_p = 0` (`A_p, C_p ≠ 0`) when the
rescaled coefficients satisfy `D_p/(A_p (p+2)²) → -L` (`L ≠ 0`) and
`C_p/(A_p (p+1)²(p+2)²) → 0`: a nonzero solution `u` with `u_p/h_p → 0` for every solution `h`
not proportional to it. The substitution `u_p = (p!)² v_p` gives a recurrence with limiting
characteristic roots `0` and `L` (Poincaré–Perron, `exists_fundamental_pair_of_recurrence`). -/
theorem exists_recessive_of_rescaled {A D C : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hA : ∀ p, A p ≠ 0) (hC : ∀ p, C p ≠ 0)
    (ha : Tendsto (fun p : ℕ => D p / (A p * ((p : ℝ) + 2) ^ 2)) atTop (𝓝 (-L)))
    (hb : Tendsto (fun p : ℕ => C p / (A p * (((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 2) ^ 2)))
      atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, (∀ p, A p * u (p + 2) + D p * u (p + 1) + C p * u p = 0) ∧
      (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧ (∀ᶠ p in atTop, u p ≠ 0) ∧
      Tendsto (fun p : ℕ => C p / (A p * ((p : ℝ) + 2) ^ 2) * (u p / u (p + 1))) atTop (𝓝 L) ∧
      (∀ h : ℕ → ℝ, (∀ p, A p * h (p + 2) + D p * h (p + 1) + C p * h p = 0) →
        Tendsto (fun p => h p / u p) atTop (𝓝 0) → ∃ c : ℝ, ∀ p, h p = c * u p) ∧
      ∀ h : ℕ → ℝ, (∀ p, A p * h (p + 2) + D p * h (p + 1) + C p * h p = 0) →
        (¬ ∃ c : ℝ, ∀ p, h p = c * u p) → Tendsto (fun p => u p / h p) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun p => D p / (A p * ((p : ℝ) + 2) ^ 2)
  set b : ℕ → ℝ := fun p => C p / (A p * (((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 2) ^ 2))
  have hρ : ‖(0 : ℝ)‖ < ‖L‖ := by simpa using hL
  have ha' : Tendsto a atTop (𝓝 (-(0 + L))) := by simpa using ha
  have hb' : Tendsto b atTop (𝓝 (0 * L)) := by simpa using hb
  have hb0 : ∀ p, b p ≠ 0 := fun p => div_ne_zero (hC p) (mul_ne_zero (hA p) (by positivity))
  obtain ⟨mm, d, hm, hd, hind, hev, hmr, -, hmd⟩ :=
    exists_fundamental_pair_of_recurrence hρ ha' hb' hb0
  set F : ℕ → ℝ := fun p => ((p.factorial : ℝ)) ^ 2
  have hF : ∀ p, F p ≠ 0 := fun p => by positivity
  have hFs : ∀ p, F (p + 1) = ((p : ℝ) + 1) ^ 2 * F p := fun p => by
    simp only [F, Nat.factorial_succ]; push_cast; ring
  -- the scaled recurrence is equivalent
  have equiv : ∀ (x : ℕ → ℝ) (p : ℕ),
      A p * (F (p + 2) * x (p + 2)) + D p * (F (p + 1) * x (p + 1)) + C p * (F p * x p) =
        A p * F (p + 2) * (x (p + 2) + a p * x (p + 1) + b p * x p) := by
    intro x p
    have h2 : F (p + 2) = ((p : ℝ) + 2) ^ 2 * (((p : ℝ) + 1) ^ 2 * F p) := by
      rw [hFs (p + 1), hFs p]; push_cast; ring
    rw [h2, hFs p]
    simp only [a, b]
    field_simp [hA p, hF p]
  -- every solution is a combination of `d` and `mm`
  have hdec : ∀ h : ℕ → ℝ, (∀ p, A p * h (p + 2) + D p * h (p + 1) + C p * h p = 0) →
      ∃ α β : ℝ, ∀ p, h p = F p * (α * d p + β * mm p) := by
    intro h hh
    set H : ℕ → ℝ := fun p => h p / F p
    have hH : ∀ p, H (p + 2) + a p * H (p + 1) + b p * H p = 0 := by
      intro p
      have := equiv H p
      simp only [H, mul_div_cancel₀ _ (hF _)] at this
      rw [hh p] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (mul_ne_zero (hA p) (hF _))
    set W := mm 0 * d 1 - mm 1 * d 0
    set α := (mm 0 * H 1 - mm 1 * H 0) / W
    set β := (H 0 * d 1 - H 1 * d 0) / W
    have key : ∀ p, H p = α * d p + β * mm p := by
      intro p
      induction p using Nat.twoStepInduction with
      | zero => simp only [α, β]; field_simp; ring
      | one => simp only [α, β]; field_simp; ring
      | more p ih ih' =>
        have e1 := hH p; have e2 := hd p; have e3 := hm p
        rw [ih, ih'] at e1
        linear_combination e1 - α * e2 - β * e3
    refine ⟨α, β, fun p => ?_⟩
    rw [← key p]
    simp only [H]
    field_simp [hF p]
  have hdm : Tendsto (fun p => ‖d p / mm p‖) atTop atTop := by
    have h0 : Tendsto (fun p => ‖mm p / d p‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hmd.norm, ?_⟩
      filter_upwards [hev] with p hp
      exact norm_pos_iff.2 (div_ne_zero hp.1 hp.2)
    refine (tendsto_inv_nhdsGT_zero.comp h0).congr fun p => ?_
    simp [norm_div]
  refine ⟨fun p => F p * mm p, fun p => by rw [equiv, hm, mul_zero], ?_,
    hev.mono fun p hp => mul_ne_zero (hF p) hp.1, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    apply hind
    have h0 : mm 0 = 0 := by simpa [F] using h.1
    have h1 : mm 1 = 0 := by simpa [F] using h.2
    rw [h0, h1]; ring
  · have h1 := (hmr.comp (tendsto_add_atTop_nat 1)).neg.sub ha
    rw [neg_zero, zero_sub, neg_neg] at h1
    refine h1.congr' ?_
    filter_upwards [hev, (tendsto_add_atTop_nat 1).eventually hev] with p hp hp1
    have e := hm p
    simp only [Function.comp_apply]
    rw [hFs p]
    simp only [a, b] at e ⊢
    field_simp [hp.1, hp1.1, hA p, hF p] at e ⊢
    linear_combination -e
  · intro h hh hlim
    obtain ⟨α, β, hαβ⟩ := hdec h hh
    by_cases hα : α = 0
    · exact ⟨β, fun p => by rw [hαβ p, hα]; ring⟩
    exfalso
    have hq : Tendsto (fun p => (h p / (F p * mm p) - β) / α) atTop (𝓝 ((0 - β) / α)) :=
      (hlim.sub_const β).div_const α
    refine not_tendsto_atTop_of_tendsto_nhds hq.norm (hdm.congr' ?_)
    filter_upwards [hev] with p hp
    rw [hαβ p]
    congr 1
    field_simp [hF p, hp.1, hα]
    ring
  · intro h hh hnp
    obtain ⟨α, β, hαβ⟩ := hdec h hh
    have hα : α ≠ 0 := by
      intro h0
      exact hnp ⟨β, fun p => by rw [hαβ p, h0]; ring⟩
    have hlim : Tendsto (fun p => (mm p / d p) / (α + β * (mm p / d p))) atTop (𝓝 0) := by
      have := hmd.div (tendsto_const_nhds.add (hmd.const_mul β)) (by simpa using hα)
      rw [mul_zero, add_zero, zero_div] at this
      exact this
    refine hlim.congr' ?_
    filter_upwards [hev] with p hp
    rw [hαβ p]
    by_cases hz : α * d p + β * mm p = 0
    · have : α + β * (mm p / d p) = 0 := by
        field_simp [hp.2]; linear_combination hz
      rw [this, hz]; simp
    · field_simp [hp.2, hF p, hz]

/-- For `γ² ≠ 0` the recurrence 30.8.4, written at `k = -N - 2 - p` for `u_p = f(-N-1-p)`, has
a nonzero recessive solution: eventually nonzero, with `|u_p/u_{p+1}| → ∞`, unique up to a factor
among the solutions `h` with `h_p/u_p → 0`, and with `u_p/h_p → 0` for every solution `h` not
proportional to it. -/
theorem exists_spheroidalRecessive_nat (n m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) :
    ∃ u : ℕ → ℝ, (∀ p : ℕ,
        spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * u (p + 2) +
          (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) -
            spheroidalEigenvalue n m γ2) * u (p + 1) +
          spheroidalRecurrenceC n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * u p = 0) ∧
      (u 0 ≠ 0 ∨ u 1 ≠ 0) ∧ (∀ᶠ p in atTop, u p ≠ 0) ∧
      Tendsto (fun p => ‖u p / u (p + 1)‖) atTop atTop ∧
      (∀ h : ℕ → ℝ, (∀ p : ℕ,
          spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * h (p + 2) +
            (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) -
              spheroidalEigenvalue n m γ2) * h (p + 1) +
            spheroidalRecurrenceC n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * h p = 0) →
        Tendsto (fun p => h p / u p) atTop (𝓝 0) → ∃ c : ℝ, ∀ p, h p = c * u p) ∧
      ∀ h : ℕ → ℝ, (∀ p : ℕ,
          spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * h (p + 2) +
            (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) -
              spheroidalEigenvalue n m γ2) * h (p + 1) +
            spheroidalRecurrenceC n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p) * h p = 0) →
        (¬ ∃ c : ℝ, ∀ p, h p = c * u p) → Tendsto (fun p => u p / h p) atTop (𝓝 0) := by
  set N : ℕ := (n + m) / 2
  set lam := spheroidalEigenvalue n m γ2
  set A : ℕ → ℝ := fun p => spheroidalRecurrenceA n m γ2 (-(N : ℤ) - 2 - p)
  set D : ℕ → ℝ := fun p => spheroidalRecurrenceB n m γ2 (-(N : ℤ) - 2 - p) - lam
  set C : ℕ → ℝ := fun p => spheroidalRecurrenceC n m γ2 (-(N : ℤ) - 2 - p)
  have hz : ∀ (x : ℝ) (z : ℤ), z ≠ 0 → x = z → x ≠ 0 := fun x z hz hx => by
    rw [hx]; exact_mod_cast hz
  have hA : ∀ p, A p ≠ 0 := fun p => by
    simp only [A, spheroidalRecurrenceA]
    push_cast
    refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 hγ) (mul_ne_zero ?_ ?_)) (mul_ne_zero ?_ ?_)
    · exact hz _ ((n : ℤ) - m + 2 * (-(N : ℤ) - 2 - p) - 1) (by omega) (by push_cast; ring)
    · exact hz _ ((n : ℤ) - m + 2 * (-(N : ℤ) - 2 - p)) (by omega) (by push_cast; ring)
    · exact hz _ (2 * (n : ℤ) + 4 * (-(N : ℤ) - 2 - p) - 3) (by omega) (by push_cast; ring)
    · exact hz _ (2 * (n : ℤ) + 4 * (-(N : ℤ) - 2 - p) - 1) (by omega) (by push_cast; ring)
  have hC : ∀ p, C p ≠ 0 := fun p => by
    simp only [C, spheroidalRecurrenceC]
    push_cast
    refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 hγ) (mul_ne_zero ?_ ?_)) (mul_ne_zero ?_ ?_)
    · exact hz _ ((n : ℤ) + m + 2 * (-(N : ℤ) - 2 - p) + 1) (by omega) (by push_cast; ring)
    · exact hz _ ((n : ℤ) + m + 2 * (-(N : ℤ) - 2 - p) + 2) (by omega) (by push_cast; ring)
    · exact hz _ (2 * (n : ℤ) + 4 * (-(N : ℤ) - 2 - p) + 3) (by omega) (by push_cast; ring)
    · exact hz _ (2 * (n : ℤ) + 4 * (-(N : ℤ) - 2 - p) + 5) (by omega) (by push_cast; ring)
  obtain ⟨hAl, hCl, hDl⟩ := tendsto_spheroidalRecurrence_neg n m γ2 lam N
  have hq : -γ2 / 4 ≠ 0 := by simpa using hγ
  have ha : Tendsto (fun p : ℕ => D p / (A p * ((p : ℝ) + 2) ^ 2)) atTop (𝓝 (-(16 / γ2))) := by
    have := hDl.div hAl hq
    rw [show (4 : ℝ) / (-γ2 / 4) = -(16 / γ2) by field_simp; norm_num] at this
    refine this.congr fun p => ?_
    simp only [D, A, Pi.div_apply]
    rw [div_div, mul_comm (((p : ℝ) + 2) ^ 2)]
  have hinv : Tendsto (fun p : ℕ => ((((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 2) ^ 2))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ => ((p : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h2 : Tendsto (fun p : ℕ => ((p : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have := (h1.mul h2).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at this
    refine this.congr fun p => ?_
    rw [mul_pow, inv_pow, inv_pow, mul_inv]
  have hb : Tendsto (fun p : ℕ => C p / (A p * (((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 2) ^ 2)))
      atTop (𝓝 0) := by
    have := (hCl.div hAl hq).mul hinv
    rw [mul_zero] at this
    refine this.congr fun p => ?_
    simp only [Pi.div_apply, C, A]
    rw [← div_eq_mul_inv, div_div]
  obtain ⟨u, hu, hu0, hev, hX, huniq, hrec⟩ :=
    exists_recessive_of_rescaled (L := 16 / γ2) (by positivity) hA hC ha hb
  refine ⟨u, hu, hu0, hev, ?_, huniq, hrec⟩
  have hCA : Tendsto (fun p => A p / C p) atTop (𝓝 1) := by
    have := hAl.div hCl hq
    rwa [div_self hq] at this
  have hsq : Tendsto (fun p : ℕ => ((p : ℝ) + 2) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hpos : (0 : ℝ) < ‖16 / γ2 * 1‖ := by simpa using hγ
  refine (Tendsto.pos_mul_atTop hpos (hX.mul hCA).norm hsq).congr fun p => ?_
  have h2 : (p : ℝ) + 2 ≠ 0 := by positivity
  conv_rhs => rw [show u p / u (p + 1) = C p / (A p * ((p : ℝ) + 2) ^ 2) * (u p / u (p + 1)) *
    (A p / C p) * ((p : ℝ) + 2) ^ 2 by field_simp [hA p, hC p]]
  rw [norm_mul _ (((p : ℝ) + 2) ^ 2), Real.norm_of_nonneg (sq_nonneg _)]

/-- For `γ² ≠ 0` the recurrence 30.8.4 has, as `k → -∞`, a nonzero recessive solution
supported on `k ≤ -N - 1` (Poincaré–Perron for the rescaled recurrence). -/
theorem exists_spheroidalRecessive (n m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) :
    ∃ g : ℤ → ℝ, (∀ k : ℤ, -(((n + m) / 2 : ℕ) : ℤ) ≤ k → g k = 0) ∧
      (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
        spheroidalRecurrenceA n m γ2 k * g (k - 1) +
          (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * g k +
            spheroidalRecurrenceC n m γ2 k * g (k + 1) = 0) ∧
      (g (-(((n + m) / 2 : ℕ) : ℤ) - 1) ≠ 0 ∨ g (-(((n + m) / 2 : ℕ) : ℤ) - 2) ≠ 0) ∧
      (∀ᶠ p : ℕ in atTop, g (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) ≠ 0) ∧
      Tendsto (fun p : ℕ => ‖g (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) /
        g (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p)‖) atTop atTop ∧
      (∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
          spheroidalRecurrenceA n m γ2 k * h (k - 1) +
            (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
              spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) →
        Tendsto (fun j : ℕ => h (-(j : ℤ)) / g (-(j : ℤ))) atTop (𝓝 0) →
        ∃ c : ℝ, ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 1 → h k = c * g k) ∧
      ∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
          spheroidalRecurrenceA n m γ2 k * h (k - 1) +
            (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
              spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) →
        (¬ ∃ c : ℝ, ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 1 → h k = c * g k) →
        Tendsto (fun j : ℕ => g (-(j : ℤ)) / h (-(j : ℤ))) atTop (𝓝 0) := by
  set N : ℕ := (n + m) / 2
  obtain ⟨u, hu, hu0, hev, hratio, huniq, hrec⟩ := exists_spheroidalRecessive_nat n m hγ
  set g : ℤ → ℝ := fun k => if k ≤ -(N : ℤ) - 1 then u (-(N : ℤ) - 1 - k).toNat else 0
  have hgu : ∀ p : ℕ, g (-(N : ℤ) - 1 - p) = u p := fun p => by
    simp only [g]
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  have hshift : ∀ (w : ℤ → ℝ) (k : ℤ), k ≤ -(N : ℤ) - 2 → ∃ p : ℕ,
      k = -(N : ℤ) - 2 - p ∧ w (k - 1) = w (-(N : ℤ) - 1 - ((p + 2 : ℕ) : ℤ)) ∧
        w k = w (-(N : ℤ) - 1 - ((p + 1 : ℕ) : ℤ)) ∧ w (k + 1) = w (-(N : ℤ) - 1 - p) := by
    intro w k hk
    refine ⟨(-(N : ℤ) - 2 - k).toNat, by omega, ?_, ?_, ?_⟩ <;> congr 1 <;> push_cast <;> omega
  have hconv : ∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(N : ℤ) - 2 →
      spheroidalRecurrenceA n m γ2 k * h (k - 1) +
        (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
          spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) → ∀ p : ℕ,
      spheroidalRecurrenceA n m γ2 (-(N : ℤ) - 2 - p) * h (-(N : ℤ) - 1 - ((p + 2 : ℕ) : ℤ)) +
        (spheroidalRecurrenceB n m γ2 (-(N : ℤ) - 2 - p) - spheroidalEigenvalue n m γ2) *
          h (-(N : ℤ) - 1 - ((p + 1 : ℕ) : ℤ)) +
        spheroidalRecurrenceC n m γ2 (-(N : ℤ) - 2 - p) * h (-(N : ℤ) - 1 - p) = 0 := by
    intro h hh p
    obtain ⟨q, hq, e1, e2, e3⟩ := hshift h (-(N : ℤ) - 2 - p) (by omega)
    have hpq : q = p := by omega
    subst hpq
    have := hh _ (by omega : -(N : ℤ) - 2 - q ≤ -(N : ℤ) - 2)
    rw [e1, e2, e3] at this
    exact this
  have hgu' : ∀ p : ℕ, g (-(N : ℤ) - 2 - p) = u (p + 1) := fun p => by
    rw [← hgu (p + 1)]; congr 1; push_cast; ring
  have hj : ∀ (w : ℤ → ℝ) (p : ℕ), w (-(((p + (N + 1) : ℕ)) : ℤ)) = w (-(N : ℤ) - 1 - p) :=
    fun w p => by congr 1; push_cast; ring
  refine ⟨g, fun k hk => ite_eq_right (by omega), fun k hk => ?_, ?_, ?_, ?_,
    fun h hh hlim => ?_, fun h hh hnp => ?_⟩
  · obtain ⟨p, rfl, e1, e2, e3⟩ := hshift g k hk
    rw [e1, e2, e3, hgu, hgu, hgu]
    exact hu p
  · have e1 := hgu 0
    have e2 := hgu 1
    push_cast at e1 e2
    rw [sub_zero] at e1
    rw [show -(N : ℤ) - 2 = -(N : ℤ) - 1 - 1 by ring, e1, e2]
    exact hu0
  · exact hev.mono fun p hp => by rwa [hgu]
  · exact hratio.congr fun p => by rw [hgu, hgu']
  · obtain ⟨c, hc⟩ := huniq _ (hconv h hh) (by
      rw [← tendsto_add_atTop_iff_nat (N + 1)] at hlim
      exact hlim.congr fun p => by rw [hj h, hj g, hgu])
    refine ⟨c, fun k hk => ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = -(N : ℤ) - 1 - p := ⟨(-(N : ℤ) - 1 - k).toNat, by omega⟩
    rw [hgu]
    exact hc p
  · have hnp' : ¬ ∃ c : ℝ, ∀ p : ℕ, h (-(N : ℤ) - 1 - p) = c * u p := by
      rintro ⟨c, hc⟩
      refine hnp ⟨c, fun k hk => ?_⟩
      obtain ⟨p, rfl⟩ : ∃ p : ℕ, k = -(N : ℤ) - 1 - p := ⟨(-(N : ℤ) - 1 - k).toNat, by omega⟩
      rw [hgu]
      exact hc p
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    exact (hrec _ (hconv h hh) hnp').congr fun p => by rw [hj g, hj h, hgu]

/-- Every nonzero recessive solution of 30.8.4 on `k ≤ -N - 2` (`γ² ≠ 0`) is eventually nonzero
as `k → -∞` and satisfies `|f(k)/f(k-1)| → ∞`. -/
theorem spheroidalRecessive_ratio (n m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) (g' : ℤ → ℝ)
    (hrec' : ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
      spheroidalRecurrenceA n m γ2 k * g' (k - 1) +
        (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * g' k +
          spheroidalRecurrenceC n m γ2 k * g' (k + 1) = 0)
    (hres' : ∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
        spheroidalRecurrenceA n m γ2 k * h (k - 1) +
          (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
            spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) →
      (¬ ∃ c : ℝ, ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 1 → h k = c * g' k) →
      Tendsto (fun j : ℕ => g' (-(j : ℤ)) / h (-(j : ℤ))) atTop (𝓝 0))
    (hne' : g' (-(((n + m) / 2 : ℕ) : ℤ) - 1) ≠ 0 ∨ g' (-(((n + m) / 2 : ℕ) : ℤ) - 2) ≠ 0) :
    (∀ᶠ p : ℕ in atTop, g' (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) ≠ 0) ∧
      Tendsto (fun p : ℕ => ‖g' (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) /
        g' (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p)‖) atTop atTop := by
  set N : ℕ := (n + m) / 2
  obtain ⟨g, -, hrec, hne, hev, hratio, huniq, -⟩ := exists_spheroidalRecessive n m hγ
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ k : ℤ, k ≤ -(N : ℤ) - 1 → g' k = c * g k := by
    by_cases hp : ∃ c : ℝ, ∀ k : ℤ, k ≤ -(N : ℤ) - 1 → g k = c * g' k
    · obtain ⟨c, hc⟩ := hp
      have hc0 : c ≠ 0 := by
        rintro rfl
        rcases hne with h | h
        · exact h (by rw [hc _ le_rfl, zero_mul])
        · exact h (by rw [hc _ (by omega), zero_mul])
      exact ⟨c⁻¹, inv_ne_zero hc0, fun k hk => by rw [hc k hk, inv_mul_cancel_left₀ hc0]⟩
    · obtain ⟨c, hc⟩ := huniq g' hrec' (hres' g hrec hp)
      refine ⟨c, ?_, hc⟩
      rintro rfl
      rcases hne' with h | h
      · exact h (by rw [hc _ le_rfl, zero_mul])
      · exact h (by rw [hc _ (by omega), zero_mul])
  refine ⟨hev.mono fun p hp => ?_, hratio.congr fun p => ?_⟩
  · rw [hc _ (by omega)]
    exact mul_ne_zero hc0 hp
  · rw [hc _ (by omega), hc _ (by omega), mul_div_mul_left _ _ hc0]

/-- **Existence of the recessive coefficients** (DLMF §30.8(ii)) under the hypothesis that
`λ^m_n(γ²)` is not an eigenvalue of the reflected block `k ≤ -N - 1` of 30.8.4: no recessive
solution of 30.8.4 on `k ≤ -N - 2` also satisfies the edge equation at `k = -N - 1` (where
`C_{-N-1} = 0`) unless it vanishes. If `C' a^m_{n,-N} = 0` the zero sequence works; otherwise
the recessive solution of `exists_spheroidalRecessive` is scaled to satisfy 30.8.10. -/
theorem exists_isSpheroidalCoeffPrime_of_edge (n m : ℕ) (γ2 : ℝ)
    (hedge : ∀ g : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
        spheroidalRecurrenceA n m γ2 k * g (k - 1) +
          (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * g k +
            spheroidalRecurrenceC n m γ2 k * g (k + 1) = 0) →
      spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) *
          g (-(((n + m) / 2 : ℕ) : ℤ) - 2) +
        (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) -
          spheroidalEigenvalue n m γ2) * g (-(((n + m) / 2 : ℕ) : ℤ) - 1) = 0 →
      (∀ h : ℤ → ℝ, (∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
          spheroidalRecurrenceA n m γ2 k * h (k - 1) +
            (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * h k +
              spheroidalRecurrenceC n m γ2 k * h (k + 1) = 0) →
        (¬ ∃ c : ℝ, ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 1 → h k = c * g k) →
        Tendsto (fun j : ℕ => g (-(j : ℤ)) / h (-(j : ℤ))) atTop (𝓝 0)) →
      g (-(((n + m) / 2 : ℕ) : ℤ) - 1) = 0 ∧ g (-(((n + m) / 2 : ℕ) : ℤ) - 2) = 0) :
    ∃ f, IsSpheroidalCoeffPrime n m γ2 f := by
  set N : ℕ := (n + m) / 2
  by_cases h0 : spheroidalCPrime n m γ2 * spheroidalCoeff n m γ2 (-(N : ℤ)) = 0
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun _ _ => by simp,
      by simp only [mul_zero, zero_add]; exact h0,
      fun _ _ _ => by simp⟩
  have hγ : γ2 ≠ 0 := by rintro rfl; simp [spheroidalCPrime] at h0
  obtain ⟨g, hsup, hrec, hne, -, -, -, hres⟩ := exists_spheroidalRecessive n m hγ
  set S := spheroidalRecurrenceA n m γ2 (-(N : ℤ) - 1) * g (-(N : ℤ) - 2) +
    (spheroidalRecurrenceB n m γ2 (-(N : ℤ) - 1) - spheroidalEigenvalue n m γ2) *
      g (-(N : ℤ) - 1)
  have hS : S ≠ 0 := fun hS => by
    obtain ⟨h1, h2⟩ := hedge g hrec hS hres
    exact hne.elim (· h1) (· h2)
  set c := -(spheroidalCPrime n m γ2 * spheroidalCoeff n m γ2 (-(N : ℤ))) / S
  have hcS : c * S = -(spheroidalCPrime n m γ2 * spheroidalCoeff n m γ2 (-(N : ℤ))) :=
    div_mul_cancel₀ _ hS
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) hS
  refine ⟨fun k => c * g k, fun k hk => by rw [hsup k hk, mul_zero],
    fun k hk => by linear_combination c * hrec k hk, by linear_combination hcS,
    fun h hh hnp => ?_⟩
  have hnp' : ¬ ∃ c' : ℝ, ∀ k : ℤ, k ≤ -(N : ℤ) - 1 → h k = c' * g k := by
    rintro ⟨c', hc'⟩
    exact hnp ⟨c' / c, fun k hk => by rw [hc' k hk]; field_simp⟩
  have := (hres h hh hnp').const_mul c
  rw [mul_zero] at this
  exact this.congr fun j => mul_div_assoc _ _ _ |>.symm

/-- Identification of the coefficients of 30.8.4 at `k = -N - 1 - i` with those of 30.3.7 at
`j = p₀ + 2i` (`ν = n + 2k = -(m + j) - 1`, `p₀ = (n + m + 1) mod 2`). -/
theorem spheroidalRecurrence_neg_eq_legendre (n m : ℕ) (γ2 : ℝ) (i : ℕ) :
    spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1 - i) =
        -spheroidalLegendreAlpha m γ2 ((n + m + 1) % 2 + 2 * i) ∧
      spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1 - i) =
        spheroidalLegendreBeta m γ2 ((n + m + 1) % 2 + 2 * i) ∧
      spheroidalRecurrenceC n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1 - i) =
        -spheroidalLegendreGamma m γ2 ((n + m + 1) % 2 + 2 * i) := by
  set N : ℕ := (n + m) / 2
  set P : ℕ := (n + m + 1) % 2
  have hP : (n : ℝ) = 2 * N + 1 - m - P := by
    have : n + m + P = 2 * N + 1 := by omega
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    push_cast at this
    linarith
  simp only [spheroidalRecurrenceA, spheroidalRecurrenceB, spheroidalRecurrenceC,
    spheroidalLegendreAlpha, spheroidalLegendreBeta, spheroidalLegendreGamma]
  push_cast
  rw [hP]
  refine ⟨?_, ?_, ?_⟩
  · ring
  · congr 1
    · ring
    · congr 1 <;> ring
  · ring

/-- The value `λ^m_n(γ²)` is not an eigenvalue of the reflected block `k ≤ -N - 1` of 30.8.4: a
solution of 30.8.4 on `k ≤ -N - 2` that satisfies the edge equation at `k = -N - 1`, is
eventually nonzero and has `|f(k)/f(k-1)| → ∞` as `k → -∞` vanishes at `k = -N - 1`. Under
`ν ↦ -ν - 1` the block is 30.3.7 for `j = p₀ + 2i`, `p₀ = (n + m + 1) mod 2`; Pincherle's
criterion gives the continued-fraction equation 30.3.5 at `p = p₀`, so `λ^m_n(γ²) = λ^m_{n'}(γ²)`
with `n' - m ≡ p₀ ≢ n - m (mod 2)` by `spheroidal_eigenvalue_of_cf`, contradicting 30.3.1. -/
theorem spheroidal_edge_eq_zero {n m : ℕ} (hmn : m ≤ n) {γ2 : ℝ} (hγ : γ2 ≠ 0) (g : ℤ → ℝ)
    (hrec : ∀ k : ℤ, k ≤ -(((n + m) / 2 : ℕ) : ℤ) - 2 →
      spheroidalRecurrenceA n m γ2 k * g (k - 1) +
        (spheroidalRecurrenceB n m γ2 k - spheroidalEigenvalue n m γ2) * g k +
          spheroidalRecurrenceC n m γ2 k * g (k + 1) = 0)
    (hedge : spheroidalRecurrenceA n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) *
        g (-(((n + m) / 2 : ℕ) : ℤ) - 2) +
      (spheroidalRecurrenceB n m γ2 (-(((n + m) / 2 : ℕ) : ℤ) - 1) -
        spheroidalEigenvalue n m γ2) * g (-(((n + m) / 2 : ℕ) : ℤ) - 1) = 0)
    (hev : ∀ᶠ p : ℕ in atTop, g (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) ≠ 0)
    (hratio : Tendsto (fun p : ℕ => ‖g (-(((n + m) / 2 : ℕ) : ℤ) - 1 - p) /
      g (-(((n + m) / 2 : ℕ) : ℤ) - 2 - p)‖) atTop atTop) :
    g (-(((n + m) / 2 : ℕ) : ℤ) - 1) = 0 := by
  set N : ℕ := (n + m) / 2
  set P : ℕ := (n + m + 1) % 2
  set lam := spheroidalEigenvalue n m γ2
  set α := spheroidalLegendreAlpha m γ2
  set β := spheroidalLegendreBeta m γ2
  set ga := spheroidalLegendreGamma m γ2
  by_contra h0
  set G : ℕ → ℝ := fun i => g (-(N : ℤ) - 1 - i)
  have hid := spheroidalRecurrence_neg_eq_legendre n m γ2
  have hα : ∀ j, α j ≠ 0 := fun j =>
    div_ne_zero (mul_ne_zero hγ (by positivity)) (by positivity)
  have hga : ∀ j, 2 ≤ j → ga j ≠ 0 := fun j hj => by
    have h1 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    refine div_ne_zero (mul_ne_zero hγ (mul_ne_zero ?_ ?_)) (mul_ne_zero ?_ ?_) <;>
      · have : (0 : ℝ) ≤ m := m.cast_nonneg
        intro h; linarith
  -- the recurrence and the edge equation in Legendre form
  have hG : ∀ i, ga (P + 2 * (i + 1)) * G i =
      (β (P + 2 * (i + 1)) - lam) * G (i + 1) - α (P + 2 * (i + 1)) * G (i + 2) := by
    intro i
    have h := hrec (-(N : ℤ) - 1 - ((i + 1 : ℕ) : ℤ)) (by push_cast; omega)
    obtain ⟨hA, hB, hC⟩ := hid (i + 1)
    rw [hA, hB, hC] at h
    have e1 : -(N : ℤ) - 1 - ((i + 1 : ℕ) : ℤ) - 1 = -(N : ℤ) - 1 - ((i + 2 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : -(N : ℤ) - 1 - ((i + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) - 1 - (i : ℤ) := by
      push_cast; ring
    rw [e1, e2] at h
    simp only [G]
    linear_combination -h
  have hE : α P * G 1 = (β P - lam) * G 0 := by
    obtain ⟨hA, hB, -⟩ := hid 0
    simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero] at hA hB
    rw [hA, hB] at hedge
    have e : -(N : ℤ) - 2 = -(N : ℤ) - 1 - ((1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hedge
    simp only [G, Nat.cast_zero, sub_zero]
    linear_combination -hedge
  have hG0 : G 0 ≠ 0 := by simpa [G] using h0
  set d : ℕ → ℝ := fun J => (-1) ^ ((J - P) / 2) * G ((J - P) / 2)
  have hd : ∀ i, d (P + 2 * i) = (-1) ^ i * G i := fun i => by
    simp only [d, show (P + 2 * i - P) / 2 = i by omega]
  have e1 : ∀ i, P + 2 * i + 2 = P + 2 * (i + 1) := fun i => by ring
  have e2 : ∀ i, P + 2 * i + 4 = P + 2 * (i + 2) := fun i => by ring
  obtain ⟨hAl, hCl, -⟩ := tendsto_spheroidalRecurrence_neg n m γ2 lam N
  have hq0 : -γ2 / 4 ≠ 0 := by simpa using hγ
  have hq : Tendsto (fun k : ℕ => ga (P + 2 * (k + 1)) / α (P + 2 * (k + 1))) atTop (𝓝 1) := by
    have := hCl.div hAl hq0
    rw [div_self hq0] at this
    refine this.congr fun k => ?_
    obtain ⟨hA, -, hC⟩ := hid (k + 1)
    have e : -(N : ℤ) - 1 - ((k + 1 : ℕ) : ℤ) = -(N : ℤ) - 2 - k := by push_cast; ring
    rw [e] at hA hC
    simp only [Pi.div_apply]
    rw [hA, hC, neg_div_neg_eq]
  have hGr : Tendsto (fun k => ‖G k / G (k + 1)‖) atTop atTop := hratio.congr fun k => by
    simp only [G]
    rw [show -(N : ℤ) - 1 - ((k + 1 : ℕ) : ℤ) = -(N : ℤ) - 2 - k by push_cast; ring]
  have hq' := hq.norm
  rw [norm_one] at hq'
  have hprod := (hGr.atTop_mul_atTop₀ (hGr.comp (tendsto_add_atTop_nat 1))).atTop_mul_pos
    one_pos hq'
  have hcf := hasContinuedFraction_of_minimal (α := α) (β := β) (γ := ga) (lam := lam) (d := d)
    (p := P) (fun i => ?_) hα hga (by rw [← add_zero P, ← mul_zero 2, hd]; simpa using hG0)
    (hev.mono fun i hi => by rw [hd]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hi) ?_
  rotate_left
  · rw [e1, e2, hd, hd, hd, pow_succ, pow_succ]
    linear_combination (-1 : ℝ) ^ i * hG i
  · refine hprod.congr' ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hev] with k h1
    have h1' : G (k + 1) ≠ 0 := h1
    have := hα (P + 2 * (k + 1))
    rw [e1, e2, hd, hd, pow_add]
    simp only [Function.comp_apply, Real.norm_eq_abs, ← abs_mul]
    congr 1
    field_simp
  have hval : ((-(α P * d (P + 2) / d P) : ℝ) : ℂ) = ((β P - lam : ℝ) : ℂ) := by
    have h2 := hd 1
    have h0' := hd 0
    simp only [pow_one, pow_zero, one_mul, mul_zero, add_zero, mul_one] at h2 h0'
    rw [h2, h0']
    congr 1
    field_simp
    linear_combination hE
  rw [hval] at hcf
  have hP2 : P / 2 = 0 := by omega
  obtain ⟨j, hj⟩ := spheroidal_eigenvalue_of_cf (m := m) (γ2 := γ2) true P lam _
    (by rw [hP2, DLMF.Core.continuedFractionContinuants_zero]; exact one_ne_zero) hcf
    (by rw [hP2, DLMF.Core.continuedFractionTail, DLMF.Core.continuedFractionContinuants_zero]
        simp only [zero_div, sub_zero]
        rfl)
  have hPm : P % 2 = P := by omega
  rw [hPm] at hj
  rcases lt_trichotomy n (m + P + 2 * j) with hlt | heq | hgt
  · exact (spheroidalEigenvalue_lt hmn hlt γ2).ne hj
  · omega
  · exact (spheroidalEigenvalue_lt (by omega) hgt γ2).ne' hj

/-- **Existence of the recessive coefficients** `a'^m_{n,k}(γ²)` (DLMF §30.8(ii)), for
`m ≤ n`: the statement of `exists_isSpheroidalCoeffPrime`, proved from
`exists_isSpheroidalCoeffPrime_of_edge`, `spheroidalRecessive_ratio` and
`spheroidal_edge_eq_zero`. -/
theorem exists_isSpheroidalCoeffPrime_of_cf {n m : ℕ} (hmn : m ≤ n) (γ2 : ℝ) :
    ∃ f, IsSpheroidalCoeffPrime n m γ2 f := by
  refine exists_isSpheroidalCoeffPrime_of_edge n m γ2 fun g hrec hedge hres => ?_
  set N : ℕ := (n + m) / 2
  set P : ℕ := (n + m + 1) % 2
  have hid := spheroidalRecurrence_neg_eq_legendre n m γ2
  obtain ⟨hA0, hB0, -⟩ := hid 0
  obtain ⟨hA1, hB1, hC1⟩ := hid 1
  simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero] at hA0 hB0
  have e1 : -(N : ℤ) - 1 - ((1 : ℕ) : ℤ) = -(N : ℤ) - 2 := by push_cast; ring
  rw [e1] at hA1 hB1 hC1
  have hr := hrec (-(N : ℤ) - 2) le_rfl
  rw [show -(N : ℤ) - 2 + 1 = -(N : ℤ) - 1 by ring] at hr
  by_cases hγ : γ2 = 0
  · -- `γ² = 0`: the recurrence is diagonal, `B_k - n(n+1) ≠ 0`
    subst hγ
    have hlam := spheroidalEigenvalue_zero hmn
    have hB : ∀ j : ℕ, spheroidalLegendreBeta m 0 (P + 2 * j) - spheroidalEigenvalue n m 0 ≠ 0 := by
      intro j
      rw [hlam]
      simp only [spheroidalLegendreBeta, mul_zero, zero_mul, zero_div, sub_zero]
      intro h
      have h2 : (((P + 2 * j + m : ℕ) : ℝ) - n) * (((P + 2 * j + m : ℕ) : ℝ) + n + 1) = 0 := by
        push_cast at h ⊢
        linear_combination h
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have : P + 2 * j + m = n := by exact_mod_cast sub_eq_zero.1 h3
        omega
      · have : (0 : ℝ) ≤ ((P + 2 * j + m : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
    have hA : ∀ k, spheroidalRecurrenceA n m 0 k = 0 := fun k => by simp [spheroidalRecurrenceA]
    have hC : ∀ k, spheroidalRecurrenceC n m 0 k = 0 := fun k => by simp [spheroidalRecurrenceC]
    rw [hA, hC, zero_mul, zero_mul, zero_add, add_zero, hB1] at hr
    rw [hA, zero_mul, zero_add, hB0] at hedge
    exact ⟨(mul_eq_zero.1 hedge).resolve_left (by simpa using hB 0),
      (mul_eq_zero.1 hr).resolve_left (hB 1)⟩
  · by_contra hne
    have hne' : g (-(N : ℤ) - 1) ≠ 0 ∨ g (-(N : ℤ) - 2) ≠ 0 := by tauto
    obtain ⟨hev, hratio⟩ := spheroidalRecessive_ratio n m hγ g hrec hres hne'
    have h1 := spheroidal_edge_eq_zero hmn hγ g hrec hedge hev hratio
    have hα : spheroidalLegendreAlpha m γ2 P ≠ 0 :=
      div_ne_zero (mul_ne_zero hγ (by positivity)) (by positivity)
    rw [h1, mul_zero, add_zero, hA0] at hedge
    exact hne ⟨h1, (mul_eq_zero.1 hedge).resolve_left (neg_ne_zero.2 hα)⟩

end DLMF.Spheroidal
