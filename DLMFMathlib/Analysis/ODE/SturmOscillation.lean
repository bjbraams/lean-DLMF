/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.SturmLiouville
import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMFMathlib.Analysis.ODE.SturmComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.LocallyConstant.Basic
public import DLMFMathlib.Analysis.ODE.SturmZeroCount

/-!
# Sturm's oscillation theorem

From the Sturm comparison theorem and the zero count of the basic solution in
`DLMFMathlib.Analysis.ODE.SturmZeroCount`, and the deformation argument of
`DLMFMathlib/Analysis/ODE/SturmDeformation.lean`, we
prove **Sturm's oscillation theorem** for the separated problems of
`DLMFMathlib/Analysis/ODE/SturmLiouville.lean` (`w'' = (V - h) w` on `[0, L]`, `V`
continuous and bounded, Dirichlet or Neumann conditions at each end): the eigenfunction of the
`k`-th eigenvalue has exactly `k` zeros in `(0, L)`. Every Dirichlet gap contains a Neumann
eigenvalue.

## Main results

* `ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio`,
  `encard_basicSolution_zeros_eq_encard_separatedSpectrum_inter_Iio`: Sturm's oscillation
  theorem for the basic solution.
* `encard_zeros_eq_encard_separatedSpectrum_inter_Iio_of_isSturmLiouvilleSolution`: the same
  for an arbitrary nonzero eigenfunction.
* `basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le`: the zero count in `(0, L]`
  equals the number of Dirichlet eigenvalues `≤ h`, for every `h`.
* `basicSolutionZeroCount_eq_ncard_neumann_eigenvalues`: the zero count at a Neumann
  eigenvalue.
* `separatedSpectrum_true_eq`, `separatedSpectrum_false_eq`: the Dirichlet and Neumann spectra
  at `L` as zero sets of the basic solution and its derivative.
* `neg_one_pow_mul_basicSolution_pos_of_mem_separatedSpectrum_false`,
  `neg_one_pow_mul_deriv_basicSolution_pos_of_mem_separatedSpectrum_true`: signs at `L` of the
  `k`-th eigenfunction.
-/

@[expose] public section

open Set Filter Topology

namespace ODE

variable {Q u u' v v' : ℝ → ℝ} {μ₁ μ₂ a b : ℝ}

section Osc

variable {V : ℝ → ℝ} {B L : ℝ} {odd0 : Bool}

/-- **Sturm oscillation, Dirichlet condition at `L`.** The number of zeros of `y(h, ·)` in
`(0, L]` equals the number of Dirichlet eigenvalues `≤ h`. -/
theorem basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (hfin : ∀ c, ({e | basicSolution V odd0 e L = 0} ∩ Iio c).Finite) (h : ℝ) :
    basicSolutionZeroCount V odd0 h L = ({e | basicSolution V odd0 e L = 0} ∩ Iic h).ncard := by
  set D := {e | basicSolution V odd0 e L = 0}
  set g : ℝ → ℤ := fun h => (basicSolutionZeroCount V odd0 h L : ℤ) - ((D ∩ Iic h).ncard : ℤ)
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro h₀
    obtain ⟨ε, hε, hiso⟩ := exists_isolated_of_inter_Iio_finite hfin h₀
    by_cases hD : h₀ ∈ D
    · obtain ⟨δ, hδ, hδL, hYδ, hev⟩ :=
          eventually_basicSolutionZeroCount_eq_near_zero_endpoint (odd0 := odd0) hV hB hL hD
      have hF := eventually_basicSolutionZeroCount_eq (odd0 := odd0) hV hB
          (by linarith : 0 < L - δ) hYδ
      have he0 := (hev.self_of_nhds).1
          (by rw [show basicSolution V odd0 h₀ L = 0 from hD, mul_zero])
      have hcD := ncard_inter_Iic_eq_ncard_inter_Iio_add_one hfin hD
      filter_upwards [hev, hF, Metric.ball_mem_nhds h₀ hε] with h hh hF' hball
      rw [Metric.mem_ball, Real.dist_eq] at hball
      rcases lt_trichotomy h h₀ with hlt | rfl | hgt
      · have h1 : basicSolutionZeroCount V odd0 h L ≤ basicSolutionZeroCount V odd0 h₀ L - 1 := by
          have := basicSolutionZeroCount_add_le_ncard_Ioo_of_lt (odd0 := odd0) hV hlt hL
          have := basicSolutionZeroCount_eq_ncard_Ioo_add_one hV hL hD
          omega
        have h2 : basicSolutionZeroCount V odd0 h (L - δ) ≤ basicSolutionZeroCount V odd0 h L :=
            basicSolutionZeroCount_mono hV h (by linarith)
        have hDl := inter_Iic_eq_inter_Iio_of_isolated_left hiso (h := h)
            ⟨by linarith [(abs_lt.1 hball).1], hlt⟩
        simp only [g]
        rw [hDl]
        omega
      · rfl
      · have h1 : basicSolutionZeroCount V odd0 h₀ L ≤ basicSolutionZeroCount V odd0 h L := by
          have := basicSolutionZeroCount_add_le_ncard_Ioo_of_lt (odd0 := odd0) hV hgt hL
          have := basicSolutionZeroCount_eq_ncard_Ioo (V := V) (odd0 := odd0) (h := h)
              (X := L) (fun h0 => by
            have := hiso h h0 hball; linarith)
          omega
        have h2 : basicSolutionZeroCount V odd0 h L ≤
            basicSolutionZeroCount V odd0 h (L - δ) + 1 := by
          by_cases hs : 0 ≤ deriv (basicSolution V odd0 h₀) L * basicSolution V odd0 h L
          · exact (hh.1 hs).le
          · exact (hh.2 (not_le.1 hs)).le.trans (Nat.le_succ _)
        have hDr := inter_Iic_eq_inter_Iic_of_isolated_right hiso (h := h)
            ⟨hgt.le, by linarith [(abs_lt.1 hball).2]⟩
        simp only [g]
        rw [hDr]
        omega
    · filter_upwards [eventually_basicSolutionZeroCount_eq (odd0 := odd0) hV hB hL hD,
          Metric.ball_mem_nhds h₀ hε]
        with h hF hball
      rw [Metric.mem_ball, Real.dist_eq] at hball
      have hDc : D ∩ Iic h = D ∩ Iic h₀ := by
        rcases lt_or_ge h h₀ with hlt | hge
        · rw [inter_Iic_eq_inter_Iio_of_isolated_left hiso ⟨by linarith [(abs_lt.1 hball).1], hlt⟩]
          ext t
          simp only [mem_inter_iff, mem_Iio, mem_Iic]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ =>
            ⟨h1, lt_of_le_of_ne h2 fun h' => hD (h' ▸ h1)⟩⟩
        · exact inter_Iic_eq_inter_Iic_of_isolated_right hiso
              ⟨hge, by linarith [(abs_lt.1 hball).2]⟩
      simp only [g]
      rw [hF, hDc]
  have hlow : g (-B - 1) = 0 := by
    have h1 : basicSolutionZeroCount V odd0 (-B - 1) L = 0 := by
      simp only [basicSolutionZeroCount]
      rw [Set.ncard_eq_zero (basicSolution_zeros_Ioc_finite hV _ 0 L)]
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hx h0
      have := basicSolution_mul_deriv_pos_of_lt_neg (odd0 := odd0) hV hB
          (by linarith : -B - 1 < -B) hx.1
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this
    have h2 : D ∩ Iic (-B - 1) = ∅ := by
      ext e
      simp only [mem_inter_iff, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro hD he
      have := basicSolution_mul_deriv_pos_of_lt_neg (odd0 := odd0) hV hB (by linarith : e < -B) hL
      rw [show basicSolution V odd0 e L = 0 from hD, zero_mul] at this
      exact lt_irrefl _ this
    simp only [g, h1, h2, Set.ncard_empty]; rfl
  have := hloc.apply_eq_of_preconnectedSpace h (-B - 1)
  rw [hlow] at this
  simp only [g] at this
  omega

/-- At a critical point of a basic solution the solution does not vanish. -/
theorem basicSolution_ne_zero_of_deriv_eq_zero (hV : Continuous V) {h X : ℝ}
    (h1 : deriv (basicSolution V odd0 h) X = 0) :
    basicSolution V odd0 h X ≠ 0 := fun h0 =>
        deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV h0 h1

/-- **A Neumann eigenvalue in each Dirichlet gap.** Below each Dirichlet eigenvalue `d` and
above all smaller ones there is an `h` with `y'(h, L) = 0`. -/
private lemma exists_neumann_eigenvalue_in_dirichlet_gap (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (hfin : ∀ c, ({e | basicSolution V odd0 e L = 0} ∩ Iio c).Finite) {d : ℝ}
    (hd : basicSolution V odd0 d L = 0) :
    ∃ e, deriv (basicSolution V odd0 e) L = 0 ∧ e < d ∧
      ∀ d', basicSolution V odd0 d' L = 0 → d' < d → d' < e := by
  set D := {e | basicSolution V odd0 e L = 0}
  set φ : ℝ → ℝ := fun h => basicSolution V odd0 h L * deriv (basicSolution V odd0 h) L
  have hφc : Continuous φ :=
    (continuous_basicSolution_param hV odd0 L).1.mul (continuous_basicSolution_param hV odd0 L).2
  have hdc := fun h =>
      basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le (odd0 := odd0) hV hB hL hfin h
  -- sign of the derivative near an eigenvalue
  have hder : ∀ m, m ∈ D → ∀ᶠ h in 𝓝 m,
      0 < deriv (basicSolution V odd0 m) L * deriv (basicSolution V odd0 h) L := fun m hm => by
    have hc : Continuous fun h => deriv (basicSolution V odd0 m) L *
        deriv (basicSolution V odd0 h) L :=
      continuous_const.mul (continuous_basicSolution_param hV odd0 L).2
    exact hc.continuousAt.eventually
        (lt_mem_nhds (mul_self_pos.2 (deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV hm)))
  -- Step A: just below `d`
  obtain ⟨h2, h2d, h2c, h2φ⟩ : ∃ h2, h2 < d ∧ (∀ d' ∈ D, d' < d → d' < h2) ∧ φ h2 < 0 := by
    obtain ⟨ε, hε, hiso⟩ := exists_isolated_of_inter_Iio_finite hfin d
    obtain ⟨δ, hδ, hδL, hYδ, hev⟩ :=
        eventually_basicSolutionZeroCount_eq_near_zero_endpoint (odd0 := odd0) hV hB hL hd
    have hF := eventually_basicSolutionZeroCount_eq (odd0 := odd0) hV hB
        (by linarith : 0 < L - δ) hYδ
    have he0 := (hev.self_of_nhds).1 (by rw [hd, mul_zero])
    have hall := ((hev.and (hF.and (hder d hd))).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT (show d - ε < d by linarith))
    obtain ⟨h, ⟨hb, hF', hs⟩, hh⟩ := hall.exists
    refine ⟨h, hh.2, fun d' hd' hlt => ?_, ?_⟩
    · by_contra hge
      have := hiso d' hd' (abs_lt.2 ⟨by linarith [hh.1], by linarith⟩)
      linarith
    · have hc1 := hdc h
      rw [inter_Iic_eq_inter_Iio_of_isolated_left hiso hh] at hc1
      have hc2 := hdc d
      rw [ncard_inter_Iic_eq_ncard_inter_Iio_add_one hfin hd] at hc2
      have hneg : deriv (basicSolution V odd0 d) L * basicSolution V odd0 h L < 0 := by
        by_contra hnn
        have := hb.1 (not_lt.1 hnn)
        omega
      simp only [φ]
      by_contra hφ
      have : 0 ≤ (deriv (basicSolution V odd0 d) L * basicSolution V odd0 h L) *
          (deriv (basicSolution V odd0 d) L * deriv (basicSolution V odd0 h) L) := by
        have := mul_nonneg (not_lt.1 hφ) (mul_self_nonneg (deriv (basicSolution V odd0 d) L))
        nlinarith
      nlinarith
  -- Step B: just above the previous eigenvalue (or far below)
  obtain ⟨h1, h12, h1c, h1φ⟩ : ∃ h1, h1 < h2 ∧ (∀ d' ∈ D, d' < d → d' < h1) ∧ 0 < φ h1 := by
    by_cases hne : (D ∩ Iio d).Nonempty
    · obtain ⟨m, ⟨hmD, hmd⟩, hmax⟩ := Set.exists_max_image (D ∩ Iio d) id (hfin d) hne
      have hm2 : m < h2 := h2c m hmD hmd
      obtain ⟨ε, hε, hiso⟩ := exists_isolated_of_inter_Iio_finite hfin m
      obtain ⟨δ, hδ, hδL, hYδ, hev⟩ :=
          eventually_basicSolutionZeroCount_eq_near_zero_endpoint (odd0 := odd0) hV hB hL hmD
      have hF := eventually_basicSolutionZeroCount_eq (odd0 := odd0) hV hB
          (by linarith : 0 < L - δ) hYδ
      have he0 := (hev.self_of_nhds).1
          (by rw [show basicSolution V odd0 m L = 0 from hmD, mul_zero])
      have hall := ((hev.and (hF.and (hder m hmD))).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT (show m < min (m + ε) h2 from lt_min (by linarith) hm2))
      obtain ⟨h, ⟨hb, hF', hs⟩, hh⟩ := hall.exists
      have hh2 : h < h2 := hh.2.trans_le (min_le_right _ _)
      have hnD : basicSolution V odd0 h L ≠ 0 := fun h0 => by
        have := hmax h ⟨h0, hh2.trans h2d⟩
        simp only [id] at this
        linarith [hh.1]
      refine ⟨h, hh2, fun d' hd' hlt => (hmax d' ⟨hd', hlt⟩).trans_lt hh.1, ?_⟩
      have hc1 := hdc h
      rw [inter_Iic_eq_inter_Iic_of_isolated_right hiso ⟨hh.1.le, hh.2.trans_le (min_le_left _ _)⟩,
          ← hdc m] at hc1
      have hpos : 0 < deriv (basicSolution V odd0 m) L * basicSolution V odd0 h L := by
        rcases lt_trichotomy 0 (deriv (basicSolution V odd0 m) L * basicSolution V odd0 h L)
            with h' | h' | h'
        · exact h'
        · exact absurd (mul_eq_zero.1 h'.symm)
              (not_or.2 ⟨deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV hmD, hnD⟩)
        · have := hb.2 h'
          omega
      simp only [φ]
      have h3 := mul_pos hpos hs
      by_contra hφ
      have h4 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hφ)
        (mul_self_nonneg (deriv (basicSolution V odd0 m) L))
      have e : (deriv (basicSolution V odd0 m) L * basicSolution V odd0 h L) *
          (deriv (basicSolution V odd0 m) L * deriv (basicSolution V odd0 h) L) =
          (basicSolution V odd0 h L * deriv (basicSolution V odd0 h) L) *
            (deriv (basicSolution V odd0 m) L * deriv (basicSolution V odd0 m) L) := by ring
      linarith
    · refine ⟨min (-B - 1) (h2 - 1), (min_le_right _ _).trans_lt (by linarith),
        fun d' hd' hlt => absurd ⟨d', hd', hlt⟩ hne, ?_⟩
      exact basicSolution_mul_deriv_pos_of_lt_neg hV hB
          ((min_le_left _ _).trans_lt (by linarith)) hL
  -- Step C: intermediate values
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' h12.le hφc.continuousOn
    (show (0 : ℝ) ∈ Icc (φ h2) (φ h1) from ⟨h2φ.le, h1φ.le⟩)
  have hcd : c < d := hc.2.trans_lt h2d
  rcases mul_eq_zero.1 hc0 with h0 | h0
  · exact absurd (h1c c h0 hcd) (not_lt.2 hc.1)
  · exact ⟨c, h0, hcd, fun d' hd' hlt => (h1c d' hd' hlt).trans_le hc.1⟩

/-- **Sturm oscillation, Neumann condition at `L`.** At a Neumann eigenvalue `e`, the number
of zeros of `y(e, ·)` in `(0, L]` equals the number of Neumann eigenvalues `< e`. -/
theorem basicSolutionZeroCount_eq_ncard_neumann_eigenvalues (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (hfin : ∀ c, ({e | basicSolution V odd0 e L = 0} ∩ Iio c).Finite)
    (hfinN : ∀ c, ({e | deriv (basicSolution V odd0 e) L = 0} ∩ Iio c).Finite) {e : ℝ}
    (he : deriv (basicSolution V odd0 e) L = 0) :
    basicSolutionZeroCount V odd0 e L =
        ({e | deriv (basicSolution V odd0 e) L = 0} ∩ Iio e).ncard := by
  set D := {e | basicSolution V odd0 e L = 0}
  set Nn := {e | deriv (basicSolution V odd0 e) L = 0}
  have hstrict : ∀ e₁ e₂, e₁ ∈ Nn → e₂ ∈ Nn → e₁ < e₂ →
      basicSolutionZeroCount V odd0 e₁ L < basicSolutionZeroCount V odd0 e₂ L :=
          fun e₁ e₂ h₁ h₂ hlt => by
    have := basicSolutionZeroCount_add_le_ncard_Ioo_of_lt (odd0 := odd0) hV hlt hL
    have hc : deriv (basicSolution V odd0 e₁) L = 0 ∧ deriv (basicSolution V odd0 e₂) L = 0 ∧
        basicSolution V odd0 e₁ L ≠ 0 := ⟨h₁, h₂, basicSolution_ne_zero_of_deriv_eq_zero hV h₁⟩
    simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at this
    rw [← basicSolutionZeroCount_eq_ncard_Ioo
        (basicSolution_ne_zero_of_deriv_eq_zero hV h₂)] at this
    omega
  apply le_antisymm
  · rw [basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le hV hB hL hfin e]
    choose! f hf using fun d (hd : d ∈ D) =>
        exists_neumann_eigenvalue_in_dirichlet_gap (odd0 := odd0) hV hB hL hfin hd
    refine Set.ncard_le_ncard_of_injOn f (fun d hd => ⟨(hf d hd.1).1, ?_⟩) ?_ (hfinN e)
    · exact (hf d hd.1).2.1.trans_le hd.2
    · intro d₁ hd₁ d₂ hd₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 := (hf d₂ hd₂.1).2.2 d₁ hd₁.1 hlt
        have h2 := (hf d₁ hd₁.1).2.1
        rw [heq] at h2; linarith
      · have h1 := (hf d₁ hd₁.1).2.2 d₂ hd₂.1 hlt
        have h2 := (hf d₂ hd₂.1).2.1
        rw [← heq] at h2; linarith
  · have := Set.ncard_le_ncard_of_injOn (s := Nn ∩ Iio e)
      (t := ((Finset.range (basicSolutionZeroCount V odd0 e L) : Finset ℕ) : Set ℕ))
          (fun e' => basicSolutionZeroCount V odd0 e' L)
      (fun e' he' => by
        simp only [Finset.coe_range, mem_Iio]
        exact hstrict e' e he'.1 he he'.2)
      (fun e₁ h₁ e₂ h₂ heq => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact absurd heq (hstrict e₁ e₂ h₁.1 h₂.1 hlt).ne
        · exact absurd heq (hstrict e₂ e₁ h₂.1 h₁.1 hlt).ne')
      (Finset.finite_toSet _)
    rwa [Set.ncard_coe_finset, Finset.card_range] at this

/-- With a Dirichlet condition at `L`, the separated spectrum is the set of `e` at which the basic
solution vanishes at `L`. -/
theorem separatedSpectrum_true_eq (hV : Continuous V) (odd0 : Bool) :
    separatedSpectrum V L odd0 true = {e | basicSolution V odd0 e L = 0} := by
  ext e; rw [mem_separatedSpectrum_iff hV]; simp [sturmCharacteristic]

/-- With a Neumann condition at `L`, the separated spectrum is the set of `e` at which the
derivative of the basic solution vanishes at `L`. -/
theorem separatedSpectrum_false_eq (hV : Continuous V) (odd0 : Bool) :
    separatedSpectrum V L odd0 false = {e | deriv (basicSolution V odd0 e) L = 0} := by
  ext e; rw [mem_separatedSpectrum_iff hV]; simp [sturmCharacteristic]

/-- **Sturm's oscillation theorem** for the separated problem `w'' = (V - h) w` on `[0, L]`
(`V` continuous and bounded, any of the four combinations of Dirichlet/Neumann conditions at
`0` and `L`): at an eigenvalue `h` with exactly `k` smaller eigenvalues, the eigenfunction
`basicSolution V odd0 h` has exactly `k` zeros in `(0, L)`. -/
lemma ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (odd0 oddK : Bool) {h : ℝ} (hh : h ∈ separatedSpectrum V L odd0 oddK) :
    {x | x ∈ Ioo 0 L ∧ basicSolution V odd0 h x = 0}.ncard =
        (separatedSpectrum V L odd0 oddK ∩ Iio h).ncard := by
  have hfin := separatedSpectrum_inter_Iio_finite hV hB hL odd0 oddK
  have hfinD := separatedSpectrum_inter_Iio_finite hV hB hL odd0 true
  rw [separatedSpectrum_true_eq hV] at hfinD
  cases oddK
  · rw [separatedSpectrum_false_eq hV] at hh hfin ⊢
    rw [← basicSolutionZeroCount_eq_ncard_neumann_eigenvalues hV hB hL hfinD hfin hh,
        basicSolutionZeroCount_eq_ncard_Ioo (basicSolution_ne_zero_of_deriv_eq_zero hV hh)]
  · rw [separatedSpectrum_true_eq hV] at hh ⊢
    have h1 := basicSolutionZeroCount_eq_ncard_dirichlet_eigenvalues_le hV hB hL hfinD h
    rw [ncard_inter_Iic_eq_ncard_inter_Iio_add_one hfinD hh,
        basicSolutionZeroCount_eq_ncard_Ioo_add_one hV hL hh] at h1
    omega

/-- `encard` form of `ODE.ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio`. -/
theorem encard_basicSolution_zeros_eq_encard_separatedSpectrum_inter_Iio (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (odd0 oddK : Bool) {h : ℝ} (hh : h ∈ separatedSpectrum V L odd0 oddK) :
    {x | x ∈ Ioo 0 L ∧ basicSolution V odd0 h x = 0}.encard =
        (separatedSpectrum V L odd0 oddK ∩ Iio h).encard := by
  rw [← (basicSolution_zeros_Ioo_finite hV h 0 L).cast_ncard_eq,
    ← (separatedSpectrum_inter_Iio_finite hV hB hL odd0 oddK h).cast_ncard_eq,
    ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio hV hB hL odd0 oddK hh]

/-- **Sturm's oscillation theorem for an arbitrary eigenfunction**: a nonzero solution `w` of
`w'' = (V - h) w` satisfying the separated boundary conditions has as many zeros in `(0, L)`
as there are eigenvalues below `h`. -/
theorem encard_zeros_eq_encard_separatedSpectrum_inter_Iio_of_isSturmLiouvilleSolution
    (hV : Continuous V) (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (odd0 oddK : Bool) {h : ℝ} {w : ℝ → ℝ} (hw : IsSturmLiouvilleSolution V h w)
        (hbc : SatisfiesSeparatedBC L odd0 oddK w)
    (hne : w ≠ 0) :
    {x | x ∈ Ioo 0 L ∧ w x = 0}.encard = (separatedSpectrum V L odd0 oddK ∩ Iio h).encard := by
  have hh : h ∈ separatedSpectrum V L odd0 oddK := ⟨w, hw, hbc, hne⟩
  have heq := isSturmLiouvilleSolution_eq_mul_basicSolution hV hw hbc.1
  set c := if odd0 then deriv w 0 else w 0
  have hc : c ≠ 0 := fun h0 => hne (by rw [heq, h0]; funext x; simp)
  rw [← encard_basicSolution_zeros_eq_encard_separatedSpectrum_inter_Iio hV hB hL odd0 oddK hh]
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  rw [heq]
  simp [hc]

/-- Around a simple zero `z`, `y'(z) y` is negative to the left and positive to the right. -/
private lemma exists_sign_deriv_mul_basicSolution_around_zero (hV : Continuous V) {h z : ℝ}
    (hz : basicSolution V odd0 h z = 0) :
    ∃ η > 0, (∀ x ∈ Ico (z - η) z, deriv (basicSolution V odd0 h) z *
        basicSolution V odd0 h x < 0) ∧
      ∀ x ∈ Ioc z (z + η), 0 < deriv (basicSolution V odd0 h) z * basicSolution V odd0 h x := by
  set s := deriv (basicSolution V odd0 h) z
  have hs : s ≠ 0 := deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV hz
  have hc : Continuous fun x => s * deriv (basicSolution V odd0 h) x :=
    continuous_const.mul (basicSolution_initial_and_isSol hV odd0 h).2.2.continuous_deriv
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < s * s from mul_self_pos.2 hs)))
  refine ⟨ε / 2, by positivity, ?_⟩
  have hm : StrictMonoOn (fun x => s * basicSolution V odd0 h x) (Icc (z - ε / 2) (z + ε / 2)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t _ => ((hasDerivAt_basicSolution hV h t).const_mul s).continuousAt.continuousWithinAt)
      (fun t _ => ((hasDerivAt_basicSolution hV h t).const_mul s).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        exact hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hzI : z ∈ Icc (z - ε / 2) (z + ε / 2) := ⟨by linarith, by linarith⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := hm ⟨hx.1, by linarith [hx.2]⟩ hzI hx.2
    simpa [hz] using this
  · have := hm hzI ⟨by linarith [hx.1], hx.2⟩ hx.1
    simpa [hz] using this

/-- **The sign of the basic solution** at `X > 0` is `(-1)^N`, where `N` is the number of zeros
in `(0, X]`. -/
private lemma neg_one_pow_basicSolutionZeroCount_mul_basicSolution_pos (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (h : ℝ) :
    ∀ k : ℕ, ∀ X, 0 < X → basicSolutionZeroCount V odd0 h X = k → basicSolution V odd0 h X ≠ 0 →
      0 < (-1) ^ k * basicSolution V odd0 h X := by
  have hcY : Continuous (basicSolution V odd0 h) :=
      (basicSolution_initial_and_isSol hV odd0 h).2.2.continuous
  intro k
  induction k with
  | zero =>
    intro X hX hN hY
    obtain ⟨δ, hδ, hev⟩ := eventually_basicSolution_pos_Ioc (odd0 := odd0) hV hB h
    set t := min δ X
    have ht : 0 < basicSolution V odd0 h t := hev.self_of_nhds t ⟨by positivity, min_le_left _ _⟩
    rw [pow_zero, one_mul]
    by_contra hneg
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' (min_le_right δ X) hcY.continuousOn
      (show (0 : ℝ) ∈ Icc (basicSolution V odd0 h X) (basicSolution V odd0 h t)
          from ⟨not_lt.1 hneg, ht.le⟩)
    have hmem : w ∈ {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0} :=
      ⟨⟨(show 0 < t by positivity).trans_le hw.1, hw.2⟩, hw0⟩
    have := Set.ncard_pos (basicSolution_zeros_Ioc_finite hV h 0 X) |>.2 ⟨w, hmem⟩
    simp only [basicSolutionZeroCount] at hN
    omega
  | succ k ih =>
    intro X hX hN hY
    set Z := {x | x ∈ Ioc 0 X ∧ basicSolution V odd0 h x = 0}
    have hZf : Z.Finite := basicSolution_zeros_Ioc_finite hV h 0 X
    have hZn : Z.ncard = k + 1 := hN
    have hZne : Z.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨z, hzZ, hzmax⟩ := Set.exists_max_image Z id hZf hZne
    have hzX : z < X := lt_of_le_of_ne hzZ.1.2 fun h' => hY (h' ▸ hzZ.2)
    obtain ⟨ε, hε, hiso⟩ :=
        exists_isolated_of_inter_Iio_finite (S := Z) (fun c => hZf.subset inter_subset_left) z
    obtain ⟨η, hη, hl, hr⟩ :=
        exists_sign_deriv_mul_basicSolution_around_zero (odd0 := odd0) hV hzZ.2
    set s := deriv (basicSolution V odd0 h) z
    -- a point just left of `z`
    set X' := max (max (z - ε / 2) (z / 2)) (z - η)
    have hz0 := hzZ.1.1
    have hX'z : X' < z := max_lt (max_lt (by linarith) (by linarith)) (by linarith)
    have hX'0 : 0 < X' := lt_max_of_lt_left (lt_max_of_lt_right (by linarith))
    have hsX' : s * basicSolution V odd0 h X' < 0 := hl X' ⟨le_max_right _ _, hX'z⟩
    have hNX' : basicSolutionZeroCount V odd0 h X' = k := by
      have heq : Z = insert z {x | x ∈ Ioc 0 X' ∧ basicSolution V odd0 h x = 0} := by
        ext x
        simp only [Z, mem_ofPred_eq, mem_insert_iff, mem_Ioc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_cases hx : x ≤ X'
          · exact Or.inr ⟨⟨h1, hx⟩, h3⟩
          · left
            have hxz : x ≤ z := hzmax x ⟨⟨h1, h2⟩, h3⟩
            refine hiso x ⟨⟨h1, h2⟩, h3⟩ (abs_lt.2 ⟨?_, by linarith⟩)
            have : z - ε / 2 ≤ X' := (le_max_left _ _).trans (le_max_left _ _)
            linarith [not_le.1 hx]
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact hzZ
          · exact ⟨⟨h1, by linarith⟩, h3⟩
      have := hZn
      rw [heq, Set.ncard_insert_of_notMem (fun h' => by linarith [h'.1.2])
        (basicSolution_zeros_Ioc_finite hV h 0 X')] at this
      simp only [basicSolutionZeroCount]; omega
    have hYX' : basicSolution V odd0 h X' ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hsX'; exact lt_irrefl _ hsX'
    have hih := ih X' hX'0 hNX' hYX'
    -- the sign at `X`
    have hsX : 0 < s * basicSolution V odd0 h X := by
      set xp := min (z + η) X
      have hxp : 0 < s * basicSolution V odd0 h xp :=
          hr xp ⟨lt_min (by linarith) hzX, min_le_left _ _⟩
      by_contra hneg
      have hc : Continuous fun x => s * basicSolution V odd0 h x := continuous_const.mul hcY
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' (min_le_right (z + η) X) hc.continuousOn
        (show (0 : ℝ) ∈ Icc (s * basicSolution V odd0 h X) (s * basicSolution V odd0 h xp) from
          ⟨not_lt.1 hneg, hxp.le⟩)
      have hwz : z < w := (lt_min (by linarith) hzX).trans_le hw.1
      have hw0' : basicSolution V odd0 h w = 0 := by
        rcases mul_eq_zero.1 hw0 with h' | h'
        · exact absurd h' (deriv_basicSolution_ne_zero_of_basicSolution_eq_zero hV hzZ.2)
        · exact h'
      have := hzmax w ⟨⟨hz0.trans hwz, hw.2⟩, hw0'⟩
      simp only [id] at this
      linarith
    rcases neg_one_pow_eq_or ℝ k with hk | hk
    · rw [hk, one_mul] at hih
      rw [pow_succ, hk]
      nlinarith
    · rw [hk] at hih
      rw [pow_succ, hk]
      nlinarith

/-- At a Neumann eigenvalue `h` (condition `w'(L) = 0`) with `k` smaller eigenvalues, the
basic solution has sign `(-1)^k` at `L`. -/
theorem neg_one_pow_mul_basicSolution_pos_of_mem_separatedSpectrum_false (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (odd0 : Bool) {h : ℝ} (hh : h ∈ separatedSpectrum V L odd0 false) :
    0 < (-1) ^ (separatedSpectrum V L odd0 false ∩ Iio h).ncard * basicSolution V odd0 h L := by
  have hh' : deriv (basicSolution V odd0 h) L = 0 := by rwa [separatedSpectrum_false_eq hV] at hh
  have hY := basicSolution_ne_zero_of_deriv_eq_zero hV hh'
  refine neg_one_pow_basicSolutionZeroCount_mul_basicSolution_pos hV hB h _ L hL ?_ hY
  rw [basicSolutionZeroCount_eq_ncard_Ioo hY,
      ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio hV hB hL odd0 false hh]

/-- Just left of a positive zero `z` there is a point `X'` with no zeros in `(X', z)`. -/
private lemma exists_left_point_basicSolutionZeroCount_eq_add_one (hV : Continuous V) {h z : ℝ}
    (hz0 : 0 < z) (hz : basicSolution V odd0 h z = 0) :
    ∃ X', 0 < X' ∧ X' < z ∧ deriv (basicSolution V odd0 h) z * basicSolution V odd0 h X' < 0 ∧
      basicSolutionZeroCount V odd0 h z = basicSolutionZeroCount V odd0 h X' + 1 := by
  set Z := {x | x ∈ Ioc 0 z ∧ basicSolution V odd0 h x = 0}
  have hZf : Z.Finite := basicSolution_zeros_Ioc_finite hV h 0 z
  have hzZ : z ∈ Z := ⟨⟨hz0, le_rfl⟩, hz⟩
  obtain ⟨ε, hε, hiso⟩ :=
      exists_isolated_of_inter_Iio_finite (S := Z) (fun c => hZf.subset inter_subset_left) z
  obtain ⟨η, hη, hl, -⟩ := exists_sign_deriv_mul_basicSolution_around_zero (odd0 := odd0) hV hz
  set X' := max (max (z - ε / 2) (z / 2)) (z - η)
  have hX'z : X' < z := max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  have hX'0 : 0 < X' := lt_max_of_lt_left (lt_max_of_lt_right (by linarith))
  refine ⟨X', hX'0, hX'z, hl X' ⟨le_max_right _ _, hX'z⟩, ?_⟩
  have heq : Z = insert z {x | x ∈ Ioc 0 X' ∧ basicSolution V odd0 h x = 0} := by
    ext x
    simp only [Z, mem_ofPred_eq, mem_insert_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hx : x ≤ X'
      · exact Or.inr ⟨⟨h1, hx⟩, h3⟩
      · left
        refine hiso x ⟨⟨h1, h2⟩, h3⟩ (abs_lt.2 ⟨?_, by linarith⟩)
        have : z - ε / 2 ≤ X' := (le_max_left _ _).trans (le_max_left _ _)
        linarith [not_le.1 hx]
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact hzZ
      · exact ⟨⟨h1, by linarith⟩, h3⟩
  show Z.ncard = _
  rw [heq, Set.ncard_insert_of_notMem (fun h' => by linarith [h'.1.2])
    (basicSolution_zeros_Ioc_finite hV h 0 X')]
  rfl

/-- At a positive zero `X`, the derivative has sign `(-1)^N`, `N` the number of zeros in
`(0, X]` (including `X`). -/
private lemma neg_one_pow_basicSolutionZeroCount_mul_deriv_basicSolution_pos (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) {h X : ℝ} (hX : 0 < X)
    (hz : basicSolution V odd0 h X = 0) : 0 < (-1) ^ basicSolutionZeroCount V odd0 h X *
        deriv (basicSolution V odd0 h) X := by
  obtain ⟨X', hX'0, -, hs, hN⟩ :=
      exists_left_point_basicSolutionZeroCount_eq_add_one (odd0 := odd0) hV hX hz
  have hY : basicSolution V odd0 h X' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hs;
                                                          exact lt_irrefl _ hs
  have hih := neg_one_pow_basicSolutionZeroCount_mul_basicSolution_pos hV hB h _ X' hX'0 rfl hY
  rw [hN, pow_succ]
  rcases neg_one_pow_eq_or ℝ (basicSolutionZeroCount V odd0 h X') with hk | hk
  · rw [hk] at hih ⊢; nlinarith
  · rw [hk] at hih ⊢; nlinarith

/-- At a Dirichlet eigenvalue `h` (condition `w(L) = 0`) with `k` smaller eigenvalues,
`(-1)^(k+1) y'(h, L) > 0`. -/
theorem neg_one_pow_mul_deriv_basicSolution_pos_of_mem_separatedSpectrum_true (hV : Continuous V)
    (hB : ∀ x, |V x| ≤ B) (hL : 0 < L)
    (odd0 : Bool) {h : ℝ} (hh : h ∈ separatedSpectrum V L odd0 true) :
    0 < (-1) ^ ((separatedSpectrum V L odd0 true ∩ Iio h).ncard + 1) *
        deriv (basicSolution V odd0 h) L := by
  have hh' : basicSolution V odd0 h L = 0 := by rwa [separatedSpectrum_true_eq hV] at hh
  have := neg_one_pow_basicSolutionZeroCount_mul_deriv_basicSolution_pos hV hB hL hh'
  rwa [basicSolutionZeroCount_eq_ncard_Ioo_add_one hV hL hh',
      ncard_basicSolution_zeros_eq_ncard_separatedSpectrum_inter_Iio hV hB hL odd0 true hh] at this

end Osc

end ODE
