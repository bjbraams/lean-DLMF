/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Mathieu.Noninteger.EigenfunctionData
import DLMF.Mathieu.Noninteger.RealContinuation
import DLMF.Mathieu.Properties.Floquet
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Isolation of the noninteger Mathieu characteristic roots

At an index where the absolute Fourier coefficient is largest, the recurrence bounds the distance
from the eigenvalue to `(ν + 2n)²` by `2 ‖q‖`. The absolute values of these diagonal entries are
the squares of two separated arithmetic progressions, plus `ν.im²`. There are consequently
arbitrarily large circles on which the characteristic equation has no roots during the entire
continuation from `0` to `q`.
-/

noncomputable section

open Complex Set Filter Metric
open scoped Real Topology NNReal

namespace DLMF.Mathieu

/-- The free Floquet eigenvalue at integer frequency n. -/
private def mathieuDiagonal (ν : ℂ) (n : ℤ) : ℂ := (ν + 2 * n) ^ 2

/-- Nonintegral exponent separates the free diagonal values. -/
private theorem injective_mathieuDiagonal {ν : ℂ} (hν : ∀ k : ℤ, (k : ℂ) ≠ ν) :
    Function.Injective (mathieuDiagonal ν) := by
  intro m n h
  by_contra hmn
  have hμ : ∀ k : ℤ, (k : ℂ) ≠ ν + 2 * m := fun k h =>
    hν (k - 2 * m) (by push_cast; linear_combination h)
  have hn := sq_sub_add_two_mul_sq_ne_zero hμ (sub_ne_zero.mpr (Ne.symm hmn))
  apply hn
  have he : ν + 2 * (m : ℂ) + 2 * (((n - m : ℤ) : ℂ)) = ν + 2 * n := by push_cast; ring
  rw [he]
  exact sub_eq_zero.mpr h

/-- A nonzero decaying Fourier sequence attains its largest modulus. -/
private theorem exists_max_norm_fourierCoeff {c : ℤ → ℂ} (hs : Summable (fun n => ‖c n‖))
    {m : ℤ} (hm : c m ≠ 0) : ∃ n : ℤ, c n ≠ 0 ∧ ∀ k : ℤ, ‖c k‖ ≤ ‖c n‖ := by
  let S : Set ℤ := {n | ‖c m‖₊ ≤ ‖c n‖₊}
  have hsum : Summable (fun n => ‖c n‖₊) := NNReal.summable_coe.mp hs
  have hT := NNReal.tendsto_cofinite_zero_of_summable hsum
  have hne : 0 < ‖c m‖₊ := nnNorm_pos.mpr hm
  have hfin : S.Finite := by
    have he := hT.eventually (Iio_mem_nhds hne)
    simpa only [eventually_cofinite, mem_Iio, not_lt, S] using he
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image S (fun n => ‖c n‖) hfin ⟨m, le_rfl⟩
  have hmle : ‖c m‖ ≤ ‖c n‖ := hn
  refine ⟨n, norm_pos_iff.mp ((norm_pos_iff.mpr hm).trans_le hmle), fun k => ?_⟩
  by_cases hk : k ∈ S
  · exact hmax k hk
  · exact ((not_le.mp hk).le : ‖c k‖ ≤ ‖c m‖).trans hmle

/-- The characteristic equation forces an eigenvalue within twice the parameter norm of a diagonal
value. -/
private theorem mathieuCharExp_near_diagonal {ν q a : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (ha : IsMathieuCharExp a q ν) : ∃ n : ℤ, ‖a - mathieuDiagonal ν n‖ ≤ 2 * ‖q‖ := by
  have hw := isFloquetSolution_mathieuWII_pi_mul_add (exp_pi_mul_I_mul_ne_inv hν) ha
  obtain ⟨c, hsum, hseries, hrec⟩ := hw.exists_fourier
  have hsum₀ : Summable (fun n => ‖c n‖) := by simpa using hsum 0
  have hcn : ∃ n : ℤ, c n ≠ 0 := by
    by_contra! h
    apply hw.2.1
    funext z
    exact (hseries z).unique (by simp [h])
  obtain ⟨m, hm⟩ := hcn
  obtain ⟨n, hn, hmax⟩ := exists_max_norm_fourierCoeff hsum₀ hm
  have h := hrec n
  have he : (a - mathieuDiagonal ν n) * c n = q * c (n + 1) + q * c (n - 1) := by
    dsimp only [mathieuDiagonal]
    linear_combination -h
  refine ⟨n, (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp ?_⟩
  calc
    ‖a - mathieuDiagonal ν n‖ * ‖c n‖ = ‖q * c (n + 1) + q * c (n - 1)‖ := by
      rw [← norm_mul, he]
    _ ≤ ‖q * c (n + 1)‖ + ‖q * c (n - 1)‖ := norm_add_le _ _
    _ ≤ (2 * ‖q‖) * ‖c n‖ := by
      simp only [norm_mul, two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hmax _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hmax _) (norm_nonneg _))

/-- The translate of the even integer lattice by a real constant. -/
private def mathieuRealLattice (c : ℝ) : Set ℝ := range fun n : ℤ => c + 2 * (n : ℝ)

/-- The translated even integer lattice is closed. -/
private theorem isClosed_mathieuRealLattice (c : ℝ) : IsClosed (mathieuRealLattice c) := by
  have he : mathieuRealLattice c = (fun x : ℝ => (x - c) / 2) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by ring⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by change (n : ℝ) = (x - c) / 2 at hn; linarith⟩
  rw [he]
  exact Real.isClosed_range_intCast.preimage ((continuous_id.sub continuous_const).div_const 2)

/-- The two reflected lattices admit a common separating gap. -/
private theorem exists_gap_in_mathieuRealLattice (c : ℝ) :
    ∃ r δ : ℝ, 0 < δ ∧
      (∀ n : ℤ, δ ≤ |r - (c + 2 * (n : ℝ))|) ∧
      ∀ n : ℤ, δ ≤ |r - (-c + 2 * (n : ℝ))| := by
  let S := mathieuRealLattice c ∪ mathieuRealLattice (-c)
  have hS : IsClosed S := (isClosed_mathieuRealLattice c).union (isClosed_mathieuRealLattice (-c))
  have hs : S.Countable := (countable_range _).union (countable_range _)
  obtain ⟨r, hr⟩ : Sᶜ.Nonempty := by
    apply nonempty_compl.2
    intro h
    exact not_countable_univ (h ▸ hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds hr)
  have hD (x : ℝ) (hx : x ∈ S) : δ ≤ |r - x| := by
    by_contra! hlt
    have hmem : x ∈ ball r δ := by rw [mem_ball, Real.dist_eq, abs_sub_comm]; exact hlt
    exact hball hmem hx
  exact ⟨r, δ, hδ, fun n => hD _ (Or.inl ⟨n, rfl⟩), fun n => hD _ (Or.inr ⟨n, rfl⟩)⟩

/-- The diagonal modulus is the squared real displacement plus the squared imaginary part. -/
private theorem norm_mathieuDiagonal (ν : ℂ) (n : ℤ) :
    ‖mathieuDiagonal ν n‖ = (ν.re + 2 * (n : ℝ)) ^ 2 + ν.im ^ 2 := by
  rw [mathieuDiagonal, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- A large separating circle avoids every diagonal modulus by the prescribed margin. -/
private theorem exists_mathieuDiagonal_separating_radius (ν : ℂ) (C R₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ < R ∧ ∀ n : ℤ, C < |R - ‖mathieuDiagonal ν n‖| := by
  obtain ⟨r, δ, hδ, h₁, h₂⟩ := exists_gap_in_mathieuRealLattice ν.re
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (max (1 : ℝ) R₀) (C / δ) - r) / 2)
  let s := r + 2 * (N : ℝ)
  have hs : max (max (1 : ℝ) R₀) (C / δ) < s := by dsimp only [s]; linarith
  have hs1 : 1 < s := ((le_max_left 1 R₀).trans (le_max_left _ _)).trans_lt hs
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hsR : R₀ < s := ((le_max_right 1 R₀).trans (le_max_left _ _)).trans_lt hs
  have hsC : C < δ * s := by
    have h := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hs)
    rwa [mul_comm] at h
  refine ⟨s ^ 2 + ν.im ^ 2, by positivity, ?_, ?_⟩
  · have hs' : s < s ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hs1) hs0]
    exact hsR.trans (hs'.trans_le (le_add_of_nonneg_right (sq_nonneg _)))
  · intro n
    let x := ν.re + 2 * (n : ℝ)
    have he : δ ≤ |s - abs x| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx, show s - x = r - (ν.re + 2 * ((n - (N : ℤ) : ℤ) : ℝ)) by
          dsimp only [s, x]; push_cast; ring]
        exact h₁ _
      · rw [abs_of_neg hx, show s - -x = r - (-ν.re + 2 * ((-n - (N : ℤ) : ℤ) : ℝ)) by
          dsimp only [s, x]; push_cast; ring]
        exact h₂ _
    have hfac : |s ^ 2 - x ^ 2| = |s - abs x| * (s + |x|) := by
      rw [← sq_abs x, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s + |x|), mul_comm]
    rw [norm_mathieuDiagonal]
    change C < |s ^ 2 + ν.im ^ 2 - (x ^ 2 + ν.im ^ 2)|
    rw [add_sub_add_right_eq_sub, hfac]
    exact hsC.trans_le (mul_le_mul he (le_add_of_nonneg_right (abs_nonneg _)) hs0.le
      (abs_nonneg _))

/-- The characteristic equation has no root on the separating circle throughout the homotopy. -/
private theorem mathieuCharExp_ne_sphere {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {R : ℝ} (hR : ∀ n : ℤ, 2 * ‖q‖ < |R - ‖mathieuDiagonal ν n‖|)
    {t : ℝ} (ht : t ∈ Icc 0 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) :
    ¬ IsMathieuCharExp z ((t : ℂ) * q) ν := by
  intro h
  obtain ⟨n, hn⟩ := mathieuCharExp_near_diagonal hν h
  rw [mem_sphere, dist_zero_right] at hz
  have hle : ‖(t : ℂ) * q‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hD := abs_norm_sub_norm_le z (mathieuDiagonal ν n)
  rw [hz] at hD
  exact (not_lt_of_ge ((hD.trans hn).trans (mul_le_mul_of_nonneg_left hle (by norm_num)))) (hR n)

end DLMF.Mathieu
