module

/-
Copyright (c) 2026 Ben Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import all DLMF.Mathieu.PeriodicExpansion.FourierData
import all DLMF.Mathieu.PeriodicExpansion.TrigonometricData
import all DLMF.Mathieu.FourierSeries
import all DLMF.Mathieu.Noninteger.RootIsolation
import all DLMF.Mathieu.Noninteger.ModeSeparation
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMF.Mathieu.Properties.FloquetExponents
import DLMF.Mathieu.SpectralContinuity
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import Mathlib.Data.Int.Lemmas

/-!
# Periodic Mathieu modes and their spectral separation

The signed index records the parity of the Mathieu function. The Fourier recurrence places
each eigenvalue within a fixed neighborhood of an integer square. Continuity from (q=0)
identifies that square for sufficiently large modes.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.Mathieu

/-- The periodic Mathieu mode with negative indices denoting sine modes. -/
private def periodicMathieuMode (q : ℝ) (n : ℤ) : ℂ → ℂ :=
  if n < 0 then (fun z => mathieuSe n.natAbs z q) else (fun z => mathieuCe n.natAbs z q)

/-- The characteristic value at a signed Mathieu mode index. -/
private def periodicMathieuEigenvalue (q : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then mathieuB n.natAbs q else mathieuA n.natAbs q

/-- Each signed mode solves the Mathieu equation at its characteristic value. -/
private theorem isMathieuSolution_periodicMathieuMode (q : ℝ) (n : ℤ) :
    IsMathieuSolution (periodicMathieuEigenvalue q n : ℂ) (q : ℂ) (periodicMathieuMode q n) := by
  by_cases hn : n < 0
  · simpa only [periodicMathieuMode, periodicMathieuEigenvalue, hn, ↓reduceIte] using
      isMathieuSolution_mathieuSe n.natAbs q
  · simpa only [periodicMathieuMode, periodicMathieuEigenvalue, hn, ↓reduceIte] using
      isMathieuSolution_mathieuCe n.natAbs q

/-- The signed Mathieu mode has period 2π. -/
private theorem periodicMathieuMode_periodic (q : ℝ) (n : ℤ) (z : ℂ) :
    periodicMathieuMode q n (z + 2 * π) = periodicMathieuMode q n z := by
  by_cases hn : n < 0
  · have hn' := Int.natAbs_ne_zero.mpr hn.ne
    simpa only [periodicMathieuMode, hn, ↓reduceIte] using mathieuSe_periodic_two_pi hn' q z
  · simpa only [periodicMathieuMode, hn, ↓reduceIte] using mathieuCe_periodic_two_pi n.natAbs q z

/-- The period pairing of two modes is π times the Kronecker delta. -/
private theorem periodicMathieuMode_integral_pair (q : ℝ) (n m : ℤ) :
    (∫ t in (0 : ℝ)..2 * π, periodicMathieuMode q m t * periodicMathieuMode q n t) =
      if m = n then (π : ℂ) else 0 := by
  by_cases h : m = n
  · subst m
    by_cases hn : n < 0
    · simpa only [periodicMathieuMode, hn, ↓reduceIte, ← sq] using
        integral_mathieuSe_sq (n := n.natAbs) q
    · simpa only [periodicMathieuMode, hn, ↓reduceIte, ← sq] using
        integral_mathieuCe_sq n.natAbs q
  rw [ite_eq_right h]
  by_cases hm : m < 0
  · by_cases hn : n < 0
    · have hne := mt (Int.natAbs_inj_of_nonpos_of_nonpos hm.le hn.le).mp h
      simpa only [periodicMathieuMode, hm, hn, ↓reduceIte] using
        integral_mathieuSe_mul_mathieuSe (Int.natAbs_ne_zero.mpr hm.ne)
          (Int.natAbs_ne_zero.mpr hn.ne) hne q
    · simp only [periodicMathieuMode, hm, hn, ↓reduceIte]
      simp_rw [mul_comm (mathieuSe m.natAbs _ q)]
      exact integral_mathieuCe_mul_mathieuSe n.natAbs m.natAbs (Int.natAbs_ne_zero.mpr hm.ne) q
  · by_cases hn : n < 0
    · simpa only [periodicMathieuMode, hm, hn, ↓reduceIte] using
        integral_mathieuCe_mul_mathieuSe m.natAbs n.natAbs (Int.natAbs_ne_zero.mpr hn.ne) q
    · have hne := mt (Int.natAbs_inj_of_nonneg_of_nonneg (le_of_not_gt hm) (le_of_not_gt hn)).mp h
      simpa only [periodicMathieuMode, hm, hn, ↓reduceIte] using
        integral_mathieuCe_mul_mathieuCe hne q

/-- The period normalization excludes an identically zero mode. -/
private theorem periodicMathieuMode_ne_zero (q : ℝ) (n : ℤ) : periodicMathieuMode q n ≠ 0 := by
  intro h
  have he := periodicMathieuMode_integral_pair q n n
  simp only [h, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, ite_true] at he
  exact (ofReal_ne_zero.mpr Real.pi_ne_zero) he.symm

/-- The Fourier equation couples each coefficient with the two neighbors at distance two. -/
private theorem mathieuMode_fourierRecurrence {a q : ℂ} {f : ℂ → ℂ}
    (hf : IsMathieuSolution a q f) (hper : ∀ z, f (z + 2 * π) = f z) (n : ℤ) :
    (a - (n : ℂ) ^ 2) * periodicFourierCoeff f n =
      q * (periodicFourierCoeff f (n - 2) + periodicFourierCoeff f (n + 2)) := by
  simp only [periodicFourierCoeff,
    fourierIntegral_eq_cos_sub_I_mul_sin hf.differentiable.continuous]
  linear_combination (1 / (2 * π) : ℂ) * integral_mul_cos_rec hf hper n -
    (I / (2 * π) : ℂ) * integral_mul_sin_rec hf hper n

/-- Weighted Fourier coefficients of each entire periodic mode are absolutely summable. -/
private theorem summable_periodicMathieuMode_coeff {s : ℝ} (hs : 0 ≤ s) (q : ℝ) (n : ℤ) :
    Summable fun k => ‖periodicFourierCoeff (periodicMathieuMode q n) k‖ *
      periodicFourierWeight s k :=
  summable_periodicFourierCoeff_weight (c := s + 1) hs (by linarith)
    (isMathieuSolution_periodicMathieuMode q n).differentiable.differentiableOn
    (fun z _ => periodicMathieuMode_periodic q n z)

/-- Every periodic mode has a nonzero Fourier coefficient. -/
private theorem periodicMathieuMode_coeff_ne_zero (q : ℝ) (n : ℤ) :
    ∃ k : ℤ, periodicFourierCoeff (periodicMathieuMode q n) k ≠ 0 := by
  by_contra! h
  apply periodicMathieuMode_ne_zero q n
  funext z
  have hf := (isMathieuSolution_periodicMathieuMode q n).differentiable
  have hfseries := hasSum_periodicFourier (c := |z.im| + 1)
    hf.differentiableOn (fun z _ => periodicMathieuMode_periodic q n z)
    (z := z) (show |z.im| < |z.im| + 1 by linarith)
  simp only [h, zero_mul] at hfseries
  exact hfseries.unique hasSum_zero

/-- A periodic characteristic value is within 2|q| of some integer square. -/
private theorem periodicMathieuEigenvalue_near_square (q : ℝ) (n : ℤ) :
    ∃ k : ℤ, |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2| ≤ 2 * |q| := by
  let c := periodicFourierCoeff (periodicMathieuMode q n)
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, periodicFourierWeight, zero_mul, Real.exp_zero, mul_one] using
      summable_periodicMathieuMode_coeff (s := 0) le_rfl q n
  obtain ⟨j, hj⟩ := periodicMathieuMode_coeff_ne_zero q n
  obtain ⟨k, hk, hmax⟩ := exists_max_norm_fourierCoeff hc hj
  have h := mathieuMode_fourierRecurrence (isMathieuSolution_periodicMathieuMode q n)
    (periodicMathieuMode_periodic q n) k
  change _ * c k = _ * (c (k - 2) + c (k + 2)) at h
  refine ⟨k, (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hk)).mp ?_⟩
  have he : |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2| =
      ‖(periodicMathieuEigenvalue q n : ℂ) - (k : ℂ) ^ 2‖ := by
    rw [← ofReal_intCast, ← ofReal_pow, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  calc
    _ = ‖(q : ℂ) * (c (k - 2) + c (k + 2))‖ := by rw [he, ← norm_mul, h]
    _ ≤ |q| * (‖c k‖ + ‖c k‖) := by
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hmax _) (hmax _)))
        (abs_nonneg _)
    _ = _ := by ring

/-- The signed characteristic value varies continuously with the real parameter. -/
private theorem continuous_periodicMathieuEigenvalue (n : ℤ) :
    Continuous (fun q : ℝ => periodicMathieuEigenvalue q n) := by
  by_cases hn : n < 0
  · simpa only [periodicMathieuEigenvalue, hn, ↓reduceIte] using continuous_mathieuB n.natAbs
  · simpa only [periodicMathieuEigenvalue, hn, ↓reduceIte] using continuous_mathieuA n.natAbs

/-- At zero parameter the characteristic value is the squared index. -/
private theorem periodicMathieuEigenvalue_zero (n : ℤ) :
    periodicMathieuEigenvalue 0 n = (n : ℝ) ^ 2 := by
  rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  by_cases hn : n < 0
  · simpa only [periodicMathieuEigenvalue, hn, ↓reduceIte] using
      mathieuB_zero (Int.natAbs_ne_zero.mpr hn.ne)
  · simpa only [periodicMathieuEigenvalue, hn, ↓reduceIte] using mathieuA_zero n.natAbs

/-- Distinct absolute integer frequencies have squared gap at least the first absolute frequency.
-/
private theorem int_abs_le_abs_sq_sub_sq {n k : ℤ} (h : k.natAbs ≠ n.natAbs) :
    |(n : ℝ)| ≤ |(n : ℝ) ^ 2 - (k : ℝ) ^ 2| := by
  rw [← sq_abs (n : ℝ), ← sq_abs (k : ℝ), ← Int.cast_abs, ← Int.cast_abs,
    Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.cast_natCast, Int.cast_natCast, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n.natAbs : ℝ) + k.natAbs)]
  have he : 1 ≤ |(n.natAbs : ℝ) - (k.natAbs : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ) n.natAbs, ← Int.cast_natCast (R := ℝ) k.natAbs, ← Int.cast_sub,
      ← Int.cast_abs]
    have H : (n.natAbs : ℤ) ≠ (k.natAbs : ℤ) := by exact_mod_cast h.symm
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr H)
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) he)

/-- Isolation from neighboring squares confines the characteristic value near its own square. -/
private theorem periodicMathieuEigenvalue_abs_sub_sq_lt {q : ℝ} {n : ℤ} {ρ : ℝ}
    (hρ : 2 * |q| < ρ) (hn : 2 * ρ < |(n : ℝ)|) :
    |periodicMathieuEigenvalue q n - (n : ℝ) ^ 2| < ρ := by
  let F (t : ℝ) := |periodicMathieuEigenvalue (t * q) n - (n : ℝ) ^ 2|
  have hF : Continuous F :=
    (((continuous_periodicMathieuEigenvalue n).comp (continuous_id.mul continuous_const)).sub
      continuous_const).abs
  have hF₀ : F 0 = 0 := by simp [F, periodicMathieuEigenvalue_zero]
  by_contra! hl
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show ρ ∈ Icc (F 0) (F 1) from
      ⟨by rw [hF₀]; linarith [abs_nonneg q], by simpa only [F, one_mul] using hl⟩)
  obtain ⟨k, hk⟩ := periodicMathieuEigenvalue_near_square (t * q) n
  have htq : |t * q| ≤ |q| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hb : |periodicMathieuEigenvalue (t * q) n - (k : ℝ) ^ 2| < ρ :=
    (hk.trans (mul_le_mul_of_nonneg_left htq (by norm_num))).trans_lt hρ
  have hkn : k.natAbs ≠ n.natAbs := by
    intro h
    have H := Int.natAbs_eq_iff_sq_eq.mp h
    have H' : (k : ℝ) ^ 2 = (n : ℝ) ^ 2 := by exact_mod_cast H
    rw [H'] at hb
    exact hb.not_ge he.ge
  have htri := abs_sub_le ((n : ℝ) ^ 2) (periodicMathieuEigenvalue (t * q) n) ((k : ℝ) ^ 2)
  rw [abs_sub_comm ((n : ℝ) ^ 2) (periodicMathieuEigenvalue (t * q) n),
    show |periodicMathieuEigenvalue (t * q) n - (n : ℝ) ^ 2| = ρ from he] at htri
  linarith [int_abs_le_abs_sq_sub_sq hkn]

/-- At high frequencies the gap from every other squared frequency exceeds any fixed bound. -/
private theorem eventually_periodicMathieuEigenvalue_gap (q R : ℝ) :
    ∀ᶠ n : ℤ in cofinite, ∀ k : ℤ, k.natAbs ≠ n.natAbs →
      R < |periodicMathieuEigenvalue q n - (k : ℝ) ^ 2| := by
  let ρ := 2 * |q| + 1
  have hρ : 2 * |q| < ρ := by simp [ρ]
  filter_upwards [eventually_cofinite_int_abs_ge (max (2 * ρ) (R + ρ) + 1)] with n hn k hk
  have hnear := periodicMathieuEigenvalue_abs_sub_sq_lt (n := n) hρ
    (by linarith [le_max_left (2 * ρ) (R + ρ)])
  have htri := abs_sub_le ((n : ℝ) ^ 2) (periodicMathieuEigenvalue q n) ((k : ℝ) ^ 2)
  rw [abs_sub_comm ((n : ℝ) ^ 2) (periodicMathieuEigenvalue q n)] at htri
  linarith [int_abs_le_abs_sq_sub_sq hk, le_max_right (2 * ρ) (R + ρ)]

end DLMF.Mathieu
