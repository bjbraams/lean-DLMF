/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.RealIntegrals
public import DLMF.IncompleteGamma.UniformAsymptotics
import DLMFMathlib.Analysis.Integral.ExponentialSubstitution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Real-parameter gamma remainder bounds and stable scaling

Temme, *Special Functions* (1996), Chapter 11, equations (11.9)–(11.12)
and (11.26)–(11.28), pages 279–280 and 286–288. The tail bound retains the
source's condition `z > max(0,a-N)`, allowing truncations before the terms decrease.
-/

public noncomputable section

open Complex MeasureTheory Set
open scoped Real

namespace DLMF.Confluent

/-- A gamma-tail majorant valid for every real shape once the argument exceeds it.
Temme (11.12), synopsis TEM-11-04. -/
theorem norm_upperIncompleteGamma_le_of_lt_argument {a z : ℝ}
    (hz : 0 < z) (haz : a < z) :
    ‖upperIncompleteGamma a z‖ ≤ z ^ a * _root_.Real.exp (-z) / (z - a) := by
  have htrans := integral_comp_exp_Ioi (fun t : ℝ => t ^ (a - 1) * Real.exp (-t))
    (Real.log z)
  rw [Real.exp_log hz] at htrans
  have he (t : ℝ) : Real.exp t * ((Real.exp t) ^ (a - 1) * Real.exp (-Real.exp t)) =
      Real.exp (a * t - Real.exp t) := by
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [smul_eq_mul, he] at htrans
  have hb := Real.integral_Ioi_exp_mul_sub_exp_le
    (a := a) (b := Real.log z) (by simpa only [Real.exp_log hz] using haz)
  have hn : 0 ≤ (upperIncompleteGamma a z).re := by
    rw [IncompleteGammaRealIntegrals.upperIncompleteGamma_re_eq a hz]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (lt_trans hz ht).le _) (Real.exp_pos _).le
  rw [IncompleteGammaRealIntegrals.upperIncompleteGamma_ofReal_re a hz,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn,
    IncompleteGammaRealIntegrals.upperIncompleteGamma_re_eq a hz, ← htrans]
  convert hb.2 using 1
  rw [Real.exp_log hz, Real.rpow_def_of_pos hz, ← Real.exp_add]
  congr 2
  ring

/-- The complete source-domain remainder bound after `N` integrations by parts.
Temme (11.11)–(11.12), synopsis TEM-11-04. -/
theorem norm_upperIncompleteGamma_remainder_le {a z : ℝ} (N : ℕ)
    (hz : 0 < z) (haz : a - N < z) :
    ‖(-1 : ℂ) ^ N * DLMF.Hypergeometric.pochhammer (1 - a) N *
      upperIncompleteGamma (a - N) z‖ ≤
        ‖DLMF.Hypergeometric.pochhammer (1 - a) N‖ *
          z ^ (a - N) * _root_.Real.exp (-z) / (z - a + N) := by
  have hb := norm_upperIncompleteGamma_le_of_lt_argument hz haz
  push_cast at hb
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ ‖DLMF.Hypergeometric.pochhammer (1 - a) N‖ *
        (z ^ (a - N) * Real.exp (-z) / (z - (a - N))) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

/-- Stable gamma scaling separates the scaled gamma factor from the small exponent.
Temme (11.26)–(11.28), synopsis TEM-11-08. This is an exact identity.
-/
theorem gamma_density_scaled_identity {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ((x ^ a * _root_.Real.exp (-x) / _root_.Real.Gamma (a + 1) : ℝ) : ℂ) =
      exp ((a : ℂ) * (_root_.Real.log (1 + (x - a) / a) - (x - a) / a)) /
        (_root_.Real.sqrt (2 * π * a) * gammaScaled a) := by
  have hratio : 1 + (x - a) / a = x / a := by field_simp; ring
  rw [hratio, IncompleteGammaUniform.gammaScaled_ofReal ha]
  have hexp : exp ((a : ℂ) * (Real.log (x / a) - (x - a) / a)) =
      ((Real.exp (a * (Real.log (x / a) - (x - a) / a)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have hG : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hs : 0 < Real.sqrt (2 * π * a) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_log hG,
    ← Real.exp_sub, ← Real.exp_log hs, ← Real.exp_add, ← Real.exp_sub]
  congr 1
  rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne'
      (Real.Gamma_pos_of_pos ha).ne', DLMF.Gamma.log_Gamma_eq_add_binetIntegral ha,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity : 2 * π ≠ 0) ha.ne',
    Real.log_div hx.ne' ha.ne']
  field_simp
  ring

end DLMF.Confluent
