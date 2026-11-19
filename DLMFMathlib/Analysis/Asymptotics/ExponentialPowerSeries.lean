/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Exponentials of asymptotic power series

An asymptotic power series with zero constant coefficient can be substituted into the formal
exponential to obtain the asymptotic series of its exponential. The scalar field is complete,
nontrivially normed and of characteristic zero. The general theorem assumes a positive
analytic exponential radius; continuous rational scalar multiplication supplies that condition,
in particular over the real and complex numbers.

The proof combines the existing analytic-composition API with Mathlib's analytic exponential
series and identifies its coefficients with `PowerSeries.exp`.
-/

public noncomputable section

open Filter PowerSeries
open scoped Topology

namespace Asymptotics.HasAsymptoticPowerSeries

variable {α K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
  {l : Filter α} {w f : α → K} {P : K⟦X⟧}

/-- Exponentiating an asymptotic power series with zero constant coefficient substitutes
that series into the formal exponential, whenever the analytic exponential has positive radius. -/
theorem exp_of_radius_pos (hf : HasAsymptoticPowerSeries l w P f)
    (hw : Tendsto w l (𝓝 0)) (hP : constantCoeff P = 0)
    (hr : 0 < (NormedSpace.expSeries K K).radius) :
    HasAsymptoticPowerSeries l w ((PowerSeries.exp K).subst P)
      (fun x => NormedSpace.exp (f x)) := by
  have hs : HasFPowerSeriesAt (NormedSpace.exp : K → K) (NormedSpace.expSeries K K)
      (constantCoeff P) := by
    rw [hP]
    exact NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos hr
  have he := hf.analytic_comp hs hw
  have hc : PowerSeries.mk (fun n => (NormedSpace.expSeries K K).coeff n) =
      PowerSeries.exp K := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_exp, NormedSpace.expSeries_eq_ofScalars]
    simp only [FormalMultilinearSeries.coeff_ofScalars]
    simp
  simpa only [hc, hP, map_zero, sub_zero] using he


/-- Exponentiating a zero-constant asymptotic series gives the formal exponential series
when the scalar field has continuous rational scalar multiplication. This includes `ℝ` and `ℂ`. -/
theorem exp [ContinuousSMul ℚ K] (hf : HasAsymptoticPowerSeries l w P f)
    (hw : Tendsto w l (𝓝 0)) (hP : constantCoeff P = 0) :
    HasAsymptoticPowerSeries l w ((PowerSeries.exp K).subst P)
      (fun x => NormedSpace.exp (f x)) :=
  exp_of_radius_pos hf hw hP (NormedSpace.expSeries_radius_pos K K)

end Asymptotics.HasAsymptoticPowerSeries
