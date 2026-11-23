/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Core.Basic
import DLMFMathlib.Analysis.Integral.PrincipalValue

/-!
# Principal values on a half-line by subtraction

`hasPrincipalValueIoi_of_integrableOn_sub` subtracts a simple pole on a bounded
interval and attaches the absolutely integrable upper tail.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace DLMF.Core

/-- A simple-pole subtraction and integrable upper tails yield a symmetric principal value
at an interior point of the right half-line. -/
theorem hasPrincipalValueIoi_of_integrableOn_sub {f : ℝ → ℂ} {a b c : ℝ} (A : ℂ)
    (hac : a < c) (hcb : c < b)
    (hsub : IntegrableOn (fun t => f t - A / (t - c)) (Icc a b))
    (htail : ∀ d : ℝ, c < d → IntegrableOn f (Ioi d)) :
    HasPrincipalValueIoi f a c
      ((∫ t in a..b, (f t - A / (t - c))) + A * Real.log ((b - c) / (c - a)) +
        ∫ t in Ioi b, f t) := by
  have hI (d : ℝ) (hd : c < d) := hasIntegralAtTop_of_integrableOn (htail d hd)
  have hvalue (d : ℝ) (hd : c < d) := (hI d hd).limUnder_eq
  refine ⟨hac, ?_, ?_, ?_⟩
  · intro ε hε
    have hleft : a ≤ c - ε := by linarith [hε.2]
    have hright : c - ε < c := sub_lt_self _ hε.1
    have hregular := (hsub.mono_set
      (uIcc_subset_Icc ⟨le_rfl, (hac.trans hcb).le⟩ ⟨hleft, hright.le.trans hcb.le⟩)
      ).intervalIntegrable
    have hpole : IntervalIntegrable (fun t : ℝ => A / ((t : ℂ) - c)) volume a (c - ε) := by
      apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div (by fun_prop) fun t ht he => ?_
      rw [uIcc_of_le hleft] at ht
      have htc : t = c := by exact_mod_cast sub_eq_zero.mp he
      exact (ht.2.trans_lt hright).ne htc
    convert hregular.add hpole using 1
    ext t
    ring
  · intro ε hε
    have hd : c < c + ε := by linarith
    rw [hvalue _ hd]
    exact hI _ hd
  have heventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ t in a..c - ε, f t) + improperAtTop f (c + ε) =
      ((∫ t in a..c - ε, f t) + ∫ t in c + ε..b, f t) + ∫ t in Ioi b, f t := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hcb)] with ε hε
    have hd : c < c + ε := by linarith [hε.1]
    have hdb : c + ε ≤ b := by linarith [hε.2]
    have hfinite := (hI _ hd).intervalIntegrable hdb
    have h := pv_tendsto_intervalIntegral_atTop_of_le (hI b hcb).tendsto hfinite
      (fun _ hR => (hI b hcb).intervalIntegrable hR)
    rw [hvalue _ hd, tendsto_nhds_unique (hI _ hd).tendsto h]
    ring
  exact ((pv_tendsto_of_integrableOn_sub A hac hcb hsub).add_const _).congr'
    (EventuallyEq.symm heventually)

end DLMF.Core
