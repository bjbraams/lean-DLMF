/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Order

/-!
# Zero uniqueness for analytic second-order differential equations

The analytic order of a derivative is one less than the order of a zero. Comparing
orders in `f'' = p f' + q f` therefore rules out a nonzero solution germ with both
`f` and `f'` zero at an ordinary point. Mathlib's identity principle propagates the
zero germ along a connected analytic domain.

## Main results

* `AnalyticAt.eventuallyEq_zero_of_deriv_deriv_eq`: zero Cauchy data force a zero germ.
* `AnalyticOnNhd.deriv_ne_zero_of_eq_zero_of_deriv_deriv_eq`: zeros of a nontrivial
  analytic solution are simple at points with analytic coefficients.
-/

public noncomputable section

open Filter Set
open scoped Topology

/-- An analytic homogeneous second-order solution with zero Cauchy data vanishes locally. -/
theorem AnalyticAt.eventuallyEq_zero_of_deriv_deriv_eq
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {f p q : K → K} {z : K} (hf : AnalyticAt K f z) (hp : AnalyticAt K p z)
    (hq : AnalyticAt K q z)
    (hode : ∀ᶠ w in 𝓝 z, deriv (deriv f) w = p w * deriv f w + q w * f w)
    (hzero : f z = 0) (hderiv : deriv f z = 0) : f =ᶠ[𝓝 z] 0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hfinite
  have hfirst : analyticOrderAt (deriv f) z + 1 = analyticOrderAt f z := by
    simpa only [hzero, sub_zero] using hf.analyticOrderAt_deriv_add_one
  have hsecond : analyticOrderAt (deriv (deriv f)) z + 1 = analyticOrderAt (deriv f) z := by
    simpa only [hderiv, sub_zero] using hf.deriv.analyticOrderAt_deriv_add_one
  have hfinite2 : analyticOrderAt (deriv (deriv f)) z ≠ ⊤ := by
    intro ht
    apply hfinite
    rw [← hfirst, ← hsecond, ht]
    simp
  have heq : analyticOrderAt (deriv (deriv f)) z =
      analyticOrderAt (p * deriv f + q * f) z := analyticOrderAt_congr hode
  have hadd := le_analyticOrderAt_add (f := p * deriv f) (g := q * f) (z₀ := z)
  rw [analyticOrderAt_mul hp hf.deriv, analyticOrderAt_mul hq hf] at hadd
  have hle1 : analyticOrderAt (deriv f) z ≤ analyticOrderAt p z +
      analyticOrderAt (deriv f) z := le_add_of_nonneg_left zero_le
  have hle2 : analyticOrderAt (deriv f) z ≤ analyticOrderAt q z + analyticOrderAt f z := by
    calc
      analyticOrderAt (deriv f) z ≤ analyticOrderAt f z := by
        rw [← hfirst]
        exact le_add_of_nonneg_right zero_le
      _ ≤ _ := le_add_of_nonneg_left zero_le
  have hle := (le_min hle1 hle2).trans hadd
  rw [← heq] at hle
  have hlt : analyticOrderAt (deriv (deriv f)) z < analyticOrderAt (deriv f) z := by
    rw [← hsecond]
    simpa only [add_comm] using ENat.lt_add_left hfinite2 (by norm_num : 0 < (1 : ℕ∞))
  exact (not_lt_of_ge hle) hlt

/-- A nontrivial analytic homogeneous second-order solution on a connected domain has
nonzero derivative at a zero where the coefficients are analytic. -/
theorem AnalyticOnNhd.deriv_ne_zero_of_eq_zero_of_deriv_deriv_eq
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {f p q : K → K} {U : Set K} (hf : AnalyticOnNhd K f U) (hU : IsPreconnected U)
    (hnontrivial : ∃ w ∈ U, f w ≠ 0) {z : K} (hz : z ∈ U)
    (hp : AnalyticAt K p z) (hq : AnalyticAt K q z)
    (hode : ∀ᶠ w in 𝓝 z, deriv (deriv f) w = p w * deriv f w + q w * f w)
    (hzero : f z = 0) : deriv f z ≠ 0 := by
  intro hd
  have hgerm := (hf z hz).eventuallyEq_zero_of_deriv_deriv_eq hp hq hode hzero hd
  have heq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz hgerm
  obtain ⟨w, hw, hfw⟩ := hnontrivial
  exact hfw (heq hw)
