/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.ErrorFunctions
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import DLMF.ErrorFunctions.Basic.Properties
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Inverse error functions (DLMF 7.17.1)

## Main definitions

* `Real.invErf`, `Real.invErfc`: the inverse error functions on `(-1, 1)` and `(0, 2)`
  (DLMF 7.17.1), with the junk value `0` outside these intervals.

## Main results

* `Real.invErf_spec`, `Real.invErfc_spec`: the inverse identities.
* `invErf_analyticAt`, `hasDerivAt_invErf`: analyticity and the derivative on `(-1, 1)`.
* `invErf_nonneg`: `inverf x ≥ 0` on `[0, 1)`.
* `Real.tendsto_invErfc_nhdsGT_zero`: `inverfc x → +∞` as `x → 0+`.

## Implementation notes

`Real.invErf` reuses TauCeti's real inverse error function (`Real.erf_erfInv`). The power
series and the asymptotic expansion of the inverse functions are in
`DLMF.ErrorFunctions.InverseGeneralized`.
-/

public noncomputable section
open Complex Filter Set
open scoped Real Topology
namespace DLMF.Confluent

/-- The inverse error function `inverf x` (DLMF 7.17.1): for `-1 < x < 1` the unique real `t` with
`erf t = x`. It is TauCeti's `Real.erfInv`, which takes the junk value `0` outside `(-1, 1)`
(`Real.invErf_of_notMem`). The wrapper gives the tag 7.17.E1 a home beside `Real.invErfc`. -/
@[expose,
  dlmf 7.17.E1]
def Real.invErf (x : ℝ) : ℝ :=
  _root_.Real.erfInv x

/-- `Real.invErf` is TauCeti's `Real.erfInv`. -/
theorem Real.invErf_def (x : ℝ) : Real.invErf x = _root_.Real.erfInv x := rfl

/-- Outside `(-1, 1)` the inverse error function takes the junk value `0`. -/
theorem Real.invErf_of_notMem {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) : Real.invErf x = 0 :=
  _root_.Real.erfInv_of_notMem hx

/-- The inverse complementary error function `inverfc x = inverf (1 - x)` (DLMF 7.17.1): for
`0 < x < 2` the unique real `t` with `erfc t = x`; outside `(0, 2)` it takes the junk value
`0`. -/
@[expose,
  dlmf 7.17.E1]
def Real.invErfc (x : ℝ) : ℝ :=
  Real.invErf (1 - x)

/-- The defining formula of `Real.invErfc`. -/
theorem Real.invErfc_def (x : ℝ) : Real.invErfc x = Real.invErf (1 - x) := rfl

/-- `erf (inverf x) = x` for `|x| < 1` (DLMF 7.17.1), from TauCeti's `Real.erf_erfInv`. -/
theorem Real.invErf_spec {x : ℝ} (hx : |x| < 1) :
    (erf (Real.invErf x)).re=x := by
  rw [erf_ofReal]
  simpa [Real.invErf] using _root_.Real.erf_erfInv (abs_lt.mp hx)

/-- `erfc (inverfc x) = x` for `0 < x < 2` (DLMF 7.17.1). -/
theorem Real.invErfc_spec {x : ℝ} (hx : 0 < x) (hx2 : x < 2) :
    (erfc (Real.invErfc x)).re=x := by
  have h : |1-x| < 1 := abs_lt.mpr (by constructor <;> linarith)
  have he := Real.invErf_spec h
  change (erfc (Real.invErf (1-x))).re=x
  change (1-erf (Real.invErf (1-x))).re=x
  simp only [Complex.sub_re, Complex.one_re, he]
  ring

/-- The inverse error function is real analytic on `(-1, 1)`. -/
theorem invErf_analyticAt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ Real.invErf x := by
  have hf : AnalyticAt ℝ TauCeti.Real.erf (_root_.Real.erfInv x) := by
    have h := (differentiable_erf_complex.analyticAt (_root_.Real.erfInv x : ℂ)).re_ofReal
    simpa only [erf_ofReal, Complex.ofReal_re] using h
  have hd : deriv TauCeti.Real.erf (_root_.Real.erfInv x) ≠ 0 := by
    rw [(TauCeti.Real.hasDerivAt_erf _).deriv]
    positivity
  have hcomp : AnalyticAt ℝ (_root_.Real.erfInv ∘ TauCeti.Real.erf) (_root_.Real.erfInv x) := by
    apply (analyticAt_id : AnalyticAt ℝ id (_root_.Real.erfInv x)).congr
    exact Eventually.of_forall fun y => (_root_.Real.erfInv_erf y).symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero hf hd).mp hcomp
  rw [_root_.Real.erf_erfInv hx] at h
  exact h.congr (Eventually.of_forall fun y => rfl)

/-- On `(-1, 1)`, `d/dx inverf x = (√π/2) e^{(inverf x)²}`. -/
theorem hasDerivAt_invErf {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.invErf (Real.sqrt π / 2 * Real.exp (Real.invErf x ^ 2)) x := by
  change HasDerivAt _root_.Real.erfInv _ x
  exact _root_.Real.hasDerivAt_erfInv hx

/-- `inverf x ≥ 0` for `0 ≤ x < 1`. -/
theorem invErf_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 ≤ Real.invErf x := by
  have h := _root_.Real.strictMonoOn_erfInv.monotoneOn
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num)
    (show x ∈ Ioo (-1 : ℝ) 1 from ⟨by linarith, hx1⟩) hx0
  simpa only [_root_.Real.erfInv_zero, Real.invErf] using h

/-- `inverfc x → +∞` as `x → 0+`. -/
theorem Real.tendsto_invErfc_nhdsGT_zero : Tendsto Real.invErfc (𝓝[>] (0 : ℝ)) atTop := by
  exact _root_.Real.tendsto_erfInv_nhdsLT_one.comp
    (show Tendsto (fun x : ℝ => 1-x) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) from
      tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : Continuous (fun x : ℝ => 1-x) := by fun_prop
          have ht : Tendsto (fun x : ℝ => 1-x) (𝓝 0) (𝓝 1) := by
            simpa only [sub_zero] using hc.tendsto (0 : ℝ)
          exact ht.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x hx; simp only [mem_Ioi] at hx;
           simp only [mem_Iio]; linarith⟩)

end DLMF.Confluent
