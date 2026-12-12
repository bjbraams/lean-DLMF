/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MeijerG
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMF.GeneralizedHypergeometric.MeijerGResidues
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGContourTransforms
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Generalized hypergeometric functions as Meijer G functions

DLMF 16.18.1 follows from the one-bottom-pole residue expansion and analytic
continuation. The dual formula uses the reflected logarithmic argument.
-/

public noncomputable section

open Complex Filter Set
open scoped Real Topology Nat

namespace DLMF.Hypergeometric

/-- Hypergeometric parameters as a Meijer G with first bottom parameter zero. -/
@[expose]
def meijerHypergeomData (A B : List ℂ) : MeijerGParameters :=
  ⟨A.map (fun a => 1-a),0::B.map (fun b => 1-b),1,A.length⟩

/-- The normalized G branch has the removable origin value supplied explicitly. -/
@[expose]
def meijerHypergeomBranch (A B : List ℂ) (z : ℂ) : ℂ :=
  if z=0 then 1 else gammaProduct (B:Multiset ℂ)/gammaProduct (A:Multiset ℂ)*
    meijerGLog (meijerHypergeomData A B) (Complex.log (-z))

/-- Regular upper parameters separate the two pole families of the hypergeometric kernel. -/
theorem valid_meijerHypergeomData {A B : List ℂ}
    (hA : LowerParametersRegular (A : Multiset ℂ)) : (meijerHypergeomData A B).Valid := by
  refine ⟨by simp [meijerHypergeomData, MeijerGParameters.q],
    by simp [meijerHypergeomData, MeijerGParameters.p], ?_⟩
  intro u hu v hv n he
  have hu' : u ∈ A.map (fun a : ℂ => 1 - a) := List.mem_of_mem_take hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu'
  have hv' : v = 0 := by simpa [meijerHypergeomData] using hv
  subst v
  exact hA a (Multiset.mem_coe.mpr ha) n (by linear_combination -he)

/-- The hypergeometric Meijer data have simple lower poles. -/
private theorem simpleBottom_meijerHypergeomData (A B : List ℂ) :
    (meijerHypergeomData A B).SimpleBottom := by
  intro i hi j hj hij
  have h₁ : i < 1 := hi
  have h₂ : j < 1 := hj
  exact False.elim (hij (by omega))

/-- The four factors in the single-residue coefficient of the hypergeometric kernel. -/
theorem meijerHypergeomData_residue_factors (A B : List ℂ) (w : ℂ) :
    let P := meijerHypergeomData A B
    meijerResidueUpper P 0 = (A : Multiset ℂ) ∧
      meijerResidueLower P 0 = (B : Multiset ℂ) ∧
      meijerResidueRegularCoeff P 0 w = gammaProduct (A : Multiset ℂ) ∧ meijerParity P = -1 := by
  let P := meijerHypergeomData A B
  have hA : meijerResidueUpper P 0 = (A : Multiset ℂ) := by
    simp [P, meijerResidueUpper, meijerHypergeomData, List.map_map]
  have hB : meijerResidueLower P 0 = (B : Multiset ℂ) := by
    simp [P, meijerResidueLower, meijerHypergeomData, List.map_map]
  have hC : meijerResidueRegularCoeff P 0 w = gammaProduct (A : Multiset ℂ) := by
    simp [P, meijerResidueRegularCoeff, meijerHypergeomData, gammaProduct, List.map_map,
      ← List.map_take, ← List.map_drop, Function.comp_def]
  have hSign : meijerParity P = -1 := by
    have he : (P.p : ℤ) - P.m - P.n = -1 := by
      simp [P, meijerHypergeomData, MeijerGParameters.p]
    rw [meijerParity, he, zpow_neg_one, inv_neg_one]
  exact ⟨hA, hB, hC, hSign⟩

/-- The residue expansion of the hypergeometric data reduces to the series at minus the
exponential. -/
private theorem meijerResidueExpansionLog_meijerHypergeomData (A B : List ℂ) (w : ℂ) :
    meijerResidueExpansionLog (meijerHypergeomData A B) w = gammaProduct (A : Multiset ℂ) *
      regularizedGeneralizedHypergeometric (A : Multiset ℂ) (B : Multiset ℂ) (-exp w) := by
  let P := meijerHypergeomData A B
  obtain ⟨hA, hB, hC, hSign⟩ := meijerHypergeomData_residue_factors A B w
  change meijerResidueExpansionLog P w = _
  rw [meijerResidueExpansionLog, show P.m = 1 from rfl, Finset.sum_range_one,
    hC, hA, hB, hSign, neg_one_mul]

/-- In the residue region the generalized series equals its logarithmic Meijer representation. -/
private theorem generalizedHypergeometric_eq_meijerGLog_of_residueRegion {A B : List ℂ}
    (hA : LowerParametersRegular (A : Multiset ℂ)) {w : ℂ}
    (hw : MeijerResidueRegion (meijerHypergeomData A B) w) :
    generalizedHypergeometric (A : Multiset ℂ) (B : Multiset ℂ) (-exp w) =
      gammaProduct (B : Multiset ℂ) / gammaProduct (A : Multiset ℂ) *
        meijerGLog (meijerHypergeomData A B) w := by
  rw [meijerG_regularized_residue_expansion (valid_meijerHypergeomData hA)
    (simpleBottom_meijerHypergeomData A B) hw, meijerResidueExpansionLog_meijerHypergeomData,
    generalizedHypergeometric]
  field_simp [gammaProduct_ne_zero hA]

/-- The open unit disk gives the residue region at the logarithm of the negated argument. -/
private theorem meijerResidueRegion_of_norm_lt_one {A B : List ℂ}
    (hcount : A.length ≤ B.length + 1) {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    MeijerResidueRegion (meijerHypergeomData A B) (log (-z)) := by
  unfold MeijerResidueRegion
  simp only [meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q, List.length_map,
    List.length_cons]
  rcases hcount.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, by omega, ?_⟩
    rw [log_re, norm_neg]
    exact Real.log_neg (norm_pos_iff.mpr hz₀) hz₁

/-- The Meijer branch recovers the hypergeometric series in the disk. -/
private theorem generalizedHypergeometric_eq_meijerHypergeomBranch_disk {A B : List ℂ}
    (hcount : A.length ≤ B.length + 1) (hA : LowerParametersRegular (A : Multiset ℂ))
    (hB : LowerParametersRegular (B : Multiset ℂ)) {z : ℂ} (hz₁ : ‖z‖ < 1) :
    generalizedHypergeometric (A : Multiset ℂ) (B : Multiset ℂ) z =
      meijerHypergeomBranch A B z := by
  by_cases hz₀ : z = 0
  · subst z
    simp only [meijerHypergeomBranch, ↓reduceIte]
    have hcard : (A : Multiset ℂ).card ≤ (B : Multiset ℂ).card + 1 := by simpa using hcount
    rw [← (hasSum_generalizedHypergeometric_of_norm_lt_one hcard hB (z := 0) (by simp)).tsum_eq,
      tsum_eq_single 0]
    · simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
    · intro k hk
      simp [zero_pow hk]
  · have H := generalizedHypergeometric_eq_meijerGLog_of_residueRegion hA
      (meijerResidueRegion_of_norm_lt_one hcount hz₀ hz₁)
    rw [exp_log (neg_ne_zero.mpr hz₀), neg_neg] at H
    simpa only [meijerHypergeomBranch, ite_eq_right hz₀] using H

/-- The logarithmic Meijer contour converges when the negated argument lies in the slit plane. -/
private theorem meijerHypergeomConvergesLog_of_slitPlane {A B : List ℂ}
    (hcount : A.length ≤ B.length + 1) (hA : LowerParametersRegular (A : Multiset ℂ))
    {z : ℂ} (hz : -z ∈ slitPlane) : MeijerGConvergesLog (meijerHypergeomData A B) (log (-z)) := by
  rcases hcount.lt_or_eq with h | h
  · exact meijerG_converges_of_region (valid_meijerHypergeomData hA) .rightLoop
      (Or.inl (by simpa [meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q] using h))
  · apply meijerG_converges_of_region (valid_meijerHypergeomData hA) .vertical
    simp only [MeijerGContourRegion, meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q,
      List.length_map, List.length_cons]
    refine ⟨by omega, ?_⟩
    have he : (1 : ℝ) + A.length - ((A.length : ℝ) + A.length) / 2 = 1 := by ring
    rw [← h, log_im, Nat.cast_one, he, one_mul]
    exact abs_arg_lt_pi_of_mem_slitPlane hz

/-- A point of the cut plane is inside the unit disk or its negative lies in the slit plane. -/
private theorem norm_lt_one_or_neg_mem_slitPlane {z : ℂ} (hz : z ∈ cutPlane) :
    ‖z‖ < 1 ∨ -z ∈ slitPlane := by
  by_cases h : -z ∈ slitPlane
  · exact Or.inr h
  · left
    have hZ : 0 ≤ z.re ∧ z.im = 0 := by
      simpa only [mem_slitPlane_iff, neg_re, neg_pos, neg_im, neg_ne_zero, not_or,
        not_lt, not_ne_iff] using h
    have h1 : z.re < 1 := by
      have H := mem_slitPlane_iff.mp (mem_cutPlane.mp hz)
      simpa [hZ.2, sub_pos] using H
    have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hZ.2.symm)
    rwa [← he, norm_real, Real.norm_eq_abs, abs_of_nonneg hZ.1]

/-- The generalized function agrees with the Meijer branch on the slit domain. -/
private theorem generalizedHypergeometric_eq_meijerHypergeomBranch_slit {A B : List ℂ}
    (hcount : A.length ≤ B.length + 1) (hA : LowerParametersRegular (A : Multiset ℂ))
    (hB : LowerParametersRegular (B : Multiset ℂ)) {z : ℂ} (hz : -z ∈ slitPlane) :
    generalizedHypergeometric (A : Multiset ℂ) (B : Multiset ℂ) z =
      meijerHypergeomBranch A B z := by
  let P := meijerHypergeomData A B
  let S : Set ℂ := {u | -u ∈ slitPlane}
  let F := generalizedHypergeometric (A : Multiset ℂ) (B : Multiset ℂ)
  let G (u : ℂ) := gammaProduct (B : Multiset ℂ) / gammaProduct (A : Multiset ℂ) *
    meijerGLog P (log (-u))
  have hS : IsOpen S := isOpen_slitPlane.preimage continuous_neg
  have hpre : IsPreconnected S := by
    have he : S = (fun u : ℂ => -u) '' slitPlane := by
      ext u
      constructor
      · intro hu
        exact ⟨-u, hu, neg_neg _⟩
      · rintro ⟨v, hv, rfl⟩
        simpa [S] using hv
    rw [he]
    have H := (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected
    exact H.isPreconnected.image _ continuous_neg.continuousOn
  have hScut : S ⊆ cutPlane := by
    intro u hu
    apply mem_cutPlane.mpr
    rcases mem_slitPlane_iff.mp hu with hr | hi
    · left
      simp only [neg_re] at hr
      simp only [sub_re, one_re]
      linarith
    · right
      simpa only [neg_im, neg_ne_zero, sub_im, one_im, zero_sub] using hi
  have hF : AnalyticOnNhd ℂ F S :=
    (analyticOnNhd_generalizedHypergeometric_cutPlane (by simpa using hcount)).mono hScut
  have hG : AnalyticOnNhd ℂ G S := by
    intro u hu
    have hc := meijerHypergeomConvergesLog_of_slitPlane hcount hA hu
    have hMeijer := analyticOnNhd_meijerGLog P (valid_meijerHypergeomData hA) _ hc
    have hLog : AnalyticAt ℂ (fun v : ℂ => log (-v)) u :=
      (analyticAt_clog hu).comp (f := fun v : ℂ => -v) analyticAt_id.neg
    exact analyticAt_const.mul (hMeijer.comp (f := fun v : ℂ => log (-v)) hLog)
  let u₀ : ℂ := -((1 / 2 : ℝ) : ℂ)
  have hu₀ : u₀ ∈ S := by
    change -(-((1 / 2 : ℝ) : ℂ)) ∈ slitPlane
    rw [neg_neg]
    exact ofReal_mem_slitPlane.mpr (by norm_num)
  have hu₁ : ‖u₀‖ < 1 := by norm_num [u₀, norm_real, Real.norm_eq_abs]
  have hBranch {u : ℂ} (hu : u ∈ S) : meijerHypergeomBranch A B u = G u := by
    rw [meijerHypergeomBranch, ite_eq_right (neg_ne_zero.mp (slitPlane_ne_zero hu))]
  have hNear : F =ᶠ[𝓝 u₀] G := by
    filter_upwards [hS.mem_nhds hu₀, (isOpen_lt continuous_norm continuous_const).mem_nhds hu₁]
      with u huS huB
    exact (generalizedHypergeometric_eq_meijerHypergeomBranch_disk hcount hA hB huB).trans
      (hBranch huS)
  exact (hF.eqOn_of_preconnected_of_eventuallyEq hG hpre hu₀ hNear hz).trans (hBranch hz).symm

/-- DLMF 16.18.1: for `p ≤ q + 1`, regular parameters and `z ∈ ℂ ∖ [1, ∞)`, `pFq(a; b; z)` is the
corresponding Meijer G function (`meijerHypergeomBranch A B z`), the Gamma-normalized
`G^{1,p}_{p,q+1}(-z; 1 - a; 0, 1 - b)`. -/
@[dlmf 16.18.E1]
theorem generalizedHypergeometric_meijerG (A B : List ℂ) (hcount : A.length≤B.length+1)
    (hA : LowerParametersRegular (A:Multiset ℂ)) (hB : LowerParametersRegular (B:Multiset ℂ))
    {z : ℂ} (hz : z∈cutPlane) : generalizedHypergeometric (A:Multiset ℂ) (B:Multiset ℂ)
        z=meijerHypergeomBranch A B z := by
  rcases norm_lt_one_or_neg_mem_slitPlane hz with h | h
  · exact generalizedHypergeometric_eq_meijerHypergeomBranch_disk hcount hA hB h
  · exact generalizedHypergeometric_eq_meijerHypergeomBranch_slit hcount hA hB h

/-- The dual G uses the inverse logarithmic sheet, avoiding a principal-log bank mismatch. -/
@[dlmf 16.18.E1]
theorem generalizedHypergeometric_meijerG_dual (A B : List ℂ) (hcount : A.length≤B.length+1)
    (hA : LowerParametersRegular (A:Multiset ℂ)) (hB : LowerParametersRegular (B:Multiset ℂ))
    {z : ℂ} (hz : z∈cutPlane) (hz0 : z≠0) :
    generalizedHypergeometric (A:Multiset ℂ) (B:Multiset ℂ) z=gammaProduct
        (B:Multiset ℂ)/gammaProduct (A:Multiset ℂ)*
      meijerGLog (meijerHypergeomData A B).dual (-Complex.log (-z)) := by
  have h : MeijerGConvergesLog (meijerHypergeomData A B) (log (-z)) := by
    rcases norm_lt_one_or_neg_mem_slitPlane hz with h | h
    · exact meijerG_converges_of_region (valid_meijerHypergeomData hA) .rightLoop
        (meijerResidueRegion_of_norm_lt_one hcount hz0 h)
    · exact meijerHypergeomConvergesLog_of_slitPlane hcount hA h
  have hdu := meijerGHasValueLog_dual (w := -log (-z))
    (by simpa only [neg_neg] using meijerGLog_has_value h)
  rw [generalizedHypergeometric_meijerG A B hcount hA hB hz, meijerHypergeomBranch,
    ite_eq_right hz0, meijerGLog_eq_of_value hdu]

end DLMF.Hypergeometric
