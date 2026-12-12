/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.MeijerGEquation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.PathContinuation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.ODE.Complex.System

/-!
# Fundamental systems for the Meijer G equation

The simple-residue frame is nondegenerate on the left logarithmic half-plane.
Its jets, after removing each column's power factor, approach a Vandermonde matrix.
-/

public noncomputable section

open Complex Filter Finset Polynomial Set
open scoped Real Topology Matrix

namespace DLMF.Hypergeometric

/-- The jth displayed G-solution, with the jth bottom parameter moved to the first position. -/
@[expose,
  dlmf 16.21.E2]
def meijerFundamentalTerm (P : MeijerGParameters) (j : ℕ) (w : ℂ) : ℂ :=
  meijerGLog ⟨P.a,P.b[j]!::P.b.eraseIdx j,1,P.p⟩
    (w+(((P.p:ℤ)-P.m-P.n-1:ℤ):ℂ)*π*I)

/-- Full generic hypotheses for the displayed G-frame. Resonance is handled by limits below. -/
@[expose]
def MeijerGenericFrame (P : MeijerGParameters) : Prop :=
  P.p≤P.q ∧ 0<P.q ∧
  (∀ j<P.q,∀ k<P.q,j≠k→∀ r : ℤ,P.b[j]!-P.b[k]!≠r) ∧
  (∀ a∈P.a,∀ b∈P.b,∀ k : ℕ,a-b≠(k:ℂ)+1)

/-- Characteristic polynomial of the differential operator in logarithmic coordinates. -/
private def logOperatorPoly (A : List ℂ) : ℂ[X] := (A.map fun a => X - C a).prod

/-- The logarithmic operator polynomial is monic. -/
private theorem monic_logOperatorPoly (A : List ℂ) : (logOperatorPoly A).Monic := by
  induction A with
  | nil => exact monic_one
  | cons a A ih => exact (monic_X_sub_C a).mul ih

/-- Degree of the operator polynomial. -/
private theorem natDegree_logOperatorPoly (A : List ℂ) :
    (logOperatorPoly A).natDegree = A.length := by
  induction A with
  | nil => simp [logOperatorPoly]
  | cons a A ih =>
    change ((X - C a) * logOperatorPoly A).natDegree = A.length + 1
    rw [(monic_X_sub_C a).natDegree_mul (monic_logOperatorPoly A), natDegree_X_sub_C, ih, add_comm]

/-- Leading coefficient at the parameter list length. -/
private theorem coeff_logOperatorPoly_length (A : List ℂ) :
    (logOperatorPoly A).coeff A.length = 1 := by
  rw [← natDegree_logOperatorPoly A]
  exact (monic_logOperatorPoly A).coeff_natDegree

/-- Permuting parameters preserves the operator polynomial. -/
private theorem logOperatorPoly_eq_of_perm {A B : List ℂ} (h : A.Perm B) :
    logOperatorPoly A = logOperatorPoly B := (h.map _).prod_eq

/-- Analyticity of all iterated derivatives. -/
private theorem analyticOnNhd_iteratedDeriv {D : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (n : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv n f) D := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Express the logarithmic operator as a sum of derivatives. -/
private theorem logOperator_eq_sum {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (A : List ℂ) {w : ℂ} (hw : w ∈ D) :
    meijerLogOperator A f w = ∑ k ∈ range (A.length + 1),
      (logOperatorPoly A).coeff k * iteratedDeriv k f w := by
  induction A generalizing w with
  | nil => simp [logOperatorPoly, meijerLogOperator]
  | cons a A ih =>
    let P := logOperatorPoly A
    let F (z : ℂ) := ∑ k ∈ range (A.length + 1), P.coeff k * iteratedDeriv k f z
    have he : meijerLogOperator A f =ᶠ[𝓝 w] F := by
      filter_upwards [hD.mem_nhds hw] with z hz
      exact ih hz
    have hF : HasDerivAt F
        (∑ k ∈ range (A.length + 1), P.coeff k * iteratedDeriv (k + 1) f w) w := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      rw [iteratedDeriv_succ]
      exact ((analyticOnNhd_iteratedDeriv hf k w hw).differentiableAt.hasDerivAt).const_mul _
    have hd := (hF.congr_of_eventuallyEq he).deriv
    have hz : P.coeff (A.length + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simp [P, natDegree_logOperatorPoly])
    change deriv (meijerLogOperator A f) w - a * meijerLogOperator A f w =
      ∑ k ∈ range (A.length + 1 + 1), ((X - C a) * P).coeff k * iteratedDeriv k f w
    rw [hd, ih hw, sub_mul]
    simp only [coeff_sub, sub_mul, sum_sub_distrib]
    congr 1
    · have hsum := sum_range_succ' (fun k => (X * P).coeff k * iteratedDeriv k f w)
        (A.length + 1)
      rw [hsum]
      simp only [coeff_X_mul, coeff_X_mul_zero, zero_mul, add_zero]
    · rw [sum_range_succ (f := fun k => (C a * P).coeff k * iteratedDeriv k f w)]
      simp only [coeff_C_mul, hz, mul_zero, zero_mul, add_zero, Finset.mul_sum, mul_assoc]
      rfl

/-- Index the operator expansion by a finite range. -/
private theorem logOperator_eq_sum_range {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (A : List ℂ) {q : ℕ} (hA : A.length ≤ q) {w : ℂ} (hw : w ∈ D) :
    meijerLogOperator A f w = ∑ k ∈ range (q + 1),
      (logOperatorPoly A).coeff k * iteratedDeriv k f w := by
  rw [logOperator_eq_sum hD hf _ hw]
  exact sum_subset (range_mono (Nat.succ_le_succ hA)) fun k _ hk => by
    have hdeg : (logOperatorPoly A).natDegree < k := by
      rw [natDegree_logOperatorPoly]
      exact Nat.lt_of_succ_le (Nat.le_of_not_gt fun h => hk (mem_range.mpr h))
    rw [coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]

/-- Operator invariance under parameter permutation and translation of the argument. -/
private theorem logOperator_congr_add_perm {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) {A B : List ℂ} (hAB : A.Perm B) (c : ℂ) {w : ℂ}
    (hw : w + c ∈ D) :
    meijerLogOperator A (fun z => f (z + c)) w = meijerLogOperator B f (w + c) := by
  let E := (fun z : ℂ => z + c) ⁻¹' D
  have hE : IsOpen E := hD.preimage (continuous_id.add continuous_const)
  have he : AnalyticOnNhd ℂ (fun z => f (z + c)) E :=
    fun z hz => (hf (z + c) hz).comp (f := fun z : ℂ => z + c) (analyticAt_id.add analyticAt_const)
  rw [logOperator_eq_sum hE he A (show w ∈ E from hw), logOperator_eq_sum hD hf B hw,
    hAB.length_eq, logOperatorPoly_eq_of_perm hAB]
  exact sum_congr rfl fun k _ => by rw [iteratedDeriv_comp_add_const]

/-- Companion matrix for the logarithmic differential equation. -/
private def logJetMatrix (q : ℕ) (A B : ℂ[X]) (σ z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => if i.val + 1 < q then if j.val = i.val + 1 then 1 else 0 else
    (σ * exp z * A.coeff j.val - B.coeff j.val) / (B.coeff q - σ * exp z * A.coeff q)

/-- Vector of derivatives in logarithmic coordinates. -/
private def logJet (q : ℕ) (f : ℂ → ℂ) (z : ℂ) (i : Fin q) : ℂ := iteratedDeriv i.val f z

/-- Analyticity of the companion matrix entries. -/
private theorem logJetMatrix_analyticAt (q : ℕ) (A B : ℂ[X]) (σ : ℂ) {z : ℂ}
    (h : B.coeff q - σ * exp z * A.coeff q ≠ 0) (i j : Fin q) :
    AnalyticAt ℂ (fun z => logJetMatrix q A B σ z i j) z := by
  unfold logJetMatrix
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (((analyticAt_const.mul analyticAt_cexp).mul analyticAt_const).sub analyticAt_const).div
      (analyticAt_const.sub ((analyticAt_const.mul analyticAt_cexp).mul analyticAt_const)) h

/-- Nonvanishing of the highest derivative coefficient. -/
private theorem coefficient_log_ode_ne_zero {P : MeijerGParameters} (hpq : P.p ≤ P.q) {w : ℂ}
    (hw : w.re < 0) :
    (logOperatorPoly P.b).coeff P.q - meijerParity P * exp w *
      (logOperatorPoly (P.a.map (· - 1))).coeff P.q ≠ 0 := by
  have hB : (logOperatorPoly P.b).coeff P.q = 1 := coeff_logOperatorPoly_length _
  rw [hB]
  rcases hpq.lt_or_eq with h | h
  · have hA : (logOperatorPoly (P.a.map (· - 1))).coeff P.q = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_logOperatorPoly, List.length_map])
    simp [hA]
  · have hA : (logOperatorPoly (P.a.map (· - 1))).coeff P.q = 1 := by
      have hlen : (P.a.map (· - 1)).length = P.p := List.length_map _
      rw [← h, ← hlen, coeff_logOperatorPoly_length]
    rw [hA, mul_one]
    intro he
    have heq := congrArg norm (sub_eq_zero.mp he)
    have hlt : Real.exp w.re < 1 := Real.exp_lt_one_iff.mpr hw
    simp only [norm_one, norm_mul, meijerParity, norm_exp, norm_zpow, norm_neg, _root_.one_zpow,
      one_mul] at heq
    linarith

/-- The companion matrix shifts successive jet entries. -/
private theorem logJetMatrix_mulVec_succ {q : ℕ} (A B : ℂ[X]) (σ z : ℂ) (Y : Fin q → ℂ)
    (i : Fin q) (hi : i.val + 1 < q) :
    (logJetMatrix q A B σ z *ᵥ Y) i = Y ⟨i.val + 1, hi⟩ := by
  change ∑ j : Fin q, logJetMatrix q A B σ z i j * Y j = _
  simp only [logJetMatrix, hi, ite_true, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
  · simp
  · intro j _ hj
    exact ite_eq_right fun hj' => hj (Fin.ext hj')
  · simp

/-- Separate the highest derivative from the finite operator sum. -/
private theorem logOperator_eq_sum_fin_plus_top {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (A : List ℂ) {q : ℕ} (hA : A.length ≤ q) {z : ℂ} (hz : z ∈ D) :
    meijerLogOperator A f z = (∑ j : Fin q, (logOperatorPoly A).coeff j.val * logJet q f z j) +
      (logOperatorPoly A).coeff q * iteratedDeriv q f z := by
  rw [logOperator_eq_sum_range hD hf A hA hz, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- A solution jet satisfies the companion differential system. -/
private theorem hasDerivAt_logJet_of_solution {P : MeijerGParameters} (hpq : P.p ≤ P.q)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z : ℂ | z.re < 0}) {z : ℂ} (hz : z.re < 0)
    (hEq : MeijerLogEquation P f z) :
    HasDerivAt (logJet P.q f)
      (logJetMatrix P.q (logOperatorPoly (P.a.map (· - 1))) (logOperatorPoly P.b)
        (meijerParity P) z *ᵥ logJet P.q f z) z := by
  let A := logOperatorPoly (P.a.map (· - 1))
  let B := logOperatorPoly P.b
  let c := meijerParity P * exp z
  have hD : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
  have ha : (P.a.map (· - 1)).length ≤ P.q := by
    simpa only [List.length_map, MeijerGParameters.p] using hpq
  have hb : P.b.length ≤ P.q := le_rfl
  rw [MeijerLogEquation, logOperator_eq_sum_fin_plus_top hD hf _ ha hz,
    logOperator_eq_sum_fin_plus_top hD hf _ hb hz] at hEq
  have hlin : (∑ j : Fin P.q, (c * A.coeff j.val - B.coeff j.val) * logJet P.q f z j) =
      (B.coeff P.q - c * A.coeff P.q) * iteratedDeriv P.q f z := by
    simp only [A, B, c, sub_mul, sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination hEq
  apply hasDerivAt_pi.mpr
  intro i
  have he : (logJetMatrix P.q A B (meijerParity P) z *ᵥ logJet P.q f z) i =
      iteratedDeriv (i.val + 1) f z := by
    change ∑ j : Fin P.q, logJetMatrix P.q A B (meijerParity P) z i j * logJet P.q f z j = _
    by_cases hi : i.val + 1 < P.q
    · exact logJetMatrix_mulVec_succ A B (meijerParity P) z (logJet P.q f z) i hi
    · have hLast : i.val + 1 = P.q := by omega
      simp only [logJetMatrix, hLast, lt_irrefl, ite_false, div_mul_eq_mul_div, ← Finset.sum_div,
        ← show c = meijerParity P * exp z from rfl, hlin]
      exact mul_div_cancel_left₀ _ (coefficient_log_ode_ne_zero hpq hz)
  rw [he, iteratedDeriv_succ]
  exact (analyticOnNhd_iteratedDeriv hf i.val z hz).differentiableAt.hasDerivAt

/-- Move the selected lower parameter to the front for one frame element. -/
private def frameParameters (P : MeijerGParameters) (j : Fin P.q) : MeijerGParameters :=
  ⟨P.a, P.b[j.val]! :: P.b.eraseIdx j.val, 1, P.p⟩

/-- Imaginary logarithmic translation for the chosen frame. -/
private def frameOffset (P : MeijerGParameters) : ℂ :=
  (((P.p : ℤ) - P.m - P.n - 1 : ℤ) : ℂ) * π * I

/-- The frame translation has zero real part. -/
private theorem frameOffset_re (P : MeijerGParameters) : (frameOffset P).re = 0 := by
  simp [frameOffset, mul_re, mul_im]

/-- Frame parameters preserve the upper count. -/
@[simp] private theorem frameParameters_p (P : MeijerGParameters) (j : Fin P.q) :
    (frameParameters P j).p = P.p := rfl

/-- Frame parameters preserve the lower count. -/
@[simp] private theorem frameParameters_q (P : MeijerGParameters) (j : Fin P.q) :
    (frameParameters P j).q = P.q := by
  simpa only [frameParameters, MeijerGParameters.q, List.length_cons] using
    List.length_eraseIdx_add_one (l := P.b) j.isLt

/-- Reordering the lower parameters preserves their multiset. -/
private theorem frameParameters_bottom_perm (P : MeijerGParameters) (j : Fin P.q) :
    (frameParameters P j).b.Perm P.b := by
  simpa only [frameParameters, getElem!_pos P.b j.val j.isLt] using
    List.getElem_cons_eraseIdx_perm (l := P.b) j.isLt

/-- Validity of the frame parameters. -/
private theorem valid_frameParameters {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) : (frameParameters P j).Valid := by
  refine ⟨by change 1 ≤ (frameParameters P j).q; rw [frameParameters_q]; exact hg.2.1,
    le_rfl, ?_⟩
  intro a ha b hb k
  have ha' : a ∈ P.a := List.mem_of_mem_take ha
  have he : b = P.b[j.val]! := by simpa [frameParameters] using hb
  rw [he, getElem!_pos P.b j.val j.isLt]
  exact hg.2.2.2 a ha' _ (List.getElem_mem _) k

/-- Simplicity of the lower poles in the reordered frame. -/
private theorem simpleBottom_frameParameters (P : MeijerGParameters) (j : Fin P.q) :
    (frameParameters P j).SimpleBottom := by
  intro i hi k hk h
  have hi' : i < 1 := hi
  have hk' : k < 1 := hk
  exact False.elim (h (by omega))

/-- Residue expansion region for the frame. -/
private theorem residueRegion_frameParameters {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) {u : ℂ} (hu : u.re < 0) : MeijerResidueRegion (frameParameters P j) u := by
  simp only [MeijerResidueRegion, frameParameters_p, frameParameters_q]
  rcases hg.1.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h.symm ▸ hg.2.1, hu⟩

/-- Parity factor of the reordered parameters. -/
private theorem parity_frameParameters (P : MeijerGParameters) (j : Fin P.q) :
    meijerParity (frameParameters P j) = -1 := by
  rw [meijerParity, frameParameters_p]
  change (-1 : ℂ) ^ ((P.p : ℤ) - 1 - P.p) = -1
  rw [show (P.p : ℤ) - 1 - P.p = -1 by ring, zpow_neg_one, inv_neg_one]

/-- Evaluate the exponential of the frame translation. -/
private theorem exp_frameOffset (P : MeijerGParameters) (hP : P.Valid) :
    -exp (frameOffset P) = meijerParity P := by
  have he : (P.p : ℤ) - P.m - P.n - 1 = ((P.p - P.n : ℕ) : ℤ) - P.m - 1 := by
    have := hP.2.1
    omega
  let n : ℤ := ((P.p - P.n : ℕ) : ℤ) - P.m - 1
  have h : exp (frameOffset P) = (-1 : ℂ) ^ n := by
    rw [frameOffset, he]
    change exp ((n : ℂ) * π * I) = _
    rw [mul_assoc, exp_int_mul, exp_pi_mul_I]
  have hn : 1 + n = (P.p : ℤ) - P.m - P.n := by dsimp only [n]; omega
  calc
    -exp (frameOffset P) = (-1 : ℂ) ^ (1 : ℤ) * (-1 : ℂ) ^ n := by rw [h, zpow_one, neg_one_mul]
    _ = _ := by rw [← zpow_add₀ (by norm_num), hn, meijerParity]

/-- Analyticity of the translated logarithmic Meijer function. -/
private theorem analyticOnNhd_frameMeijerLog {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) : AnalyticOnNhd ℂ (meijerGLog (frameParameters P j)) {z : ℂ | z.re < 0} := by
  have hQ := valid_frameParameters hg j
  refine (analyticOnNhd_meijerGLog _ hQ).mono fun u hu => ?_
  exact meijerG_converges_of_region hQ .rightLoop (residueRegion_frameParameters hg j hu)

/-- Each frame element solves the differential equation. -/
private theorem frame_solution_on {P : MeijerGParameters} (hP : P.Valid) (hg : MeijerGenericFrame P)
    (j : Fin P.q) : AnalyticOnNhd ℂ (meijerFundamentalTerm P j.val) {z : ℂ | z.re < 0} ∧
      ∀ w : ℂ, w.re < 0 → MeijerLogEquation P (meijerFundamentalTerm P j.val) w := by
  let Q := frameParameters P j
  let c := frameOffset P
  let D := {z : ℂ | z.re < 0}
  have hD : IsOpen D := isOpen_lt continuous_re continuous_const
  have hc : c.re = 0 := frameOffset_re P
  have hD' (u : ℂ) (hu : u ∈ D) : u + c ∈ D := by
    change (u + c).re < 0
    rwa [add_re, hc, add_zero]
  have hG := analyticOnNhd_frameMeijerLog hg j
  refine ⟨fun u hu => (hG (u + c) (hD' u hu)).comp (f := fun u : ℂ => u + c)
    (analyticAt_id.add analyticAt_const), fun w hw => ?_⟩
  have hw' := hD' w hw
  have hConv := meijerG_converges_of_region (valid_frameParameters hg j) .rightLoop
    (residueRegion_frameParameters hg j hw')
  have hO := meijerG_log_ode hConv
  have hPerm : P.b.Perm Q.b := (frameParameters_bottom_perm P j).symm
  have hPhase : meijerParity Q * exp (w + c) = meijerParity P * exp w := by
    rw [parity_frameParameters, exp_add]
    calc
      _ = -exp (frameOffset P) * exp w := by dsimp only [c]; ring
      _ = _ := by rw [exp_frameOffset P hP]
  change MeijerLogEquation P (fun z => meijerGLog Q (z + c)) w
  rw [MeijerLogEquation, logOperator_congr_add_perm hD hG (List.Perm.refl _) c hw',
    logOperator_congr_add_perm hD hG hPerm c hw', ← hPhase]
  exact hO

/-- Upper parameters of the frame residue series. -/
private def frameUpper (P : MeijerGParameters) (j : Fin P.q) : Multiset ℂ :=
  meijerResidueUpper (frameParameters P j) 0

/-- Lower parameters of the frame residue series. -/
private def frameLower (P : MeijerGParameters) (j : Fin P.q) : Multiset ℂ :=
  meijerResidueLower (frameParameters P j) 0

/-- Regularized hypergeometric factor in a frame element. -/
private def frameHG (P : MeijerGParameters) (j : Fin P.q) : ℂ → ℂ :=
  regularizedGeneralizedHypergeometric (frameUpper P j) (frameLower P j)

/-- Scalar coefficient in the frame residue expansion. -/
private def frameCoefficient (P : MeijerGParameters) (j : Fin P.q) : ℂ :=
  meijerResidueRegularCoeff (frameParameters P j) 0 (frameOffset P)

/-- Express a logarithmic frame element by its residue series. -/
private theorem frame_log_residue_eq {P : MeijerGParameters} (hP : P.Valid)
    (hg : MeijerGenericFrame P) (j : Fin P.q) {w : ℂ} (hw : w.re < 0) :
    meijerFundamentalTerm P j.val w =
      frameCoefficient P j * exp (P.b[j.val]! * w) * frameHG P j (meijerParity P * exp w) := by
  let Q := frameParameters P j
  let c := frameOffset P
  have hw' : (w + c).re < 0 := by
    rwa [add_re, frameOffset_re P, add_zero]
  have hPhase : meijerParity Q * exp (w + c) = meijerParity P * exp w := by
    rw [parity_frameParameters, exp_add]
    calc
      _ = -exp (frameOffset P) * exp w := by dsimp only [c]; ring
      _ = _ := by rw [exp_frameOffset P hP]
  change meijerGLog Q (w + c) = _
  rw [meijerG_regularized_residue_expansion (valid_frameParameters hg j)
    (simpleBottom_frameParameters P j) (residueRegion_frameParameters hg j hw'),
    meijerResidueExpansionLog, show Q.m = 1 from rfl, Finset.sum_range_one, hPhase]
  have hC (u : ℂ) : meijerResidueRegularCoeff Q 0 u =
      (P.a.map fun a => Gamma (1 + P.b[j.val]! - a)).prod * exp (P.b[j.val]! * u) := by
    simp [Q, meijerResidueRegularCoeff, frameParameters, MeijerGParameters.p]
  rw [hC, frameCoefficient, hC, mul_add, exp_add]
  simp only [frameHG, frameUpper, frameLower, c]
  ring

/-- Number of upper frame parameters. -/
private theorem frameUpper_card (P : MeijerGParameters) (j : Fin P.q) :
    (frameUpper P j).card = P.p := by
  simp [frameUpper, meijerResidueUpper, frameParameters, MeijerGParameters.p]

/-- Number of lower frame parameters. -/
private theorem frameLower_card (P : MeijerGParameters) (j : Fin P.q) :
    (frameLower P j).card + 1 = P.q := by
  simpa [frameLower, meijerResidueLower, frameParameters, MeijerGParameters.q] using
    List.length_eraseIdx_add_one (l := P.b) j.isLt

/-- The frame has distinct lower exponents. -/
private theorem nodup_frameBottom {P : MeijerGParameters} (hg : MeijerGenericFrame P) :
    P.b.Nodup := by
  refine List.nodup_iff_eq_of_getElem_eq.mpr fun i j hi hj h => ?_
  by_contra he
  exact hg.2.2.1 i hi j hj he 0 (by rw [getElem!_pos P.b i hi, getElem!_pos P.b j hj,
    h, sub_self, Int.cast_zero])

/-- Regularity of the lower hypergeometric parameters. -/
private theorem frameLower_regular {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) : LowerParametersRegular (frameLower P j) := by
  intro x hx n hn
  have hx' : x ∈ (P.b.eraseIdx j.val).map (fun b => 1 + P.b[j.val]! - b) := by
    simpa [frameLower, meijerResidueLower, frameParameters] using hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx'
  have hN := ((frameParameters_bottom_perm P j).nodup_iff.mpr (nodup_frameBottom hg))
  have hne : b ≠ P.b[j.val]! := fun he => (List.nodup_cons.mp hN).1 (he ▸ hb)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((List.eraseIdx_sublist _ _).subset hb)
  have hij : i ≠ j.val := by
    intro he
    apply hne
    rw [getElem!_pos P.b j.val j.isLt]
    subst i
    rfl
  apply hg.2.2.1 i hi j.val j.isLt hij ((n : ℤ) + 1)
  rw [getElem!_pos P.b i hi]
  push_cast
  linear_combination -hn

/-- The frame series has nonzero constant term. -/
private theorem frameHG_zero_ne_zero {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) : frameHG P j 0 ≠ 0 := by
  have h := gammaProduct_ne_zero (frameLower_regular hg j)
  have he : frameHG P j 0 = (gammaProduct (frameLower P j))⁻¹ := by
    rw [frameHG, regularizedGeneralizedHypergeometric_eq_series (by simp : ‖(0 : ℂ)‖ < 1),
      regularizedHGFun_zero, regularizedHGFunCoeff]
    simp [gammaProduct]
  rw [he]
  exact inv_ne_zero h

/-- The frame residue coefficient is nonzero. -/
private theorem frameCoefficient_ne_zero {P : MeijerGParameters} (hg : MeijerGenericFrame P)
    (j : Fin P.q) : frameCoefficient P j ≠ 0 := by
  have hA : LowerParametersRegular (frameUpper P j) := by
    intro x hx n hn
    have hx' : x ∈ P.a.map (fun a => 1 + P.b[j.val]! - a) := by
      simpa [frameUpper, meijerResidueUpper, frameParameters] using hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
    have hb : P.b[j.val]! ∈ P.b := by rw [getElem!_pos P.b j.val j.isLt]; exact List.getElem_mem _
    exact hg.2.2.2 a ha P.b[j.val]! hb n (by linear_combination -hn)
  have h := gammaProduct_ne_zero hA
  have he : frameCoefficient P j = gammaProduct (frameUpper P j) *
      exp (P.b[j.val]! * frameOffset P) := by
    simp [frameCoefficient, meijerResidueRegularCoeff, frameUpper, meijerResidueUpper,
      frameParameters, MeijerGParameters.p, gammaProduct, List.map_map, Function.comp_def]
  rw [he]
  exact mul_ne_zero h (exp_ne_zero _)

/-- Analyticity of the regularized frame series. -/
private theorem frameHG_analyticOnNhd {P : MeijerGParameters} (hpq : P.p ≤ P.q) (j : Fin P.q) :
    AnalyticOnNhd ℂ (frameHG P j) {z : ℂ | ‖z‖ < 1} := by
  let A := frameUpper P j
  let B := frameLower P j
  have hAB : A.card ≤ B.card + 1 := by
    rw [frameUpper_card, frameLower_card]
    exact hpq
  change AnalyticOnNhd ℂ (regularizedGeneralizedHypergeometric A B) {z : ℂ | ‖z‖ < 1}
  rcases hAB.lt_or_eq with h | h
  · have h' : A.card ≤ B.card := by omega
    have he := funext (regularizedGeneralizedHypergeometric_of_card_ne h.ne)
    rw [he]
    exact (Complex.analyticOnNhd_regularizedHGFun_of_card_le h').mono (subset_univ _)
  · exact (analyticOnNhd_regularizedGeneralizedHypergeometric h).mono
      fun z hz => mem_cutPlane_of_norm_lt_one hz

/-- Euler operator shifted by a scalar b. -/
private def shiftedEuler (b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := b * f z + z * deriv f z

/-- Repeated shifted Euler differentiation preserves analyticity. -/
private theorem analyticOnNhd_shiftedEuler_iterate {D : Set ℂ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f D) (b : ℂ) (n : ℕ) : AnalyticOnNhd ℂ ((shiftedEuler b)^[n] f) D := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (analyticOnNhd_const.mul ih).add (analyticOnNhd_id.mul ih.deriv)

/-- Evaluate iterates of the shifted Euler operator at zero. -/
private theorem shiftedEuler_iterate_zero (b : ℂ) (g : ℂ → ℂ) (n : ℕ) :
    ((shiftedEuler b)^[n] g) 0 = b ^ n * g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftedEuler, zero_mul, add_zero, ih, pow_succ']
    ring

/-- The phased exponential lies inside the unit disk. -/
private theorem norm_meijerPhase_exp_lt_one {P : MeijerGParameters} {w : ℂ} (hw : w.re < 0) :
    ‖meijerParity P * exp w‖ < 1 := by
  simpa only [norm_mul, meijerParity, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_exp]
    using Real.exp_lt_one_iff.mpr hw

/-- Differentiate an exponential times a function of the exponential. -/
private theorem hasDerivAt_exp_mul_comp_cexp {b σ C : ℂ} {w : ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g (σ * exp w)) :
    HasDerivAt (fun z => C * exp (b * z) * g (σ * exp z))
      (C * exp (b * w) * shiftedEuler b g (σ * exp w)) w := by
  have he := (((hasDerivAt_id w).const_mul b).cexp).const_mul C
  have hX : HasDerivAt (fun z => σ * exp z) (σ * exp w) w := (Complex.hasDerivAt_exp w).const_mul σ
  have hg' := hg.differentiableAt.hasDerivAt.comp w hX
  convert he.mul hg' using 1
  · rfl
  · simp only [id_eq, shiftedEuler, Function.comp_apply]
    ring

/-- Express frame derivatives by shifted Euler operators. -/
private theorem iteratedDeriv_frame_term {P : MeijerGParameters} (hP : P.Valid)
    (hg : MeijerGenericFrame P) (j : Fin P.q) (n : ℕ) {w : ℂ} (hw : w.re < 0) :
    iteratedDeriv n (meijerFundamentalTerm P j.val) w =
      frameCoefficient P j * exp (P.b[j.val]! * w) *
        (((shiftedEuler P.b[j.val]!)^[n]) (frameHG P j)) (meijerParity P * exp w) := by
  induction n generalizing w with
  | zero => exact frame_log_residue_eq hP hg j hw
  | succ n ih =>
    let b := P.b[j.val]!
    let C := frameCoefficient P j
    let g := (shiftedEuler b)^[n] (frameHG P j)
    have hD : IsOpen {z : ℂ | z.re < 0} := isOpen_lt continuous_re continuous_const
    have he : iteratedDeriv n (meijerFundamentalTerm P j.val) =ᶠ[𝓝 w]
        fun z => C * exp (b * z) * g (meijerParity P * exp z) := by
      filter_upwards [hD.mem_nhds hw] with z hz
      exact ih hz
    have ha := analyticOnNhd_shiftedEuler_iterate (frameHG_analyticOnNhd hg.1 j) b n
      (meijerParity P * exp w) (norm_meijerPhase_exp_lt_one hw)
    have hd := ((hasDerivAt_exp_mul_comp_cexp (C := C) ha).congr_of_eventuallyEq he).deriv
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    exact hd

/-- Matrix of logarithmic derivatives of the fundamental solutions. -/
private def frameJetMatrix (P : MeijerGParameters) (w : ℂ) : Matrix (Fin P.q) (Fin P.q) ℂ :=
  fun i j => iteratedDeriv i.val (meijerFundamentalTerm P j.val) w

/-- Existence of a point with nonzero frame determinant. -/
private theorem exists_frameJetMatrix_det_ne_zero {P : MeijerGParameters} (hP : P.Valid)
    (hg : MeijerGenericFrame P) : ∃ w : ℂ, w.re < 0 ∧ (frameJetMatrix P w).det ≠ 0 := by
  let b (j : Fin P.q) := P.b[j.val]!
  let W (z : ℂ) : Matrix (Fin P.q) (Fin P.q) ℂ :=
    fun i j => ((shiftedEuler (b j))^[i.val] (frameHG P j)) z
  have hbinj : Function.Injective b := by
    intro j k h
    by_contra he
    exact hg.2.2.1 j.val j.isLt k.val k.isLt (fun H => he (Fin.ext H)) 0
      (by change P.b[j.val]! = P.b[k.val]! at h; rw [h, sub_self, Int.cast_zero])
  have hW0 : W 0 = (Matrix.vandermonde b)ᵀ * Matrix.diagonal (fun j => frameHG P j 0) := by
    ext i j
    simp only [W, shiftedEuler_iterate_zero, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
  have hDet0 : (W 0).det ≠ 0 := by
    rw [hW0, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hbinj)
      (Finset.prod_ne_zero_iff.mpr fun j _ => frameHG_zero_ne_zero hg j)
  have hW : ContinuousAt W 0 := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    (analyticOnNhd_shiftedEuler_iterate (frameHG_analyticOnNhd hg.1 j) (b j) i.val 0
      (by simp)).continuousAt
  have hDet : ContinuousAt (fun z => (W z).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hW
  obtain ⟨ε, hε, hBall⟩ := Metric.eventually_nhds_iff.mp (hDet.tendsto.eventually_ne hDet0)
  let t := min (ε / 2) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht₁ : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
  let w : ℂ := (Real.log t : ℂ)
  have hw : w.re < 0 := Real.log_neg ht ht₁
  have hZ : dist (meijerParity P * exp w) 0 < ε := by
    rw [dist_zero_right, norm_mul, meijerParity, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, norm_exp, show w.re = Real.log t from ofReal_re _, Real.exp_log ht]
    exact htε
  refine ⟨w, hw, ?_⟩
  have he : frameJetMatrix P w = W (meijerParity P * exp w) *
      Matrix.diagonal (fun j => frameCoefficient P j * exp (b j * w)) := by
    ext i j
    change iteratedDeriv i.val (meijerFundamentalTerm P j.val) w =
      (W (meijerParity P * exp w) * Matrix.diagonal
        (fun j => frameCoefficient P j * exp (b j * w))) i j
    rw [Matrix.mul_diagonal, iteratedDeriv_frame_term hP hg j i.val hw]
    exact mul_comm _ _
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (hBall hZ) (Finset.prod_ne_zero_iff.mpr
    fun j _ => mul_ne_zero (frameCoefficient_ne_zero hg j) (exp_ne_zero _))

/-- Nonvanishing of the determinant of the frame jets. -/
private theorem frameJetMatrix_det_ne_zero {P : MeijerGParameters} (hP : P.Valid)
    (hg : MeijerGenericFrame P) {w : ℂ} (hw : w.re < 0) : (frameJetMatrix P w).det ≠ 0 := by
  let D := {z : ℂ | z.re < 0}
  let M := logJetMatrix P.q (logOperatorPoly (P.a.map (· - 1))) (logOperatorPoly P.b)
    (meijerParity P)
  have hD : IsOpen D := isOpen_lt continuous_re continuous_const
  have hDc : IsPreconnected D :=
    (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  have hM (i j : Fin P.q) : ContinuousOn (fun z => M z i j) D := by
    intro z hz
    have H := logJetMatrix_analyticAt P.q _ _ _ (coefficient_log_ode_ne_zero hg.1 hz) i j
    exact H.continuousAt.continuousWithinAt
  let S (j : Fin P.q) : TauCeti.matrixODESolutionSpace M D :=
    TauCeti.matrixODESolutionSpace.of M D (logJet P.q (meijerFundamentalTerm P j.val))
      (fun z hz => hasDerivAt_logJet_of_solution hg.1 (frame_solution_on hP hg j).1 hz
        ((frame_solution_on hP hg j).2 z hz))
  let V (c : Fin P.q → ℂ) := ∑ j : Fin P.q, c j • S j
  have he (z : ℂ) (hz : z ∈ D) (c : Fin P.q → ℂ) :
      TauCeti.matrixODESolutionSpace.eval M hz (V c) = frameJetMatrix P z *ᵥ c := by
    ext i
    simp only [V, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.matrixODESolutionSpace.eval_apply, S, TauCeti.matrixODESolutionSpace.of_apply,
      logJet, Matrix.mulVec, dotProduct, frameJetMatrix]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hInj := TauCeti.matrixODESolutionSpace.eval_injective_of_isPreconnected hD hDc hM
    (show w ∈ D from hw)
  obtain ⟨w₀, hw₀, hdet⟩ := exists_frameJetMatrix_det_ne_zero hP hg
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  rw [← he w₀ hw₀ x, ← he w₀ hw₀ y]
  apply congrArg (TauCeti.matrixODESolutionSpace.eval M (show w₀ ∈ D from hw₀))
  apply hInj
  simpa only [he w hw x, he w hw y] using hxy

/-- Fundamental solutions of the Meijer G equation, DLMF 16.21.2: for valid parameters in generic
position and `re w < 0` (`|z| < 1`), the `q` functions `meijerFundamentalTerm P j` are analytic
solutions at `w` and their Wronskian matrix is invertible. -/
@[dlmf 16.21.E2]
theorem meijerG_fundamental_frame {P : MeijerGParameters} (hP : P.Valid) (hg : MeijerGenericFrame P)
    {w : ℂ} (hw : w.re<0) :
    (∀ j<P.q,AnalyticAt ℂ (meijerFundamentalTerm P j) w ∧
      MeijerLogEquation P (meijerFundamentalTerm P j) w) ∧
    Matrix.det (fun i j : Fin P.q => iteratedDeriv i.val (meijerFundamentalTerm P j.val) w)≠0 := by
  refine ⟨?_, frameJetMatrix_det_ne_zero hP hg hw⟩
  intro j hj
  have h := frame_solution_on hP hg ⟨j, hj⟩
  exact ⟨h.1 w hw, h.2 w hw⟩

/-- A perturbation avoids both numerator pole collisions and integer exponent resonances. -/
@[expose]
def meijerGenericDeformation (P : MeijerGParameters) (t : ℂ) : MeijerGParameters :=
  ⟨P.a.zipIdx.map (fun p => p.1+((p.2+P.q+1:ℕ):ℂ)*t),
    P.b.zipIdx.map (fun p => p.1+(p.2:ℂ)*t),P.m,P.n⟩

/-- Deformation preserves the upper parameter count. -/
@[simp] private theorem meijerGenericDeformation_p (P : MeijerGParameters) (t : ℂ) :
    (meijerGenericDeformation P t).p = P.p := by
  simp [meijerGenericDeformation, MeijerGParameters.p]

/-- Deformation preserves the lower parameter count. -/
@[simp] private theorem meijerGenericDeformation_q (P : MeijerGParameters) (t : ℂ) :
    (meijerGenericDeformation P t).q = P.q := by
  simp [meijerGenericDeformation, MeijerGParameters.q]

/-- Deformation at zero recovers the original data. -/
private theorem meijerGenericDeformation_zero (P : MeijerGParameters) :
    meijerGenericDeformation P 0 = P := by
  cases P
  simp [meijerGenericDeformation, List.zipIdx_map_fst]

/-- Coordinate formula for a deformed upper parameter. -/
private theorem getElem!_meijerGenericDeformation_a (P : MeijerGParameters) (t : ℂ)
    (i : Fin P.p) : (meijerGenericDeformation P t).a[i.val]! =
      P.a[i.val]! + ((i.val + P.q + 1 : ℕ) : ℂ) * t := by
  have hi : i.val < (meijerGenericDeformation P t).a.length := by
    change i.val < (meijerGenericDeformation P t).p
    rw [meijerGenericDeformation_p]
    exact i.isLt
  rw [getElem!_pos (meijerGenericDeformation P t).a i.val hi, getElem!_pos P.a i.val i.isLt]
  simp [meijerGenericDeformation, List.getElem_zipIdx]
  rfl

/-- Coordinate formula for a deformed lower parameter. -/
private theorem getElem!_meijerGenericDeformation_b (P : MeijerGParameters) (t : ℂ)
    (i : Fin P.q) : (meijerGenericDeformation P t).b[i.val]! = P.b[i.val]! + (i.val : ℂ) * t := by
  have hi : i.val < (meijerGenericDeformation P t).b.length := by
    change i.val < (meijerGenericDeformation P t).q
    rw [meijerGenericDeformation_q]
    exact i.isLt
  rw [getElem!_pos (meijerGenericDeformation P t).b i.val hi, getElem!_pos P.b i.val i.isLt]
  simp [meijerGenericDeformation, List.getElem_zipIdx]
  rfl

/-- Small punctured deformations yield generic frames. -/
private theorem eventually_meijerGenericFrame_deformation (P : MeijerGParameters) (hpq : P.p ≤ P.q)
    (hq : 0 < P.q) : ∀ᶠ t : ℂ in 𝓝[≠] 0, MeijerGenericFrame (meijerGenericDeformation P t) := by
  have hB (i j : Fin P.q) : ∀ᶠ t : ℂ in 𝓝[≠] 0, i ≠ j → ∀ k : ℤ,
      (meijerGenericDeformation P t).b[i.val]! - (meijerGenericDeformation P t).b[j.val]! ≠ k := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h _ => False.elim (h hij)
    · have hcast : (i.val : ℂ) - (j.val : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hij (Fin.ext (Nat.cast_inj.mp h)))
      filter_upwards [eventually_affine_not_integer (c := P.b[i.val]! - P.b[j.val]!) hcast]
        with t ht _ k
      rw [getElem!_meijerGenericDeformation_b P t i, getElem!_meijerGenericDeformation_b P t j]
      convert ht k using 1
      ring
  have hA (i : Fin P.p) (j : Fin P.q) : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ k : ℤ,
      (meijerGenericDeformation P t).a[i.val]! - (meijerGenericDeformation P t).b[j.val]! ≠ k := by
    have hcast : ((i.val + P.q + 1 : ℕ) : ℂ) - (j.val : ℂ) ≠ 0 := by
      refine sub_ne_zero.mpr fun h => ?_
      have he := Nat.cast_inj.mp h
      have := j.isLt
      omega
    filter_upwards [eventually_affine_not_integer (c := P.a[i.val]! - P.b[j.val]!) hcast]
      with t ht k
    rw [getElem!_meijerGenericDeformation_a P t i, getElem!_meijerGenericDeformation_b P t j]
    convert ht k using 1
    ring
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hB i),
    eventually_all.mpr fun i => eventually_all.mpr (hA i)] with t htB htA
  simp only [MeijerGenericFrame, meijerGenericDeformation_p, meijerGenericDeformation_q]
  refine ⟨hpq, hq, fun i hi j hj h => htB ⟨i, hi⟩ ⟨j, hj⟩ (fun H => h (congrArg Fin.val H)), ?_⟩
  intro a ha b hb k
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < P.p := by simpa only [meijerGenericDeformation_p] using
    (show i < (meijerGenericDeformation P t).p from hi)
  have hj' : j < P.q := by simpa only [meijerGenericDeformation_q] using
    (show j < (meijerGenericDeformation P t).q from hj)
  have H := htA ⟨i, hi'⟩ ⟨j, hj'⟩ ((k : ℤ) + 1)
  simpa only [getElem!_pos (meijerGenericDeformation P t).a i hi,
    getElem!_pos (meijerGenericDeformation P t).b j hj, Int.cast_add, Int.cast_one,
    Int.cast_natCast] using H

/-- Validity of the deformation under the generic frame hypotheses. -/
private theorem valid_deformation_of_genericFrame {P : MeijerGParameters} (hP : P.Valid) {t : ℂ}
    (h : MeijerGenericFrame (meijerGenericDeformation P t)) :
    (meijerGenericDeformation P t).Valid := by
  refine ⟨?_, ?_, fun a ha b hb k =>
    h.2.2.2 a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb) k⟩
  · change P.m ≤ (meijerGenericDeformation P t).q
    rw [meijerGenericDeformation_q]
    exact hP.1
  · change P.n ≤ (meijerGenericDeformation P t).p
    rw [meijerGenericDeformation_p]
    exact hP.2.1

/-- Analytic dependence of the polynomial coefficients on analytic roots. -/
private theorem analyticOnNhd_logOperatorPoly_coeff_of_functions (L : List (ℂ → ℂ))
    (hL : ∀ f ∈ L, AnalyticOnNhd ℂ f univ) (n : ℕ) :
    AnalyticOnNhd ℂ (fun t => (logOperatorPoly (L.map (fun f => f t))).coeff n) univ := by
  induction L generalizing n with
  | nil => exact analyticOnNhd_const
  | cons f L ih =>
    have hf := hL f List.mem_cons_self
    have h (k : ℕ) := ih (fun g hg => hL g (List.mem_cons_of_mem _ hg)) k
    change AnalyticOnNhd ℂ (fun t =>
      ((X - C (f t)) * logOperatorPoly (L.map fun g : ℂ → ℂ => g t)).coeff n) univ
    simp only [sub_mul, coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      simp only [coeff_X_mul_zero]
      exact analyticOnNhd_const.sub (hf.mul (h 0))
    | succ k =>
      simp only [coeff_X_mul]
      exact (h k).sub (hf.mul (h (k + 1)))

/-- Analyticity of the deformed upper polynomial coefficients. -/
private theorem analyticOnNhd_logOperatorPoly_deformation_top (P : MeijerGParameters) (n : ℕ) :
    AnalyticOnNhd ℂ (fun t =>
      (logOperatorPoly ((meijerGenericDeformation P t).a.map (· - 1))).coeff n) univ := by
  let L := P.a.zipIdx.map (fun p t => p.1 + ((p.2 + P.q + 1 : ℕ) : ℂ) * t - 1)
  have hL : ∀ f ∈ L, AnalyticOnNhd ℂ f univ := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
      analyticOnNhd_const
  simpa only [L, meijerGenericDeformation, List.map_map, Function.comp_def] using
    analyticOnNhd_logOperatorPoly_coeff_of_functions L hL n

/-- Analyticity of the deformed lower polynomial coefficients. -/
private theorem analyticOnNhd_logOperatorPoly_deformation_bottom (P : MeijerGParameters) (n : ℕ) :
    AnalyticOnNhd ℂ (fun t => (logOperatorPoly (meijerGenericDeformation P t).b).coeff n) univ := by
  let L := P.b.zipIdx.map (fun p t => p.1 + (p.2 : ℂ) * t)
  have hL : ∀ f ∈ L, AnalyticOnNhd ℂ f univ := by
    intro f hf
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf
    exact analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)
  simpa only [L, meijerGenericDeformation, List.map_map, Function.comp_def] using
    analyticOnNhd_logOperatorPoly_coeff_of_functions L hL n

/-- The Meijer parity factor is invariant under deformation. -/
private theorem meijerParity_deformation (P : MeijerGParameters) (t : ℂ) :
    meijerParity (meijerGenericDeformation P t) = meijerParity P := by
  rw [meijerParity, meijerParity, meijerGenericDeformation_p]
  rfl

/-- Companion matrix for the deformed logarithmic equation. -/
private def deformedLogJetMatrix (P : MeijerGParameters) (t z : ℂ) : Matrix (Fin P.q) (Fin P.q) ℂ :=
  logJetMatrix P.q (logOperatorPoly ((meijerGenericDeformation P t).a.map (· - 1)))
    (logOperatorPoly (meijerGenericDeformation P t).b)
    (meijerParity (meijerGenericDeformation P t)) z

/-- Analytic dependence of individual companion entries on the deformation. -/
private theorem analyticOnNhd_deformedLogJetMatrix_entry {P : MeijerGParameters} (hpq : P.p ≤ P.q)
    (i j : Fin P.q) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ => deformedLogJetMatrix P x.1 x.2 i j)
      (univ ×ˢ {z : ℂ | z.re < 0}) := by
  intro x hx
  let A (t : ℂ) := logOperatorPoly ((meijerGenericDeformation P t).a.map (· - 1))
  let B (t : ℂ) := logOperatorPoly (meijerGenericDeformation P t).b
  have hA (n : ℕ) : AnalyticAt ℂ (fun y : ℂ × ℂ => (A y.1).coeff n) x :=
    ((analyticOnNhd_logOperatorPoly_deformation_top P n) x.1 (mem_univ _)).comp
      (f := Prod.fst) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
  have hB (n : ℕ) : AnalyticAt ℂ (fun y : ℂ × ℂ => (B y.1).coeff n) x :=
    ((analyticOnNhd_logOperatorPoly_deformation_bottom P n) x.1 (mem_univ _)).comp
      (f := Prod.fst) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
  have hexp : AnalyticAt ℂ (fun y : ℂ × ℂ => exp y.2) x :=
    analyticAt_cexp.comp (f := Prod.snd) ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)
  have hden : (B x.1).coeff P.q - meijerParity P * exp x.2 * (A x.1).coeff P.q ≠ 0 := by
    have h : (meijerGenericDeformation P x.1).p ≤ (meijerGenericDeformation P x.1).q := by
      simpa only [meijerGenericDeformation_p, meijerGenericDeformation_q] using hpq
    simpa only [A, B, meijerParity_deformation, meijerGenericDeformation_q] using
      coefficient_log_ode_ne_zero h hx.2
  simp only [deformedLogJetMatrix, logJetMatrix, meijerParity_deformation]
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const
  · have H : AnalyticAt ℂ (fun y : ℂ × ℂ => meijerParity P * exp y.2) x :=
      analyticAt_const.mul hexp
    exact ((H.mul (hA j.val)).sub (hB j.val)).div ((hB P.q).sub (H.mul (hA P.q))) hden

/-- Linear differential system associated with the deformed companion matrix. -/
private def deformedLogJetSystem (P : MeijerGParameters) (t z : ℂ) :
    (Fin P.q → ℂ) →L[ℂ] (Fin P.q → ℂ) := (deformedLogJetMatrix P t z).mulVecCLM

/-- Analyticity of the deformed differential system. -/
private theorem analyticOnNhd_deformedLogJetSystem {P : MeijerGParameters} (hpq : P.p ≤ P.q) :
    AnalyticOnNhd ℂ (fun x : ℂ × ℂ => deformedLogJetSystem P x.1 x.2)
      (univ ×ˢ {z : ℂ | z.re < 0}) := by
  simp only [deformedLogJetSystem]
  simp_rw [Matrix.mulVecCLM_eq_sum]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ => Finset.analyticOnNhd_fun_sum _ fun j _ =>
    (analyticOnNhd_deformedLogJetMatrix_entry hpq i j).smul analyticOnNhd_const

/-- The undeformed companion matrix is recovered at zero. -/
private theorem deformedLogJetMatrix_zero (P : MeijerGParameters) (z : ℂ) :
    deformedLogJetMatrix P 0 z = logJetMatrix P.q (logOperatorPoly (P.a.map (· - 1)))
      (logOperatorPoly P.b) (meijerParity P) z := by
  rw [deformedLogJetMatrix, meijerGenericDeformation_zero]

/-- Nonvanishing of the frame determinant with a fixed lower count. -/
private theorem frameJetMatrix_det_ne_zero_fixed_count {P : MeijerGParameters}
    (hP : P.Valid) (hg : MeijerGenericFrame P) {q : ℕ} (h : P.q = q) {w : ℂ} (hw : w.re < 0) :
    Matrix.det ((fun i j : Fin q => iteratedDeriv i.val (meijerFundamentalTerm P j.val) w) :
      Matrix (Fin q) (Fin q) ℂ) ≠ 0 := by
  subst q
  exact frameJetMatrix_det_ne_zero hP hg hw

/-- Jet differential equation with a fixed number of coordinates. -/
private theorem hasDerivAt_logJet_of_solution_fixed_count {P : MeijerGParameters}
    (hpq : P.p ≤ P.q) {q : ℕ} (h : P.q = q) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | z.re < 0}) {z : ℂ} (hz : z.re < 0)
    (hEq : MeijerLogEquation P f z) :
    HasDerivAt (logJet q f) (logJetMatrix q (logOperatorPoly (P.a.map (· - 1)))
      (logOperatorPoly P.b) (meijerParity P) z *ᵥ logJet q f z) z := by
  subst q
  exact hasDerivAt_logJet_of_solution hpq hf hz hEq

/-- Each deformed frame jet solves the deformed system. -/
private theorem hasDerivAt_deformedLogJet_frame {P : MeijerGParameters} {t : ℂ}
    (hP : (meijerGenericDeformation P t).Valid)
    (hg : MeijerGenericFrame (meijerGenericDeformation P t)) (j : Fin P.q) {z : ℂ} (hz : z.re < 0) :
    let F := meijerFundamentalTerm (meijerGenericDeformation P t) j.val
    HasDerivAt (logJet P.q F) (deformedLogJetMatrix P t z *ᵥ logJet P.q F z) z := by
  let Q := meijerGenericDeformation P t
  have hQ : Q.q = P.q := meijerGenericDeformation_q P t
  have hj : j.val < Q.q := hQ.symm ▸ j.isLt
  have H := frame_solution_on hP hg ⟨j.val, hj⟩
  exact hasDerivAt_logJet_of_solution_fixed_count hg.1 hQ H.1 hz (H.2 z hz)

/-- Recover the scalar logarithmic equation from the companion system. -/
private theorem meijerLogEquation_of_logJetSystem {P : MeijerGParameters} (hpq : P.p ≤ P.q)
    (hq : 0 < P.q) {U : Set ℂ} (hU : IsOpen U) (hD : U ⊆ {z : ℂ | z.re < 0})
    {Y : ℂ → Fin P.q → ℂ} (hY : ∀ z ∈ U, HasDerivAt Y
      (logJetMatrix P.q (logOperatorPoly (P.a.map (· - 1))) (logOperatorPoly P.b)
        (meijerParity P) z *ᵥ Y z) z) :
    let F (z : ℂ) := Y z ⟨0, hq⟩
    AnalyticOnNhd ℂ F U ∧ EqOn (logJet P.q F) Y U ∧ ∀ z ∈ U, MeijerLogEquation P F z := by
  let A := logOperatorPoly (P.a.map (· - 1))
  let B := logOperatorPoly P.b
  let M := logJetMatrix P.q A B (meijerParity P)
  let F (z : ℂ) := Y z ⟨0, hq⟩
  have hF : AnalyticOnNhd ℂ F U := (DifferentiableOn.analyticOnNhd
    (fun z hz => ((hasDerivAt_pi.mp (hY z hz)) ⟨0, hq⟩).differentiableAt.differentiableWithinAt) hU)
  have he (n : ℕ) (hn : n < P.q) : EqOn (iteratedDeriv n F) (fun z => Y z ⟨n, hn⟩) U := by
    induction n with
    | zero => intro z _; simp only [iteratedDeriv_zero, F]
    | succ n ih =>
      intro z hz
      have hn' : n < P.q := (Nat.lt_succ_self _).trans hn
      have hNear : ∀ᶠ u in 𝓝 z, u ∈ U := hU.mem_nhds hz
      have hY' := ((hasDerivAt_pi.mp (hY z hz)) (⟨n, hn'⟩ : Fin P.q)).congr_of_eventuallyEq
        (hNear.mono fun u hu => ih hn' hu)
      rw [iteratedDeriv_succ, hY'.deriv]
      exact logJetMatrix_mulVec_succ A B (meijerParity P) z (Y z) ⟨n, hn'⟩ hn
  have hJet : EqOn (logJet P.q F) Y U := fun z hz => funext fun i => he i.val i.isLt hz
  refine ⟨hF, hJet, fun z hz => ?_⟩
  let i : Fin P.q := ⟨P.q - 1, by omega⟩
  have hi : i.val + 1 = P.q := by dsimp only [i]; omega
  have hNear : ∀ᶠ u in 𝓝 z, u ∈ U := hU.mem_nhds hz
  have hDerv := ((hasDerivAt_pi.mp (hY z hz)) i).congr_of_eventuallyEq
    (hNear.mono fun u hu => he i.val i.isLt hu)
  have hd : iteratedDeriv P.q F z = (M z *ᵥ Y z) i := by
    calc
      _ = iteratedDeriv (i.val + 1) F z := by rw [hi]
      _ = _ := by rw [iteratedDeriv_succ]; exact hDerv.deriv
  have hlast : iteratedDeriv P.q F z =
      (∑ j : Fin P.q, (meijerParity P * exp z * A.coeff j.val - B.coeff j.val) *
        logJet P.q F z j) / (B.coeff P.q - meijerParity P * exp z * A.coeff P.q) := by
    rw [hd, ← hJet hz]
    simp only [M, Matrix.mulVec, dotProduct, logJetMatrix, hi, lt_irrefl, ite_false,
      div_mul_eq_mul_div, ← Finset.sum_div]
  have hLin := (eq_div_iff (coefficient_log_ode_ne_zero hpq (hD hz))).mp hlast
  have ha : (P.a.map (· - 1)).length ≤ P.q := by
    simpa only [List.length_map, MeijerGParameters.p] using hpq
  rw [MeijerLogEquation, logOperator_eq_sum_fin_plus_top hU hF _ ha hz,
    logOperator_eq_sum_fin_plus_top hU hF _ (show P.b.length ≤ P.q from le_rfl) hz]
  simp only [A, B, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hLin
  linear_combination -hLin

/-- Jet matrix of the deformed fundamental solutions. -/
private def deformedFrameJetMatrix (P : MeijerGParameters) (t w : ℂ) :
    Matrix (Fin P.q) (Fin P.q) ℂ :=
  fun i j => iteratedDeriv i.val (meijerFundamentalTerm (meijerGenericDeformation P t) j.val) w

/-- Represent a solution by a linear combination of deformed frame elements. -/
private theorem eqOn_combination_deformedFrame {P : MeijerGParameters} (hP : P.Valid)
    {t w : ℂ} (hg : MeijerGenericFrame (meijerGenericDeformation P t))
    (hq : 0 < P.q) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hD : U ⊆ {z : ℂ | z.re < 0}) (hw : w ∈ U) {Y : ℂ → Fin P.q → ℂ}
    (hY : ∀ z ∈ U, HasDerivAt Y (deformedLogJetMatrix P t z *ᵥ Y z) z)
    {b : Fin P.q → ℂ} (hY₀ : Y w = b) :
    let c := (deformedFrameJetMatrix P t w)⁻¹ *ᵥ b
    EqOn (fun z => ∑ j : Fin P.q,
      c j * meijerFundamentalTerm (meijerGenericDeformation P t) j.val z)
      (fun z => Y z ⟨0, hq⟩) U := by
  let Q := meijerGenericDeformation P t
  let M := deformedLogJetMatrix P t
  let J := deformedFrameJetMatrix P t w
  let c := J⁻¹ *ᵥ b
  have hQ := valid_deformation_of_genericFrame hP hg
  have hdet : J.det ≠ 0 := frameJetMatrix_det_ne_zero_fixed_count hQ hg
    (meijerGenericDeformation_q P t) (hD hw)
  have hJ : J *ᵥ c = b := by
    rw [show c = J⁻¹ *ᵥ b from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hCounts : (meijerGenericDeformation P t).p ≤ (meijerGenericDeformation P t).q := hg.1
  rw [meijerGenericDeformation_p, meijerGenericDeformation_q] at hCounts
  have hM (i j : Fin P.q) : ContinuousOn (fun z => M z i j) U := by
    intro z hz
    have H := analyticOnNhd_deformedLogJetMatrix_entry (P := P) hCounts i j (t, z)
      ⟨mem_univ _, hD hz⟩
    have hconst : AnalyticAt ℂ (fun _ : ℂ => t) z := analyticAt_const
    have hE : AnalyticAt ℂ (fun u : ℂ => (t, u)) z := hconst.prod analyticAt_id
    exact (H.comp (f := fun u : ℂ => (t, u)) hE).continuousAt.continuousWithinAt
  let S (j : Fin P.q) : TauCeti.matrixODESolutionSpace M U :=
    TauCeti.matrixODESolutionSpace.of M U (logJet P.q (meijerFundamentalTerm Q j.val))
      (fun z hz => hasDerivAt_deformedLogJet_frame hQ hg j (hD hz))
  let V := ∑ j : Fin P.q, c j • S j
  let T := TauCeti.matrixODESolutionSpace.of M U Y hY
  have he (z : ℂ) (hz : z ∈ U) :
      TauCeti.matrixODESolutionSpace.eval M hz V = deformedFrameJetMatrix P t z *ᵥ c := by
    ext i
    simp only [V, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      TauCeti.matrixODESolutionSpace.eval_apply, S, TauCeti.matrixODESolutionSpace.of_apply,
      logJet, Matrix.mulVec, dotProduct, deformedFrameJetMatrix, Q]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hVE : V = T := by
    apply TauCeti.matrixODESolutionSpace.eval_injective_of_isPreconnected hU hUc hM hw
    rw [he w hw, hJ]
    simpa only [T, TauCeti.matrixODESolutionSpace.eval_apply,
      TauCeti.matrixODESolutionSpace.of_apply] using hY₀.symm
  change EqOn (fun z => ∑ j : Fin P.q, c j * meijerFundamentalTerm Q j.val z)
    (fun z => Y z ⟨0, hq⟩) U
  intro z hz
  have hEval := congrArg (fun S' => TauCeti.matrixODESolutionSpace.eval M hz S' ⟨0, hq⟩) hVE
  simpa only [V, T, S, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.matrixODESolutionSpace.eval_apply, TauCeti.matrixODESolutionSpace.of_apply,
    logJet, iteratedDeriv_zero, Q] using hEval

/-- At integer exponent collisions, normalized combinations of the generic G-frame have a
fundamental analytic limit. -/
@[dlmf 16.21.E2]
theorem meijerG_resonant_fundamental_limits {P : MeijerGParameters} (hP : P.Valid) (hpq : P.p≤P.q)
    (hq : 0<P.q) {w : ℂ} (hw : w.re<0) :
    ∃ U : Set ℂ,IsOpen U ∧ w∈U ∧ ∃ F : Fin P.q→ℂ→ℂ,∃ c : ℂ→ℕ→Fin P.q→ℂ,
      (∀ k,AnalyticOnNhd ℂ (F k) U ∧ ∀ u∈U,MeijerLogEquation P (F k) u) ∧
      (∀ i k : Fin P.q,iteratedDeriv i.val (F k) w=if i=k then 1 else 0) ∧
      (∀ k,TendstoLocallyUniformlyOn
        (fun t u => ∑ j∈Finset.range P.q,
            c t j k*meijerFundamentalTerm (meijerGenericDeformation P t) j u)
        (F k) (𝓝[≠] 0) U) := by
  classical
  let D := {z : ℂ | z.re < 0}
  have hD : IsOpen D := isOpen_lt continuous_re continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD w hw
  let U := Metric.ball w (r / 4)
  have hU : IsOpen U := Metric.isOpen_ball
  have hUc : IsPreconnected U := (convex_ball w (r / 4)).isPreconnected
  have hUv : U ⊆ Metric.ball w r := Metric.ball_subset_ball (by linarith)
  have hUs : U ⊆ D := hUv.trans hball
  have hwU : w ∈ U := Metric.mem_ball_self (by positivity)
  let A := deformedLogJetSystem P
  have hA : AnalyticOnNhd ℂ (fun X : ℂ × ℂ => A X.1 X.2) (univ ×ˢ Metric.ball w r) :=
    (analyticOnNhd_deformedLogJetSystem (P := P) hpq).mono
      (fun X hX => ⟨mem_univ _, hball hX.2⟩)
  have hDiff (t : ℂ) : DifferentiableOn ℂ (A t) (Metric.ball w r) := by
    intro z hz
    have H := hA (t, z) ⟨mem_univ _, hz⟩
    have hconst : AnalyticAt ℂ (fun _ : ℂ => t) z := analyticAt_const
    have hE : AnalyticAt ℂ (fun u : ℂ => (t, u)) z := hconst.prod analyticAt_id
    exact (H.comp (f := fun u : ℂ => (t, u)) hE).differentiableAt.differentiableWithinAt
  let e (k : Fin P.q) : Fin P.q → ℂ := Pi.single k 1
  let Y (t : ℂ) (k : Fin P.q) (z : ℂ) := TauCeti.propagatorSeries (A t) w z (e k)
  have hY (t : ℂ) (k : Fin P.q) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (Y t k) (deformedLogJetMatrix P t z *ᵥ Y t k z) z := by
    have H := TauCeti.hasDerivAt_propagatorSeries_apply_of_mem_ball (A := A t)
      (hDiff t) (hUv hz) (e k)
    have he : A t z (Y t k z) = deformedLogJetMatrix P t z *ᵥ Y t k z :=
      Matrix.mulVecCLM_apply _ _
    exact H.congr_deriv he
  have hY₀ (t : ℂ) (k : Fin P.q) : Y t k w = e k := by
    simp [Y, TauCeti.propagatorSeries_self]
  let F (k : Fin P.q) (z : ℂ) := Y 0 k z ⟨0, hq⟩
  let c (t : ℂ) (j : ℕ) (k : Fin P.q) : ℂ :=
    if hj : j < P.q then ((deformedFrameJetMatrix P t w)⁻¹ *ᵥ e k) ⟨j, hj⟩ else 0
  have hF (k : Fin P.q) : AnalyticOnNhd ℂ (F k) U ∧ EqOn (logJet P.q (F k)) (Y 0 k) U ∧
      ∀ z ∈ U, MeijerLogEquation P (F k) z :=
    meijerLogEquation_of_logJetSystem hpq hq hU hUs (fun z hz => by
      simpa only [deformedLogJetMatrix_zero] using hY 0 k z hz)
  refine ⟨U, hU, hwU, F, c, fun k => ⟨(hF k).1, (hF k).2.2⟩, ?_, ?_⟩
  · intro i k
    have H := congrFun ((hF k).2.1 hwU) i
    change iteratedDeriv i.val (F k) w = Y 0 k w i at H
    rw [hY₀] at H
    simpa [e, Pi.single_apply, eq_comm] using H
  · intro k
    have hLim := tendstoUniformlyOn_parameter_propagatorSeries hr hA (0 : ℂ)
    let ev : ((Fin P.q → ℂ) →L[ℂ] (Fin P.q → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.q => ℂ) (⟨0, hq⟩ : Fin P.q)) ∘L
        ContinuousLinearMap.apply ℂ (Fin P.q → ℂ) (e k)
    have hUni : TendstoUniformlyOn (fun t z => Y t k z ⟨0, hq⟩) (F k) (𝓝 0) U :=
      (ev.uniformContinuous.comp_tendstoUniformlyOn hLim).mono Metric.ball_subset_closedBall
    have hUni' : TendstoUniformlyOn (fun t z => Y t k z ⟨0, hq⟩) (F k) (𝓝[≠] 0) U :=
      tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.mpr
        (hUni.tendstoUniformlyOnFilter.mono_left nhdsWithin_le_nhds)
    apply hUni'.tendstoLocallyUniformlyOn.congr_inseparable
    filter_upwards [eventually_meijerGenericFrame_deformation P hpq hq] with t ht z hz
    have he := eqOn_combination_deformedFrame hP ht hq hU hUc hUs hwU (hY t k) (hY₀ t k)
    apply Inseparable.of_eq
    have H := he hz
    change (∑ j : Fin P.q, ((deformedFrameJetMatrix P t w)⁻¹ *ᵥ e k) j *
      meijerFundamentalTerm (meijerGenericDeformation P t) j.val z) = Y t k z ⟨0, hq⟩ at H
    rw [← H, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [c, j.isLt]

end DLMF.Hypergeometric
