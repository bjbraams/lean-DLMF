/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.MeijerGHypergeometric
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.MeijerG
import DLMF.GeneralizedHypergeometric.MeijerGContourAgreement
import DLMF.GeneralizedHypergeometric.MeijerGResidues
import DLMF.GeneralizedHypergeometric.PrincipalParameterAnalyticity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Terminating upper parameters in the Meijer G representation

The normalized Barnes representation has a removable limit as an upper parameter
approaches a nonpositive integer.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TauCeti.Contour
open scoped Real Topology Nat

namespace DLMF.Hypergeometric

/-- Eventual regularity after adjoining an upper parameter. -/
private theorem eventually_regular_upper_cons {A : List ℂ}
    (hA : LowerParametersRegular (A : Multiset ℂ)) (N : ℕ) :
    ∀ᶠ a : ℂ in 𝓝[≠] (-(N : ℂ)), LowerParametersRegular ((a :: A) : Multiset ℂ) := by
  have hShift : Tendsto (fun a : ℂ => a + (N : ℂ)) (𝓝[≠] (-(N : ℂ))) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun a : ℂ => a + (N : ℂ)) (𝓝 (-(N : ℂ)))
          (𝓝 (-(N : ℂ) + N)) := (continuous_id.add continuous_const).continuousAt
      simpa only [neg_add_cancel] using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact fun he => ha (mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left he))
  have hnear := hShift.eventually
    (eventually_affine_not_integer (c := -(N : ℂ)) (d := 1) one_ne_zero)
  filter_upwards [hnear] with a ha
  intro b hb k
  rcases List.mem_cons.mp (Multiset.mem_coe.mp hb) with rfl | hb
  · have H := ha (-(k : ℤ))
    rw [Int.cast_neg, Int.cast_natCast, one_mul, show -(N : ℂ) + (b + N) = b by ring] at H
    exact H
  · exact hA b (Multiset.mem_coe.mpr hb) k

/-- Continuity in an additional upper hypergeometric parameter. -/
private theorem continuous_generalizedHypergeometric_upper_cons (A B : List ℂ)
    (hcount : A.length + 1 ≤ B.length + 1) {z : ℂ} (hz : z ∈ cutPlane) :
    Continuous (fun a : ℂ =>
      generalizedHypergeometric ((a :: A) : Multiset ℂ) (B : Multiset ℂ) z) := by
  let P (a : ℂ) : (Fin (A.length + 1) → ℂ) × (Fin B.length → ℂ) :=
    (Fin.cases a (fun i => A[i.val]), fun j => B[j.val])
  have hP : Continuous P := by
    refine (continuous_pi fun i => ?_).prodMk continuous_const
    cases i using Fin.cases with
    | zero => exact continuous_id
    | succ i => exact continuous_const
  have h₁ (a : ℂ) : parametersOfFin (P a).1 = ((a :: A) : Multiset ℂ) := by
    simp [P, parametersOfFin, List.ofFn_succ, List.ofFn_getElem]
  have h₂ (a : ℂ) : parametersOfFin (P a).2 = (B : Multiset ℂ) := by
    simp [P, parametersOfFin, List.ofFn_getElem]
  have hz₁ : z ≠ 1 := fun he => one_sub_ne_zero_of_mem_cutPlane hz (by rw [he, sub_self])
  have h := (differentiable_regularizedGeneralizedHypergeometric_parameter hcount
    (z := z) (fun _ => hz₁)).continuous.comp hP
  simp only [Function.comp_def, h₁, h₂] at h
  exact continuous_const.mul h

/-- Terminating limit of the Meijer branch under the parameter count condition. -/
private theorem meijerHypergeomBranch_terminating_limit_of_count (A B : List ℂ)
    (hcount : A.length + 1 ≤ B.length + 1) (hB : LowerParametersRegular (B : Multiset ℂ))
    (hA : LowerParametersRegular (A : Multiset ℂ)) (N : ℕ) {z : ℂ} (hz : z ∈ cutPlane) :
    Tendsto (fun a : ℂ => meijerHypergeomBranch (a :: A) B z) (𝓝[≠] (-(N : ℂ)))
      (𝓝 (generalizedHypergeometricTruncated N ((-(N : ℂ)) ::ₘ (A : Multiset ℂ))
        (B : Multiset ℂ) z)) := by
  have h := (continuous_generalizedHypergeometric_upper_cons A B hcount hz).continuousAt
    (x := -(N : ℂ))
  have hT := h.tendsto.mono_left (show 𝓝[≠] (-(N : ℂ)) ≤ 𝓝 (-(N : ℂ)) from nhdsWithin_le_nhds)
  rw [generalizedHypergeometric_eq_finite hB (by simp : (-(N : ℂ)) ∈
    ((-(N : ℂ)) :: A : List ℂ)) z] at hT
  refine hT.congr' ((eventually_regular_upper_cons hA N).mono fun a ha => ?_)
  exact generalizedHypergeometric_meijerG (a :: A) B hcount ha hB hz

/-- Shifted Meijer data with leading lower parameter N + 1. -/
private def terminatingShiftedData (A B : List ℂ) (N : ℕ) (a : ℂ) : MeijerGParameters :=
  {meijerHypergeomData (a :: A) B with b := ((N + 1 : ℕ) : ℂ) :: B.map (fun b => 1 - b)}

/-- Upper count of the shifted data. -/
@[simp] private theorem terminatingShiftedData_p (A B : List ℂ) (N : ℕ) (a : ℂ) :
    (terminatingShiftedData A B N a).p = A.length + 1 := by
  simp [terminatingShiftedData, meijerHypergeomData, MeijerGParameters.p]

/-- Lower count of the shifted data. -/
@[simp] private theorem terminatingShiftedData_q (A B : List ℂ) (N : ℕ) (a : ℂ) :
    (terminatingShiftedData A B N a).q = B.length + 1 := by
  simp [terminatingShiftedData, MeijerGParameters.q]

/-- Validity of the shifted data at the terminating parameter. -/
private theorem valid_terminatingShiftedData_at_limit {A B : List ℂ}
    (hA : LowerParametersRegular (A : Multiset ℂ)) (N : ℕ) :
    (terminatingShiftedData A B N (-(N : ℂ))).Valid := by
  refine ⟨by simp [terminatingShiftedData, meijerHypergeomData, MeijerGParameters.q],
    by simp [terminatingShiftedData, meijerHypergeomData, MeijerGParameters.p], ?_⟩
  intro u hu v hv k he
  have hu' : u ∈ ((-(N : ℂ)) :: A).map (fun x => 1 - x) := List.mem_of_mem_take hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu'
  have hv' : v = ((N + 1 : ℕ) : ℂ) := by
    simpa [terminatingShiftedData, meijerHypergeomData] using hv
  subst v
  rcases List.mem_cons.mp ha with rfl | ha
  · have H := congrArg Complex.re he
    simp only [sub_re, one_re, neg_re, Nat.cast_succ, add_re, natCast_re] at H
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact hA a (Multiset.mem_coe.mpr ha) (N + k + 1) (by push_cast at he ⊢; linear_combination -he)

/-- Vertical contour region when upper parameters outnumber lower ones. -/
private theorem verticalRegion_of_q_lt_p {P : MeijerGParameters} (hpq : P.q < P.p)
    (hm : P.m = 1) (hn : P.n = P.p) (z : ℂ) : MeijerGContourRegion P .vertical (log (-z)) := by
  have h : (P.q : ℝ) < P.p := by exact_mod_cast hpq
  change P.p + P.q < 2 * (P.m + P.n) ∧
    |(log (-z)).im| < ((P.m : ℝ) + P.n - ((P.p : ℝ) + P.q) / 2) * π
  rw [hm, hn, log_im, Nat.cast_one]
  refine ⟨by omega, (abs_arg_le_pi _).trans_lt ?_⟩
  simpa only [one_mul] using mul_lt_mul_of_pos_right
    (show (1 : ℝ) < 1 + P.p - ((P.p : ℝ) + P.q) / 2 by linarith) Real.pi_pos

/-- Finite parameter coordinates for the shifted data. -/
private def terminatingShiftedCoordinates (A B : List ℂ) (N : ℕ) (a : ℂ) :
    (terminatingShiftedData A B N (-(N : ℂ))).Coordinates :=
  let Q := terminatingShiftedData A B N (-(N : ℂ))
  (fun i : Fin Q.p => if i.val = 0 then 1 - a else Q.a[i.val], fun j : Fin Q.q => Q.b[j.val])

/-- Recover the shifted upper list from its coordinates. -/
private theorem ofFn_terminatingShiftedCoordinates_top (A B : List ℂ) (N : ℕ) (a : ℂ) :
    List.ofFn (terminatingShiftedCoordinates A B N a).1 = (terminatingShiftedData A B N a).a := by
  apply List.ext_getElem
  · simp [terminatingShiftedData, meijerHypergeomData, MeijerGParameters.p]
  · intro j hj hj'
    simp only [List.getElem_ofFn, terminatingShiftedCoordinates]
    cases j <;> simp [terminatingShiftedData, meijerHypergeomData]

/-- Recover the shifted lower list from its coordinates. -/
private theorem ofFn_terminatingShiftedCoordinates_bottom (A B : List ℂ) (N : ℕ) (a : ℂ) :
    List.ofFn (terminatingShiftedCoordinates A B N a).2 = (terminatingShiftedData A B N a).b :=
  List.ofFn_getElem

/-- Continuity of the shifted parameter coordinates. -/
private theorem continuous_terminatingShiftedCoordinates (A B : List ℂ) (N : ℕ) :
    Continuous (terminatingShiftedCoordinates A B N) := by
  refine (continuous_pi fun i => ?_).prodMk continuous_const
  by_cases h : i.val = 0
  · simpa only [terminatingShiftedCoordinates, h, ite_true] using
      (continuous_const.fun_sub continuous_id : Continuous (fun a : ℂ => 1 - a))
  · simp only [h, ite_false]
    exact continuous_const

/-- Existence of a vertical contour for the shifted data. -/
private theorem exists_verticalContour_terminatingShiftedData {A B : List ℂ}
    (hpq : B.length + 1 < A.length + 1) (hA : LowerParametersRegular (A : Multiset ℂ))
    (N : ℕ) (z : ℂ) :
    ∃ M : MeijerGContour, M.kind = .vertical ∧
      M.Admissible (terminatingShiftedData A B N (-(N : ℂ))) ∧
      ∃ H : ℝ → ℝ, Integrable H ∧ ∀ᶠ a : ℂ in 𝓝 (-(N : ℂ)),
        M.Admissible (terminatingShiftedData A B N a) ∧ ∀ t : ℝ,
          ‖deriv M.path t * meijerGKernelLog (terminatingShiftedData A B N a) (log (-z)) (M.path t)‖
            ≤ H t := by
  let Q := terminatingShiftedData A B N (-(N : ℂ))
  let x := terminatingShiftedCoordinates A B N
  have hP : Q.Valid := valid_terminatingShiftedData_at_limit hA N
  have hcount : Q.q < Q.p := by simpa only [Q, terminatingShiftedData_p, terminatingShiftedData_q]
  have hw : MeijerGContourRegion Q .vertical (log (-z)) :=
    verticalRegion_of_q_lt_p hcount rfl (terminatingShiftedData_p A B N _).symm z
  have hc : ContinuousAt x (-(N : ℂ)) :=
    (continuous_terminatingShiftedCoordinates A B N).continuousAt
  obtain ⟨M, hk, hM, H, hH, he⟩ := exists_stable_meijerGContour_and_bound Q hP hw hc
    (ofFn_terminatingShiftedCoordinates_top A B N _)
    (ofFn_terminatingShiftedCoordinates_bottom A B N _)
  refine ⟨M, hk, hM, H, hH, ?_⟩
  filter_upwards [he] with a ha
  have hQ : withCoordinates Q (x a).1 (x a).2 = terminatingShiftedData A B N a := by
    rw [withCoordinates, ofFn_terminatingShiftedCoordinates_top A B N a,
      ofFn_terminatingShiftedCoordinates_bottom A B N a]
    rfl
  simpa only [meijerGCoordinateIntegrand, hQ] using ha

/-- Comparison data with leading upper parameter N + 1. -/
private def terminatingComparisonData (A B : List ℂ) (N : ℕ) (a : ℂ) : MeijerGParameters :=
  let Q := terminatingShiftedData A B N a
  {Q with a := ((N + 1 : ℕ) : ℂ) :: Q.a, n := Q.n + 1}

/-- Membership in the right pole family of the hypergeometric data. -/
private theorem mem_right_hypergeomData {A B : List ℂ} {b : ℂ} :
    b ∈ (meijerHypergeomData A B).b.take (meijerHypergeomData A B).m ↔ b = 0 := by
  simp [meijerHypergeomData]

/-- Membership in the right pole family of the shifted data. -/
private theorem mem_right_shiftedData {A B : List ℂ} {N : ℕ} {a b : ℂ} :
    b ∈ (terminatingShiftedData A B N a).b.take (terminatingShiftedData A B N a).m ↔
      b = ((N + 1 : ℕ) : ℂ) := by
  simp [terminatingShiftedData, meijerHypergeomData]

/-- Membership in the left pole family of the comparison data. -/
private theorem mem_left_comparisonData {A B : List ℂ} {N : ℕ} {a u : ℂ} :
    u ∈ (terminatingComparisonData A B N a).a.take (terminatingComparisonData A B N a).n ↔
      u = ((N + 1 : ℕ) : ℂ) ∨
        u ∈ (terminatingShiftedData A B N a).a.take (terminatingShiftedData A B N a).n := by
  simp only [terminatingComparisonData, List.take_succ_cons, List.mem_cons]

/-- Left poles of the shifted data at termination. -/
private theorem mem_left_shiftedData_at_limit (A B : List ℂ) (N : ℕ) :
    ((N + 1 : ℕ) : ℂ) ∈ (terminatingShiftedData A B N (-(N : ℂ))).a.take
      (terminatingShiftedData A B N (-(N : ℂ))).n := by
  simp [terminatingShiftedData, meijerHypergeomData, add_comm]

/-- Admissibility of the comparison contour. -/
private theorem admissible_comparisonData {A B : List ℂ} {N : ℕ} {a : ℂ} {M : MeijerGContour}
    (hM₀ : M.Admissible (terminatingShiftedData A B N (-(N : ℂ))))
    (hM : M.Admissible (terminatingShiftedData A B N a)) :
    M.Admissible (terminatingComparisonData A B N a) := by
  have hP : (terminatingComparisonData A B N a).Valid := by
    refine ⟨hM.1.1, ?_, ?_⟩
    · exact Nat.succ_le_succ hM.1.2.1
    · intro u hu v hv k
      rcases mem_left_comparisonData.mp hu with rfl | hu
      · have hv' := (mem_right_shiftedData (A := A) (a := a)).mp hv
        rw [hv', sub_self]
        intro e
        have H := congrArg Complex.re e
        simp only [zero_re, add_re, natCast_re, one_re] at H
        linarith [Nat.cast_nonneg (α := ℝ) k]
      · exact hM.1.2.2 u hu v hv k
  have hSeed := mem_left_shiftedData_at_limit A B N
  refine ⟨hP, hM.2.1, ⟨hM.2.2.1.1, ?_⟩, ⟨hM.2.2.2.1, ?_⟩⟩
  · intro u hu k t
    rcases mem_left_comparisonData.mp hu with rfl | hu
    · exact hM₀.2.2.1.2 _ hSeed k t
    · exact hM.2.2.1.2 u hu k t
  · intro u hu k
    rcases mem_left_comparisonData.mp hu with rfl | hu
    · exact hM₀.2.2.2.2 _ hSeed k
    · exact hM.2.2.2.2 u hu k

/-- Identify the left comparison poles. -/
private theorem comparison_left_pole_eq {N k : ℕ} (h : k ≤ N) :
    ((N + 1 : ℕ) : ℂ) - 1 - ((N - k : ℕ) : ℂ) = (k : ℂ) := by
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h]
  ring

/-- Identify the right comparison poles. -/
private theorem comparison_right_pole_eq {N k : ℕ} (h : N + 1 ≤ k) :
    ((N + 1 : ℕ) : ℂ) + ((k - (N + 1) : ℕ) : ℂ) = (k : ℂ) := by
  rw [Nat.cast_sub h]
  ring

/-- Inclusion of the comparison pole domain. -/
private theorem poleDomain_comparisonData_subset (A B : List ℂ) (N : ℕ) (a : ℂ) :
    (terminatingComparisonData A B N a).poleDomain ⊆
      (meijerHypergeomData (a :: A) B).poleDomain := by
  intro z hz
  refine ⟨?_, ?_⟩
  · intro b hb k
    obtain rfl := mem_right_hypergeomData.mp hb
    simp only [zero_add]
    by_cases h : k ≤ N
    · have hPole := hz.2 ((N + 1 : ℕ) : ℂ) (mem_left_comparisonData.mpr (Or.inl rfl)) (N - k)
      rwa [comparison_left_pole_eq h] at hPole
    · have hPole := hz.1 ((N + 1 : ℕ) : ℂ)
        ((mem_right_shiftedData (A := A) (a := a)).mpr rfl) (k - (N + 1))
      rwa [comparison_right_pole_eq (by omega : N + 1 ≤ k)] at hPole
  · intro u hu k
    exact hz.2 u (mem_left_comparisonData.mpr (Or.inr hu)) k

/-- Winding number difference for the comparison data. -/
private theorem windingDifference_comparisonData {A B : List ℂ} {N : ℕ} {a : ℂ}
    {L M : MeijerGContour} (hL : L.Admissible (meijerHypergeomData (a :: A) B))
    (hM : M.Admissible (terminatingComparisonData A B N a))
    (hkL : L.kind = .vertical) (hkM : M.kind = .vertical)
    {q : ℂ} (hq : q ∉ (meijerHypergeomData (a :: A) B).poleDomain) {c d : ℂ}
    (hc : Tendsto (fun t => L.winding q t) atTop (𝓝 c))
    (hd : Tendsto (fun t => M.winding q t) atTop (𝓝 d)) :
    c - d = -∑ j ∈ Finset.range (N + 1), (if q = (j : ℂ) then 1 else 0 : ℂ) := by
  classical
  rcases MeijerGParameters.notMem_poleDomain hq with ⟨b, hb, k, rfl⟩ | ⟨u, hu, k, rfl⟩
  · have hb' := mem_right_hypergeomData.mp hb
    subst b
    simp only [zero_add] at hc hd ⊢
    have hc' : c = -1 := tendsto_nhds_unique hc (by simpa [hkL] using hL.2.2.2.1 0 hb k)
    by_cases h : k ≤ N
    · have hD := hM.2.2.2.2 ((N + 1 : ℕ) : ℂ) (mem_left_comparisonData.mpr (Or.inl rfl)) (N - k)
      rw [comparison_left_pole_eq h, hkM] at hD
      have hd' : d = 0 := tendsto_nhds_unique hd (by simpa using hD)
      simp [hc', hd', Nat.cast_inj, Finset.mem_range, show k < N + 1 by omega]
    · have hD := hM.2.2.2.1 ((N + 1 : ℕ) : ℂ)
        ((mem_right_shiftedData (A := A) (a := a)).mpr rfl) (k - (N + 1))
      rw [comparison_right_pole_eq (by omega : N + 1 ≤ k), hkM] at hD
      have hd' : d = -1 := tendsto_nhds_unique hd (by simpa using hD)
      simp [hc', hd', Nat.cast_inj, Finset.mem_range, show ¬k < N + 1 by omega]
  · have hc' : c = 0 := tendsto_nhds_unique hc (by simpa [hkL] using hL.2.2.2.2 u hu k)
    have hD := hM.2.2.2.2 u (mem_left_comparisonData.mpr (Or.inr hu)) k
    have hd' : d = 0 := tendsto_nhds_unique hd (by simpa [hkM] using hD)
    have hne (j : ℕ) : u - 1 - (k : ℂ) ≠ j := by
      intro h
      apply hL.1.2.2 u hu 0 (mem_right_hypergeomData.mpr rfl) (k + j)
      push_cast
      linear_combination h
    simp [hc', hd', hne]

/-- Write a rising factorial as a product of consecutive factors. -/
private theorem pochhammer_eq_prod_range (z : ℂ) (n : ℕ) :
    pochhammer z n = ∏ j ∈ Finset.range n, (z + (j : ℂ)) := by
  induction n with
  | zero => simp [pochhammer_zero]
  | succ n ih => rw [pochhammer_succ, Finset.prod_range_succ, ih]

/-- Nonvanishing of a reflected rising factorial away from its roots. -/
private theorem pochhammer_neg_ne_zero_of_avoids (N : ℕ) (s : ℂ)
    (hs : ∀ k ≤ N, s ≠ (k : ℂ)) : pochhammer (-s) (N + 1) ≠ 0 := by
  rw [pochhammer_eq_prod_range]
  refine Finset.prod_ne_zero_iff.mpr fun k hk he => ?_
  exact hs k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (by linear_combination -he)

/-- Continuity and boundedness of the terminating weight. -/
private theorem continuous_bounded_terminating_weight {A B : List ℂ} {N : ℕ} {M : MeijerGContour}
    (hk : M.kind = .vertical)
    (hM : M.Admissible (terminatingShiftedData A B N (-(N : ℂ)))) :
    Continuous (fun t : ℝ => (pochhammer (-M.path t) (N + 1))⁻¹) ∧
      ∃ C ≥ 0, ∀ t : ℝ, ‖(pochhammer (-M.path t) (N + 1))⁻¹‖ ≤ C := by
  have hz (t : ℝ) : ∀ k ≤ N, M.path t ≠ (k : ℂ) := by
    intro k hk'
    have he := hM.2.2.1.2 ((N + 1 : ℕ) : ℂ) (mem_left_shiftedData_at_limit A B N) (N - k) t
    rwa [comparison_left_pole_eq hk'] at he
  let F (t : ℝ) := (pochhammer (-M.path t) (N + 1))⁻¹
  have hc : Continuous F :=
    ((ascPochhammer ℂ (N + 1)).continuous.comp M.smooth.continuous.neg).inv₀
      (fun t => pochhammer_neg_ne_zero_of_avoids N _ (hz t))
  refine ⟨hc, ?_⟩
  obtain ⟨U, hU, u, v, hg⟩ := hM.2.1
  rw [hk] at hg
  let T := U + |u.im| + |v.im| + 1
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-T) T)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 1, (zero_le_one.trans (le_max_right _ _)), fun t => ?_⟩
  by_cases ht : t ∈ Icc (-T) T
  · exact (hC t ht).trans (le_max_left _ _)
  have hIm : 1 ≤ |(M.path t).im| := by
    rcases not_and_or.mp (show ¬(-T ≤ t ∧ t ≤ T) from ht) with hl | hr
    · have hlt : t < -T := lt_of_not_ge hl
      have hU' : t ≤ -U := by dsimp only [T] at hlt; linarith [abs_nonneg u.im, abs_nonneg v.im]
      rw [hg.1 t hU', add_im, mul_im]
      simp only [I_re, I_im, ofReal_im, ofReal_re, zero_mul, one_mul, zero_add]
      exact (show 1 ≤ -(u.im + t) by
        dsimp only [T] at hlt
        linarith [le_abs_self u.im, abs_nonneg v.im]).trans (neg_le_abs _)
    · have hlt : T < t := lt_of_not_ge hr
      have hU' : U ≤ t := by dsimp only [T] at hlt; linarith [abs_nonneg u.im, abs_nonneg v.im]
      rw [hg.2 t hU', add_im, mul_im]
      simp only [I_re, I_im, ofReal_im, ofReal_re, zero_mul, one_mul, zero_add]
      exact (show 1 ≤ v.im + t by
        dsimp only [T] at hlt
        linarith [neg_le_abs v.im, abs_nonneg u.im]).trans (le_abs_self _)
  have hN : 1 ≤ ‖pochhammer (-M.path t) (N + 1)‖ := by
    rw [pochhammer_eq_prod_range, Complex.norm_prod]
    refine Finset.one_le_prod₀ fun k _ => hIm.trans ?_
    simpa only [add_im, neg_im, natCast_im, add_zero, abs_neg] using
      abs_im_le_norm (-M.path t + (k : ℂ))
  rw [norm_inv]
  exact (inv_le_one_of_one_le₀ hN).trans (le_max_right _ _)

/-- Express the kernel by the shifted kernel times a rational weight. -/
private theorem meijerGKernelLog_eq_weighted_shifted {A B : List ℂ} (N : ℕ) (a w s : ℂ)
    (hs : ∀ k : ℕ, s ≠ (k : ℂ)) :
    meijerGKernelLog (meijerHypergeomData (a :: A) B) w s =
      (pochhammer (-s) (N + 1))⁻¹ * meijerGKernelLog (terminatingShiftedData A B N a) w s := by
  have hn : ∀ k : ℕ, -s ≠ -(k : ℂ) := fun k h => hs k (neg_injective h)
  have hP := pochhammer_neg_ne_zero_of_avoids N s fun k _ => hs k
  have hΓ := (div_eq_iff (Gamma_ne_zero hn)).mp
    (Gamma_add_nat_div_Gamma_eq (n := N + 1) (-s) hn)
  have he : Gamma (((N + 1 : ℕ) : ℂ) - s) * (pochhammer (-s) (N + 1))⁻¹ = Gamma (-s) := by
    rw [show ((N + 1 : ℕ) : ℂ) - s = -s + ((N + 1 : ℕ) : ℂ) by ring, hΓ,
      mul_comm (pochhammer (-s) (N + 1)), mul_assoc, mul_inv_cancel₀ hP, mul_one]
  simp only [meijerGKernelLog, terminatingShiftedData, meijerHypergeomData,
    List.map_cons, List.take_succ_cons, List.take_zero, List.map_nil, List.prod_cons, List.prod_nil,
    List.drop_succ_cons, List.drop_zero, mul_one, zero_sub]
  rw [← he]
  ring

/-- Uniform bound for the integrals near termination. -/
private theorem bounded_terminating_integrals {A B : List ℂ} {N : ℕ} {M : MeijerGContour}
    (hpq : B.length + 1 < A.length + 1) (hk : M.kind = .vertical)
    (hM₀ : M.Admissible (terminatingShiftedData A B N (-(N : ℂ)))) {z : ℂ} {H : ℝ → ℝ}
    (hH : Integrable H) (hDom : ∀ᶠ a : ℂ in 𝓝 (-(N : ℂ)),
      M.Admissible (terminatingShiftedData A B N a) ∧ ∀ t : ℝ,
        ‖deriv M.path t * meijerGKernelLog (terminatingShiftedData A B N a) (log (-z)) (M.path t)‖
          ≤ H t) :
    ∃ C : ℝ, ∀ᶠ a : ℂ in 𝓝 (-(N : ℂ)), M.Admissible (terminatingComparisonData A B N a) ∧
      let F (t : ℝ) := deriv M.path t * meijerGKernelLog (meijerHypergeomData (a :: A) B)
        (log (-z)) (M.path t)
      Integrable F ∧ ‖∫ t : ℝ, F t‖ ≤ C := by
  obtain ⟨hc, C, hC₀, hC⟩ := continuous_bounded_terminating_weight hk hM₀
  refine ⟨C * ∫ t : ℝ, H t, ?_⟩
  filter_upwards [hDom] with a ha
  let P := meijerHypergeomData (a :: A) B
  let Q := terminatingShiftedData A B N a
  let w := log (-z)
  let F (t : ℝ) := deriv M.path t * meijerGKernelLog P w (M.path t)
  let G (t : ℝ) := deriv M.path t * meijerGKernelLog Q w (M.path t)
  let W (t : ℝ) := (pochhammer (-M.path t) (N + 1))⁻¹
  have hS := admissible_comparisonData hM₀ ha.1
  have he : F = fun t => W t * G t := by
    funext t
    have hDom : M.path t ∈ P.poleDomain := poleDomain_comparisonData_subset A B N a
      ⟨fun b hb k => hS.2.2.1.1 b hb k t, fun u hu k => hS.2.2.1.2 u hu k t⟩
    have hs (k : ℕ) : M.path t ≠ (k : ℂ) := by
      simpa only [zero_add] using hDom.1 0 (mem_right_hypergeomData.mpr rfl) k
    change deriv M.path t * meijerGKernelLog P w (M.path t) = _
    rw [meijerGKernelLog_eq_weighted_shifted N a w _ hs]
    dsimp only [W, G, Q]
    ring
  have hQ : Q.q < Q.p := by
    simpa only [Q, terminatingShiftedData_p, terminatingShiftedData_q] using hpq
  have hQw : MeijerGContourRegion Q M.kind w := hk.symm ▸
    verticalRegion_of_q_lt_p hQ rfl (terminatingShiftedData_p A B N _).symm z
  have hGi : Integrable G := integrable_meijerG_contour ha.1 hQw
  have hbound (t : ℝ) : ‖F t‖ ≤ C * H t := by
    rw [he, norm_mul]
    exact mul_le_mul (hC t) (ha.2 t) (norm_nonneg _) hC₀
  have hFi : Integrable F := (hH.const_mul C).mono' (he.symm ▸
    hc.aestronglyMeasurable.mul hGi.aestronglyMeasurable) (Eventually.of_forall hbound)
  refine ⟨hS, hFi, (norm_integral_le_integral_norm F).trans ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hFi.norm (hH.const_mul C) hbound

/-- Gamma normalization of the terminating hypergeometric branch. -/
private def terminatingNormalization (A B : List ℂ) (a : ℂ) : ℂ :=
  gammaProduct (B : Multiset ℂ) / gammaProduct ((a :: A) : Multiset ℂ) * (2 * (π : ℂ) * I)⁻¹

/-- Limit of the gamma normalization at termination. -/
private theorem tendsto_terminatingNormalization (A B : List ℂ) (N : ℕ) :
    Tendsto (terminatingNormalization A B) (𝓝[≠] (-(N : ℂ))) (𝓝 0) := by
  let c := gammaProduct (B : Multiset ℂ) / gammaProduct (A : Multiset ℂ) * (2 * (π : ℂ) * I)⁻¹
  have h : ContinuousAt (fun a => (Gamma a)⁻¹) (-(N : ℂ)) :=
    differentiable_one_div_Gamma.continuous.continuousAt
  have H := h.tendsto.mono_left (show 𝓝[≠] (-(N : ℂ)) ≤ 𝓝 (-(N : ℂ)) from nhdsWithin_le_nhds)
  have he := H.const_mul c
  simp only [Gamma_neg_nat_eq_zero, inv_zero, mul_zero] at he
  refine he.congr' (Eventually.of_forall fun a => ?_)
  have hA : gammaProduct ((a :: A) : Multiset ℂ) = Gamma a * gammaProduct (A : Multiset ℂ) := by
    simp [gammaProduct]
  simp only [terminatingNormalization, c, hA, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Continuity of the truncated series in an additional upper parameter. -/
private theorem continuous_generalizedHypergeometricTruncated_upper_cons (A B : List ℂ) (N : ℕ)
    (z : ℂ) : Continuous (fun a : ℂ => generalizedHypergeometricTruncated N
      ((a :: A) : Multiset ℂ) (B : Multiset ℂ) z) := by
  unfold generalizedHypergeometricTruncated
  refine continuous_finsetSum _ fun k _ => ?_
  change Continuous (fun a => generalizedHypergeometricCoeff (a ::ₘ (A : Multiset ℂ))
    (B : Multiset ℂ) k * z ^ k)
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  exact (((ascPochhammer ℂ k).continuous.mul_const _).div_const _).mul_const _

/-- Separate a finite truncation from the contour integral. -/
private theorem meijerHypergeomBranch_eq_truncation_add_integral {A B : List ℂ} {N : ℕ} {a z : ℂ}
    (hpq : B.length + 1 < A.length + 1) (hA : LowerParametersRegular ((a :: A) : Multiset ℂ))
    (hB : LowerParametersRegular (B : Multiset ℂ)) (hz : z ≠ 0)
    {M : MeijerGContour} (hkM : M.kind = .vertical)
    (hM : M.Admissible (terminatingComparisonData A B N a))
    (hMi : Integrable (fun t : ℝ => deriv M.path t *
      meijerGKernelLog (meijerHypergeomData (a :: A) B) (log (-z)) (M.path t))) :
    meijerHypergeomBranch (a :: A) B z =
      generalizedHypergeometricTruncated N ((a :: A) : Multiset ℂ) (B : Multiset ℂ) z +
        terminatingNormalization A B a * ∫ t : ℝ, deriv M.path t *
          meijerGKernelLog (meijerHypergeomData (a :: A) B) (log (-z)) (M.path t) := by
  let P := meijerHypergeomData (a :: A) B
  let w := log (-z)
  let GA := gammaProduct ((a :: A) : Multiset ℂ)
  let GB := gammaProduct (B : Multiset ℂ)
  let κ : ℂ := 2 * (π : ℂ) * I
  let C (k : ℕ) := regularizedHGFunCoeff ((a :: A) : Multiset ℂ) (B : Multiset ℂ) k * z ^ k
  have hP : P.Valid := valid_meijerHypergeomData hA
  have hCount : P.q < P.p := by
    simpa [P, meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q] using hpq
  have hn : P.n = P.p := by simp [P, meijerHypergeomData, MeijerGParameters.p]
  have hw : MeijerGContourRegion P .vertical w := verticalRegion_of_q_lt_p hCount rfl hn z
  obtain ⟨L, hkL, hL⟩ := meijerG_contour_exists P hP .vertical
  have hLw : MeijerGContourRegion P L.kind w := hkL.symm ▸ hw
  have hCircle (k : ℕ) : ∃ K : Cycle, K.IsIn P.poleDomain ∧
      (∀ s ∉ P.poleDomain, Cycle.windingNumber s K = if s = (k : ℂ) then 1 else 0) ∧
        Cycle.integral (meijerGKernelLog P w) K = -κ * (GA * C k) := by
    obtain ⟨hU, hB', hC, hSign⟩ := meijerHypergeomData_residue_factors (a :: A) B w
    obtain ⟨K, hK, hW, hI⟩ := exists_single_bottom_residue_circle hP (show P.m = 1 from rfl) w k
    refine ⟨K, hK, ?_, ?_⟩
    · have h0 : P.b[0]! = 0 := by simp [P, meijerHypergeomData]
      simpa only [h0, zero_add] using hW
    · have hExp : -exp w = z := by dsimp only [w]; rw [exp_log (neg_ne_zero.mpr hz), neg_neg]
      change meijerResidueUpper P 0 = ((a :: A) : Multiset ℂ) at hU
      change meijerResidueLower P 0 = (B : Multiset ℂ) at hB'
      change meijerResidueRegularCoeff P 0 w = GA at hC
      change meijerParity P = -1 at hSign
      rw [hU, hB', hC, hSign, neg_one_mul, hExp] at hI
      exact hI
  have hI := meijerG_integral_vertical_sub_eq_residues hL hM hkL hkM
    (poleDomain_comparisonData_subset A B N a) hw hMi (Finset.range (N + 1))
    (fun k : ℕ => (k : ℂ)) (fun k => GA * C k)
    (fun q hq {_ _} hc hd => windingDifference_comparisonData hL hM hkL hkM hq hc hd)
    (fun k _ => hCircle k)
  rw [← Finset.mul_sum] at hI
  have hValue : MeijerGHasValueLog P w (κ⁻¹ *
      ∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t)) :=
    ⟨L, hL, hLw, integrable_meijerG_contour hL hLw, rfl⟩
  have hTr : generalizedHypergeometricTruncated N ((a :: A) : Multiset ℂ) (B : Multiset ℂ) z =
      GB * ∑ k ∈ Finset.range (N + 1), C k := by
    rw [generalizedHypergeometricTruncated, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [generalizedHypergeometricCoeff_eq_gamma_mul_regularized hB]
      dsimp only [C, GB]
      ring
  have hκ : κ ≠ 0 := by simp [κ, ofReal_ne_zero.mpr Real.pi_ne_zero, I_ne_zero]
  have hGA : GA ≠ 0 := gammaProduct_ne_zero hA
  have hCancel : GB / GA * κ⁻¹ * κ * GA = GB := by
    field_simp [hGA, hκ]
  rw [meijerHypergeomBranch, ite_eq_right hz, meijerGLog_eq_of_value hValue, hTr,
    terminatingNormalization]
  change GB / GA * (κ⁻¹ * (∫ t : ℝ, deriv L.path t * meijerGKernelLog P w (L.path t))) =
    GB * (∑ k ∈ Finset.range (N + 1), C k) + GB / GA * κ⁻¹ *
      ∫ t : ℝ, deriv M.path t * meijerGKernelLog P w (M.path t)
  linear_combination (GB / GA * κ⁻¹) * hI + (∑ k ∈ Finset.range (N + 1), C k) * hCancel

/-- Terminating limit when the upper parameter count is larger. -/
private theorem meijerHypergeomBranch_terminating_limit_of_gt {A B : List ℂ}
    (hpq : B.length + 1 < A.length + 1) (hB : LowerParametersRegular (B : Multiset ℂ))
    (hA : LowerParametersRegular (A : Multiset ℂ)) (N : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a : ℂ => meijerHypergeomBranch (a :: A) B z) (𝓝[≠] (-(N : ℂ)))
      (𝓝 (generalizedHypergeometricTruncated N ((-(N : ℂ)) ::ₘ (A : Multiset ℂ))
        (B : Multiset ℂ) z)) := by
  obtain ⟨M, hk, hM, H, hH, hD⟩ := exists_verticalContour_terminatingShiftedData hpq hA N z
  obtain ⟨C, hC⟩ := bounded_terminating_integrals hpq hk hM hH hD
  let J (a : ℂ) := ∫ t : ℝ, deriv M.path t *
    meijerGKernelLog (meijerHypergeomData (a :: A) B) (log (-z)) (M.path t)
  have hF : 𝓝[≠] (-(N : ℂ)) ≤ 𝓝 (-(N : ℂ)) := nhdsWithin_le_nhds
  have hRem : Tendsto (fun a => terminatingNormalization A B a * J a)
      (𝓝[≠] (-(N : ℂ))) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := (tendsto_terminatingNormalization A B N).norm.mul_const C
    simp only [norm_zero, zero_mul] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H
    filter_upwards [hC.filter_mono hF] with a ha
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ha.2.2 (norm_nonneg _)
  have hTr := (continuous_generalizedHypergeometricTruncated_upper_cons A B N z).continuousAt
    (x := -(N : ℂ))
  have hLim := (hTr.tendsto.mono_left hF).add hRem
  rw [add_zero] at hLim
  refine hLim.congr' ?_
  filter_upwards [hC.filter_mono hF, eventually_regular_upper_cons hA N] with a ha hreg
  exact (meijerHypergeomBranch_eq_truncation_add_integral hpq hreg hB hz hk ha.1 ha.2.1).symm

/-- Terminating upper poles are retained as limits of the whole normalized G product. -/
@[dlmf 16.18.E1]
theorem generalizedHypergeometric_meijerG_terminating_limit (A B : List ℂ)
    (hB : LowerParametersRegular (B:Multiset ℂ))
    (hA : LowerParametersRegular (A:Multiset ℂ)) (N : ℕ) {z : ℂ} (hz : z∈cutPlane) :
    Tendsto (fun a : ℂ => meijerHypergeomBranch (a::A) B z) (𝓝[≠] (-(N:ℂ)))
      (𝓝 (generalizedHypergeometricTruncated N ((-(N:ℂ))::ₘ(A:Multiset ℂ)) (B:Multiset ℂ) z)) := by
  by_cases he : z = 0
  · subst z
    have h : generalizedHypergeometricTruncated N ((-(N : ℂ)) ::ₘ (A : Multiset ℂ))
        (B : Multiset ℂ) 0 = 1 := by
      rw [generalizedHypergeometricTruncated, Finset.sum_eq_single 0]
      · simp [generalizedHypergeometricCoeff, pochhammerProduct, pochhammer_zero]
      · intro k _ hk
        simp [zero_pow hk]
      · simp
    rw [h]
    simpa only [meijerHypergeomBranch, ↓reduceIte] using tendsto_const_nhds (x := (1 : ℂ))
  · rcases le_or_gt (A.length + 1) (B.length + 1) with h | h
    · exact meijerHypergeomBranch_terminating_limit_of_count A B h hB hA N hz
    · exact meijerHypergeomBranch_terminating_limit_of_gt h hB hA N he

end DLMF.Hypergeometric
