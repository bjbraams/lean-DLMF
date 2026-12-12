/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.RootIsolation
import all DLMF.Mathieu.Noninteger.SmallQ
import all DLMF.Mathieu.Noninteger.EigenfunctionData
import all DLMF.Mathieu.Noninteger.Properties
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Counting the noninteger Mathieu characteristic roots

Rouché's theorem preserves the zero count inside a circle that avoids the characteristic roots
during continuation. The roots at zero coupling are simple and indexed by the Fourier modes.
The continued eigenvalues remain distinct, so they account for the full count.
-/

noncomputable section

open Complex Set Filter Metric
open scoped Real Topology

namespace DLMF.Mathieu

/-- Cosine of π times the order is invariant under even integral shifts. -/
private theorem cos_pi_mul_add_two_mul_int (ν : ℂ) (n : ℤ) :
    Complex.cos (π * (ν + 2 * n)) = Complex.cos (π * ν) := by
  rw [show (π : ℂ) * (ν + 2 * n) = π * ν + n * (2 * π) by ring,
    Complex.cos_add_int_mul_two_pi]

/-- Even integral shifts preserve Mathieu characteristic exponents. -/
private theorem isMathieuCharExp_add_two_mul_iff (ν q a : ℂ) (n : ℤ) :
    IsMathieuCharExp a q (ν + 2 * n) ↔ IsMathieuCharExp a q ν := by
  simp only [IsMathieuCharExp, cos_pi_mul_add_two_mul_int]

/-- Characteristic function in the spectral variable. -/
private def mathieuCharacteristic (ν q a : ℂ) : ℂ := localCharacteristic ν (q, a)

/-- Zeros of the characteristic function correspond to characteristic exponents. -/
private theorem mathieuCharacteristic_eq_zero {ν q a : ℂ} :
    mathieuCharacteristic ν q a = 0 ↔ IsMathieuCharExp a q ν := by
  exact sub_eq_zero.trans eq_comm

/-- Analyticity of the Mathieu characteristic function. -/
private theorem analyticAt_mathieuCharacteristic (ν q a : ℂ) :
    AnalyticAt ℂ (mathieuCharacteristic ν q) a :=
  (analyticAt_localCharacteristic ν (q, a)).comp (analyticAt_const.prod analyticAt_id)

/-- Continuity of the characteristic function along a segment. -/
private theorem continuous_mathieuCharacteristic_segment (ν q : ℂ) :
    Continuous (fun p : ℂ × ℝ => mathieuCharacteristic ν ((p.2 : ℂ) * q) p.1) :=
  (continuous_iff_continuousAt.mpr fun p => (analyticAt_localCharacteristic ν p).continuousAt).comp
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const |>.prodMk continuous_fst)

/-- Exclude characteristic roots on the bounding circle. -/
private theorem mathieuCharacteristic_ne_zero_of_sphere {ν q : ℂ} {R : ℝ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hR : ∀ n : ℤ, 2 * ‖q‖ < |R - ‖mathieuDiagonal ν n‖|)
    {t : ℝ} (ht : t ∈ Icc 0 1) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) :
    mathieuCharacteristic ν ((t : ℂ) * q) z ≠ 0 :=
  mathieuCharacteristic_eq_zero.not.mpr (mathieuCharExp_ne_sphere hν hR ht hz)

/-- Local Rouché estimate for the characteristic function. -/
private theorem eventually_mathieuCharacteristic_rouche {ν q : ℂ} {R : ℝ} {t₀ : ℝ}
    (h₀ : ∀ z ∈ sphere (0 : ℂ) R, mathieuCharacteristic ν ((t₀ : ℂ) * q) z ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, ∀ z ∈ sphere (0 : ℂ) R,
      ‖mathieuCharacteristic ν ((t₀ : ℂ) * q) z -
        mathieuCharacteristic ν (((t : ℝ) : ℂ) * q) z‖ <
      ‖mathieuCharacteristic ν ((t₀ : ℂ) * q) z‖ := by
  let F := fun p : ℂ × ℝ => mathieuCharacteristic ν ((p.2 : ℂ) * q) p.1
  let F₀ := fun p : ℂ × ℝ => mathieuCharacteristic ν ((t₀ : ℂ) * q) p.1
  let U := {p | ‖F₀ p - F p‖ < ‖F₀ p‖}
  have hF := continuous_mathieuCharacteristic_segment ν q
  have hF₀ : Continuous F₀ :=
    hF.comp (continuous_fst.prodMk continuous_const)
  have hU : IsOpen U := isOpen_lt (hF₀.sub hF).norm hF₀.norm
  have hprod : U ∈ (𝓝ˢ (sphere (0 : ℂ) R)) ×ˢ 𝓝 t₀ :=
    (isCompact_sphere _ _).mem_nhdsSet_prod_of_forall fun z hz => by
      rw [← nhds_prod_eq]
      apply hU.mem_nhds
      change ‖F₀ (z,t₀) - F (z,t₀)‖ < ‖F₀ (z,t₀)‖
      simpa only [F, F₀, sub_self, norm_zero, norm_pos_iff] using h₀ z hz
  obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hprod
  filter_upwards [hW] with t ht z hz
  exact hVW (show (z, t) ∈ V ×ˢ W from ⟨subset_of_mem_nhdsSet hV hz, ht⟩)

/-- Root count in the disk with analytic multiplicities. -/
private def mathieuRootCount (ν q : ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt (mathieuCharacteristic ν q) z

/-- Compare the root count with its value at zero coupling. -/
private theorem mathieuRootCount_eq_zero_coupling {ν q : ℂ} {R : ℝ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hR : ∀ n : ℤ, 2 * ‖q‖ < |R - ‖mathieuDiagonal ν n‖|) :
    mathieuRootCount ν q R = mathieuRootCount ν 0 R := by
  let count (t : Icc (0 : ℝ) 1) := mathieuRootCount ν ((t.1 : ℂ) * q) R
  have hc : IsLocallyConstant count := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have h := eventually_mathieuCharacteristic_rouche (t₀ := t₀.1)
      (fun z hz => mathieuCharacteristic_ne_zero_of_sphere hν hR t₀.2 hz)
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with t ht
    exact (TauCeti.rouche (fun z _ => analyticAt_mathieuCharacteristic _ _ z)
      (fun z _ => analyticAt_mathieuCharacteristic _ _ z) ht).symm
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Icc
  have he := hc.apply_eq_of_preconnectedSpace ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  simpa only [count, ofReal_one, one_mul, ofReal_zero, zero_mul] using he

/-- Characteristic roots inside the counting disk. -/
private def mathieuRoots (ν q : ℂ) (R : ℝ) : Set ℂ :=
  {z ∈ ball 0 R | mathieuCharacteristic ν q z = 0}

/-- Finiteness of the characteristic roots in the disk. -/
private theorem finite_mathieuRoots {ν q : ℂ} {R : ℝ}
    (h₀ : ∃ w, mathieuCharacteristic ν q w ≠ 0) : (mathieuRoots ν q R).Finite := by
  obtain ⟨w, hw⟩ := h₀
  have ha : AnalyticOnNhd ℂ (mathieuCharacteristic ν q) univ :=
    fun z _ => analyticAt_mathieuCharacteristic _ _ z
  exact (ha.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ w) hw (isCompact_closedBall (0 : ℂ) R) (subset_univ _)).subset
      (fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩)

/-- Positive order of vanishing characterizes a characteristic root. -/
private theorem mathieuCharacteristic_order_pos_iff {ν q z : ℂ}
    (h₀ : ∃ w, mathieuCharacteristic ν q w ≠ 0) :
    0 < analyticOrderNatAt (mathieuCharacteristic ν q) z ↔
      mathieuCharacteristic ν q z = 0 := by
  obtain ⟨w, hw⟩ := h₀
  have hn : analyticOrderAt (mathieuCharacteristic ν q) z ≠ ⊤ := fun ho =>
    hw (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
      (analyticAt_mathieuCharacteristic ν q)).mp ho) w)
  simp [analyticOrderNatAt, Nat.pos_iff_ne_zero, analyticOrderAt_eq_zero,
    analyticAt_mathieuCharacteristic, hn]

/-- Sum root multiplicities over the finite root set. -/
private theorem mathieuRootCount_eq_sum {ν q : ℂ} {R : ℝ}
    (h₀ : ∃ w, mathieuCharacteristic ν q w ≠ 0) :
    mathieuRootCount ν q R =
      ∑ z ∈ (finite_mathieuRoots (R := R) h₀).toFinset,
        analyticOrderNatAt (mathieuCharacteristic ν q) z := by
  have hs : ball (0 : ℂ) R ∩ Function.support (analyticOrderNatAt (mathieuCharacteristic ν q)) =
      mathieuRoots ν q R := by
    ext z
    simp only [mem_inter_iff, Function.mem_support, ← Nat.pos_iff_ne_zero,
      mathieuCharacteristic_order_pos_iff h₀, mathieuRoots, mem_ofPred_eq]
  rw [mathieuRootCount, ← finsum_mem_inter_support, hs,
    finsum_mem_eq_finite_toFinset_sum _ (finite_mathieuRoots h₀)]

/-- The number of distinct roots is bounded by the multiplicity count. -/
private theorem mathieuRoots_card_le_count {ν q : ℂ} {R : ℝ}
    (h₀ : ∃ w, mathieuCharacteristic ν q w ≠ 0) :
    (finite_mathieuRoots (R := R) h₀).toFinset.card ≤ mathieuRootCount ν q R := by
  rw [mathieuRootCount_eq_sum h₀]
  calc
    _ = ∑ _ ∈ (finite_mathieuRoots (R := R) h₀).toFinset, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun z hz => (mathieuCharacteristic_order_pos_iff h₀).mpr
      (((finite_mathieuRoots h₀).mem_toFinset.mp hz).2)

/-- Characterize the characteristic roots at zero coupling. -/
private theorem mathieuCharacteristic_zero_coupling_eq_zero {ν a : ℂ} :
    mathieuCharacteristic ν 0 a = 0 ↔ ∃ n : ℤ, a = mathieuDiagonal ν n := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · intro h
    obtain ⟨s, rfl⟩ : ∃ s : ℂ, s ^ 2 = a := ⟨Complex.sqrt a, Complex.sq_sqrt a⟩
    change localCharacteristic ν (0, s ^ 2) = 0 at h
    rw [localCharacteristic_q_zero, Complex.cos_sub_cos] at h
    rcases mul_eq_zero.mp h with h₁ | h₂
    · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp
        ((mul_eq_zero.mp h₁).resolve_left (by norm_num : (-2 : ℂ) ≠ 0))
      have hh : s = -(ν + 2 * (-k : ℤ)) := by
        apply mul_left_cancel₀ hπ
        push_cast
        linear_combination 2 * hk
      refine ⟨-k, ?_⟩
      simp only [mathieuDiagonal, hh, neg_sq]
    · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h₂
      refine ⟨k, congrArg (· ^ 2) (mul_left_cancel₀ hπ ?_)⟩
      linear_combination 2 * hk
  · rintro ⟨n, rfl⟩
    change localCharacteristic ν (0, (ν + 2 * n) ^ 2) = 0
    rw [localCharacteristic_q_zero, cos_pi_mul_add_two_mul_int, sub_self]

/-- Multiplicity of a characteristic root at zero coupling. -/
private theorem mathieuCharacteristic_zero_coupling_order {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (n : ℤ) :
    analyticOrderNatAt (mathieuCharacteristic ν 0) (mathieuDiagonal ν n) = 1 := by
  have he : mathieuCharacteristic ν 0 = mathieuCharacteristic (ν + 2 * n) 0 :=
    funext fun a => by simp only [mathieuCharacteristic, localCharacteristic,
      cos_pi_mul_add_two_mul_int]
  have hderiv := deriv_localCharacteristic_ne_zero (intCast_ne_add_two_mul_of_not_int hν n)
  change deriv (mathieuCharacteristic (ν + 2 * n) 0) (mathieuDiagonal ν n) ≠ 0 at hderiv
  rw [← he] at hderiv
  have hzero : mathieuCharacteristic ν 0 (mathieuDiagonal ν n) = 0 :=
    mathieuCharacteristic_zero_coupling_eq_zero.mpr ⟨n, rfl⟩
  have ha := analyticAt_mathieuCharacteristic ν 0 (mathieuDiagonal ν n)
  rw [analyticOrderNatAt, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hderiv]
  rfl

/-- The zero coupling root count equals the number of distinct roots. -/
private theorem mathieuZeroRoots_card_eq_count {ν : ℂ} {R : ℝ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (h₀ : ∃ w, mathieuCharacteristic ν 0 w ≠ 0) :
    (finite_mathieuRoots (R := R) h₀).toFinset.card = mathieuRootCount ν 0 R := by
  rw [mathieuRootCount_eq_sum h₀]
  symm
  calc
    _ = ∑ _ ∈ (finite_mathieuRoots (R := R) h₀).toFinset, 1 := by
      apply Finset.sum_congr rfl
      intro z hz
      have hr : mathieuCharacteristic ν 0 z = 0 := ((finite_mathieuRoots h₀).mem_toFinset.mp hz).2
      obtain ⟨n, rfl⟩ := mathieuCharacteristic_zero_coupling_eq_zero.mp hr
      exact mathieuCharacteristic_zero_coupling_order hν n
    _ = _ := by simp

/-- An eigenvalue path realizes the prescribed characteristic exponent. -/
private theorem IsMathieuLambdaPath.isMathieuCharExp {ν q : ℂ} {Λ : ℝ → ℂ}
    {c : ℝ → ℤ → ℂ} (h : IsMathieuLambdaPath ν q Λ c) (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {t : ℝ} (ht : t ∈ Icc 0 1) : IsMathieuCharExp (Λ t) ((t : ℂ) * q) ν := by
  have h₁ := isFloquetSolution_tsum_of_isMeCoeffSeq (h.isMeCoeffSeq t ht)
  have h₂ := isFloquetSolution_tsum_of_isMeCoeffSeq
    ((isMathieuLambdaPath_neg_nu h).isMeCoeffSeq t ht)
  refine (isMathieuCharExp_of_isFloquetSolution_pair hν h₁ ?_).2
  convert h₂ using 1
  funext z
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1
  funext n
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 2
  ring

/-- A continuous eigenvalue path cannot cross the bounding circle. -/
private theorem mathieuLambdaPath_stays_in_disk {ν q : ℂ} {R : ℝ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hR : ∀ n : ℤ, 2 * ‖q‖ < |R - ‖mathieuDiagonal ν n‖|) {n : ℤ}
    {Λ : ℝ → ℂ} {c : ℝ → ℤ → ℂ} (h : IsMathieuLambdaPath (ν + 2 * n) q Λ c)
    (hinit : mathieuDiagonal ν n ∈ ball 0 R) : Λ 1 ∈ ball 0 R := by
  by_contra hlast
  rw [mem_ball_zero_iff, not_lt] at hlast
  have hi : ‖Λ 0‖ < R := by rw [h.lambda_zero]; exact mem_ball_zero_iff.mp hinit
  obtain ⟨t, ht, hnorm⟩ := intermediate_value_Icc zero_le_one h.continuousOn_lambda.norm
    ⟨hi.le, hlast⟩
  have hz : Λ t ∈ sphere 0 R := mem_sphere_zero_iff_norm.mpr hnorm
  exact mathieuCharExp_ne_sphere hν hR ht hz ((isMathieuCharExp_add_two_mul_iff ν _ _ n).mp
    (h.isMathieuCharExp (intCast_ne_add_two_mul_of_not_int hν n) ht))

/-- Existence of an index for a Mathieu eigenvalue. -/
private theorem exists_mathieuLambda_index {ν q a : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : ∀ n : ℤ, MathieuNormalSegment (ν + 2 * n) q) (ha : IsMathieuCharExp a q ν) :
    ∃ n : ℤ, a = mathieuLambda (ν + 2 * n) q := by
  classical
  obtain ⟨R, hR₀, haR, hR⟩ := exists_mathieuDiagonal_separating_radius ν (2 * ‖q‖) ‖a‖
  have hne (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∃ w, mathieuCharacteristic ν ((t : ℂ) * q) w ≠ 0 :=
    ⟨R, mathieuCharacteristic_ne_zero_of_sphere hν hR ht (mem_sphere_zero_iff_norm.mpr
      (by rw [norm_real, Real.norm_of_nonneg hR₀.le]))⟩
  have h₀ : ∃ w, mathieuCharacteristic ν 0 w ≠ 0 := by simpa using hne 0 ⟨le_rfl, zero_le_one⟩
  have h₁ : ∃ w, mathieuCharacteristic ν q w ≠ 0 := by simpa using hne 1 ⟨zero_le_one, le_rfl⟩
  let S : Set ℤ := {n | mathieuDiagonal ν n ∈ ball 0 R}
  have hS : S.Finite := Set.Finite.of_injOn (t := mathieuRoots ν 0 R)
    (f := mathieuDiagonal ν)
    (fun n hn => ⟨hn, mathieuCharacteristic_zero_coupling_eq_zero.mpr ⟨n, rfl⟩⟩)
    (injective_mathieuDiagonal hν).injOn (finite_mathieuRoots h₀)
  have hS₀ : hS.toFinset.image (mathieuDiagonal ν) = (finite_mathieuRoots (R := R)
    h₀).toFinset := by
    ext z
    constructor
    · rintro hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      exact (finite_mathieuRoots (R := R) h₀).mem_toFinset.mpr ⟨hS.mem_toFinset.mp hn,
        mathieuCharacteristic_zero_coupling_eq_zero.mpr ⟨n, rfl⟩⟩
    · intro hz
      obtain ⟨hb, hr⟩ := (finite_mathieuRoots (R := R) h₀).mem_toFinset.mp hz
      obtain ⟨n, rfl⟩ := mathieuCharacteristic_zero_coupling_eq_zero.mp hr
      exact Finset.mem_image.mpr ⟨n, hS.mem_toFinset.mpr hb, rfl⟩
  choose Λ c hp hl _ using fun n => exists_isMathieuLambdaPath_mathieuLambdaData (hq n)
  have hl' (n : ℤ) : Λ n 1 = mathieuLambda (ν + 2 * n) q :=
    (hl n).trans (mathieuLambda_of_not_int (intCast_ne_add_two_mul_of_not_int hν n) q).symm
  have hinj : Function.Injective (fun n => Λ n 1) := fun m n he => by
    by_contra hmn
    exact ((hp m).lambda_ne hν hmn (hp n) ⟨zero_le_one, le_rfl⟩) he
  by_contra! hn
  let Z := hS.toFinset.image (fun n => Λ n 1)
  have haZ : a ∉ Z := fun h => by
    obtain ⟨n, _, he⟩ := Finset.mem_image.mp h
    exact hn n (he.symm.trans (hl' n))
  have hsub : insert a Z ⊆ (finite_mathieuRoots (R := R) h₁).toFinset := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (finite_mathieuRoots (R := R) h₁).mem_toFinset.mpr ⟨mem_ball_zero_iff.mpr haR,
        mathieuCharacteristic_eq_zero.mpr ha⟩
    · obtain ⟨n, hn', rfl⟩ := Finset.mem_image.mp hz
      exact (finite_mathieuRoots (R := R) h₁).mem_toFinset.mpr
        ⟨mathieuLambdaPath_stays_in_disk hν hR (hp n) (hS.mem_toFinset.mp hn'),
          mathieuCharacteristic_eq_zero.mpr ((isMathieuCharExp_add_two_mul_iff ν q _ n).mp
            ((hl' n).symm ▸ isMathieuCharExp_mathieuLambda
              (intCast_ne_add_two_mul_of_not_int hν n) (hq n)))⟩
  have hbound := (Finset.card_le_card hsub).trans (mathieuRoots_card_le_count (R := R) h₁)
  rw [Finset.card_insert_of_notMem haZ, show Z.card = hS.toFinset.card from
    Finset.card_image_of_injective _ hinj, ← Finset.card_image_of_injective _
      (injective_mathieuDiagonal hν), hS₀, mathieuZeroRoots_card_eq_count hν h₀,
    mathieuRootCount_eq_zero_coupling hν hR] at hbound
  exact Nat.not_succ_le_self _ hbound

end DLMF.Mathieu
