/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import all DLMF.Mathieu.Noninteger.SmallQ
import DLMF.Mathieu.Noninteger.Eigenfunctions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Small-coupling Fourier estimates at noninteger Mathieu order

The unperturbed mode is separated from all other modes. In a neighborhood of zero this
gives a geometric bound on the Fourier ratios; substituting the leading term in the recurrence
gives their power-series estimates.
-/

noncomputable section

open Complex Filter Set Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-- The gap from the uncoupled central eigenvalue to a mode. -/
private def mathieuModeGap (ν : ℂ) (m : ℤ) : ℂ :=
  ν ^ 2 - (ν + 2 * m) ^ 2

/-- The free modal gap simplifies to a product of linear factors. -/
private theorem mathieuModeGap_eq (ν : ℂ) (m : ℤ) :
    mathieuModeGap ν m = -4 * m * (ν + m) := by
  dsimp only [mathieuModeGap]
  ring

/-- Noninteger order gives a strictly positive gap from the central diagonal mode. -/
private theorem exists_pos_le_norm_mathieuModeGap {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ δ > 0, ∀ m : ℤ, m ≠ 0 → δ ≤ ‖mathieuModeGap ν m‖ := by
  classical
  let M := ⌈‖ν‖⌉₊ + 1
  let J := (Finset.Icc (-(M : ℤ)) M).erase 0
  have hM : (1 : ℤ) ≤ M := by exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hJ : J.Nonempty := by
    refine ⟨1, ?_⟩
    simp only [J, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨by decide, by omega, hM⟩
  obtain ⟨j, hj, hjmin⟩ := J.exists_min_image (fun m => ‖mathieuModeGap ν m‖) hJ
  have hj₀ : j ≠ 0 := (Finset.mem_erase.mp hj).1
  have hgap : 0 < ‖mathieuModeGap ν j‖ :=
    norm_pos_iff.mpr (sq_sub_add_two_mul_sq_ne_zero hν hj₀)
  refine ⟨min 1 ‖mathieuModeGap ν j‖, lt_min zero_lt_one hgap, fun m hm => ?_⟩
  by_cases hmJ : m ∈ J
  · exact (min_le_right _ _).trans (hjmin m hmJ)
  · have hAbs : (M : ℤ) ≤ |m| := by
      by_contra! h
      have hh := abs_lt.mp h
      exact hmJ (Finset.mem_erase.mpr ⟨hm, Finset.mem_Icc.mpr ⟨hh.1.le, hh.2.le⟩⟩)
    have hAbsR : (M : ℝ) ≤ ‖(m : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast hAbs
    have hMν : ‖ν‖ + 1 ≤ (M : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.le_ceil _) le_rfl
    have hb := norm_sub_le (ν + (m : ℂ)) ν
    rw [add_sub_cancel_left] at hb
    have hνm : 1 ≤ ‖ν + (m : ℂ)‖ := by linarith only [hAbsR, hMν, hb]
    have hm₁ : 1 ≤ ‖(m : ℂ)‖ := by linarith only [hAbsR, hMν, norm_nonneg ν]
    apply (min_le_left _ _).trans
    rw [mathieuModeGap_eq, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    calc
      _ ≤ (4 : ℝ) * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr

/-- A Fourier coefficient divided by the central coefficient, at fixed order and index. -/
private def mathieuModeRatio (ν : ℂ) (m : ℤ) (q : ℂ) : ℂ :=
  mathieuMeCoeff ν q m / mathieuMeCoeff ν q 0

/-- The central Floquet coefficient remains nonzero near zero coupling. -/
private theorem eventually_mathieuMeCoeff_center_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∀ᶠ q in 𝓝 (0 : ℂ), mathieuMeCoeff ν q 0 ≠ 0 := by
  have he : mathieuMeCoeff ν 0 0 = 1 := by
    rw [mathieuMeCoeff_of_not_int hν, mathieuLambdaData_zero hν]
    simp
  exact (continuousAt_mathieuMeCoeff_zero hν 0).eventually_ne (by rw [he]; exact one_ne_zero)

/-- The central normalized ratio is locally constant at one. -/
private theorem eventually_mathieuModeRatio_center {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    mathieuModeRatio ν 0 =ᶠ[𝓝 0] fun _ => 1 :=
  (eventually_mathieuMeCoeff_center_ne_zero hν).mono fun _ h => div_self h

/-- Dividing the Fourier recurrence by the central coefficient gives the ratio recurrence. -/
private theorem mathieuModeRatio_recurrence {ν q : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    (hq : MathieuNormalSegment ν q) (m : ℤ) :
    (mathieuLambda ν q - (ν + 2 * m) ^ 2) * mathieuModeRatio ν m q =
      q * (mathieuModeRatio ν (m + 1) q + mathieuModeRatio ν (m - 1) q) := by
  have h := (isMeCoeffSeq_mathieuLambdaData hq).1 m
  simp only [mathieuModeRatio, mathieuMeCoeff_of_not_int hν, mathieuLambda_of_not_int hν,
    div_eq_mul_inv]
  linear_combination -h * ((mathieuLambdaData ν q).2 0)⁻¹

/-- The noncentral denominators stay uniformly separated from zero near zero coupling. -/
private theorem eventually_norm_mathieuNoncentralDenominator {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ B > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ∀ m : ℤ, m ≠ 0 →
      B ≤ ‖mathieuLambda ν q - (ν + 2 * m) ^ 2‖ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_norm_mathieuModeGap hν
  have hδ₂ : 0 < δ / 2 := div_pos hδ zero_lt_two
  refine ⟨δ / 2, hδ₂, ?_⟩
  have hcont := (analyticAt_mathieuLambda_zero hν).continuousAt
  have he : ∀ᶠ q in 𝓝 (0 : ℂ), mathieuLambda ν q ∈ Metric.ball (ν ^ 2) (δ / 2) := by
    rw [ContinuousAt, mathieuLambda_zero hν] at hcont
    exact hcont (Metric.ball_mem_nhds _ hδ₂)
  filter_upwards [he] with q hq m hm
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have h := norm_sub_le (mathieuLambda ν q - (ν + 2 * m) ^ 2) (mathieuLambda ν q - ν ^ 2)
  rw [show (mathieuLambda ν q - (ν + 2 * m) ^ 2) - (mathieuLambda ν q - ν ^ 2) =
    mathieuModeGap ν m by dsimp only [mathieuModeGap]; ring] at h
  linarith only [h, hq, hgap m hm]

/-- At sufficiently small coupling each noncentral ratio is bounded by the adjacent ratios. -/
private theorem norm_mathieuModeRatio_le_neighbors {ν q : ℂ} {B : ℝ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (hq : MathieuNormalSegment ν q) (hB : 0 < B)
    {m : ℤ} (hm : B ≤ ‖mathieuLambda ν q - (ν + 2 * m) ^ 2‖) :
    ‖mathieuModeRatio ν m q‖ ≤
      (‖q‖ / B) * (‖mathieuModeRatio ν (m + 1) q‖ + ‖mathieuModeRatio ν (m - 1) q‖) := by
  have he := congrArg norm (mathieuModeRatio_recurrence hν hq m)
  simp only [norm_mul] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hB]
  calc
    _ ≤ ‖mathieuLambda ν q - (ν + 2 * m) ^ 2‖ * ‖mathieuModeRatio ν m q‖ := by
      rw [mul_comm _ B]
      exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    _ = _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

/-- The recurrence and a strict contraction off the central mode bound the whole sequence by one. -/
private theorem norm_le_one_of_neighbor_bound {R : ℤ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (ha' : 2 * a < 1) (hR : R 0 = 1) (hB : BddAbove (range fun m : ℤ => ‖R m‖))
    (h : ∀ m : ℤ, m ≠ 0 → ‖R m‖ ≤ a * (‖R (m + 1)‖ + ‖R (m - 1)‖)) :
    ∀ m : ℤ, ‖R m‖ ≤ 1 := by
  let S := sSup (range fun m : ℤ => ‖R m‖)
  have hS (m : ℤ) : ‖R m‖ ≤ S := le_csSup hB (mem_range_self m)
  have hS₁ : 1 ≤ S := by simpa only [hR, norm_one] using hS 0
  have he : S ≤ max 1 (2 * a * S) := by
    refine csSup_le (range_nonempty _) ?_
    rintro x ⟨m, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · simpa only [hR, norm_one] using (le_max_left (1 : ℝ) (2 * a * S))
    · refine (h m hm).trans ?_
      calc
        _ ≤ a * (S + S) := mul_le_mul_of_nonneg_left (add_le_add (hS _) (hS _)) ha
        _ = 2 * a * S := by ring
        _ ≤ _ := le_max_right _ _
  have hs : S ≤ 1 := by
    by_contra! hbad
    have hlt : 2 * a * S < S := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right ha' (zero_lt_one.trans_le hS₁)
    exact (max_lt hbad hlt).not_ge he
  exact fun m => (hS m).trans hs

/-- Each pair of adjacent indices is at distance at least one less from the central index. -/
private theorem mathieuNeighbors_natAbs_ge {m : ℤ} {n : ℕ} (hm : n + 1 ≤ m.natAbs) :
    n ≤ (m + 1).natAbs ∧ n ≤ (m - 1).natAbs := by
  have h₁ := Int.natAbs_add_le (m + 1) (-1)
  have h₂ := Int.natAbs_add_le (m - 1) 1
  rw [show m + 1 + (-1) = m by ring] at h₁
  rw [sub_add_cancel] at h₂
  norm_num only [Int.natAbs_neg, Int.natAbs_one] at h₁ h₂
  omega

/-- Iterating the adjacent-mode bound gives geometric decay with distance from the center. -/
private theorem norm_le_geometric_of_neighbor_bound {R : ℤ → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (ha' : 2 * a < 1) (hR : R 0 = 1) (hB : BddAbove (range fun m : ℤ => ‖R m‖))
    (h : ∀ m : ℤ, m ≠ 0 → ‖R m‖ ≤ a * (‖R (m + 1)‖ + ‖R (m - 1)‖)) :
    ∀ m : ℤ, ‖R m‖ ≤ (2 * a) ^ m.natAbs := by
  have he (n : ℕ) : ∀ m : ℤ, n ≤ m.natAbs → ‖R m‖ ≤ (2 * a) ^ n := by
    induction n with
    | zero => intro m _; rw [pow_zero]; exact norm_le_one_of_neighbor_bound ha ha' hR hB h m
    | succ n ih =>
      intro m hm
      have hm₀ : m ≠ 0 := by intro hm₀; simp [hm₀] at hm
      obtain ⟨hm₁, hm₂⟩ := mathieuNeighbors_natAbs_ge hm
      calc
        _ ≤ a * (‖R (m + 1)‖ + ‖R (m - 1)‖) := h m hm₀
        _ ≤ a * ((2 * a) ^ n + (2 * a) ^ n) :=
          mul_le_mul_of_nonneg_left (add_le_add (ih _ hm₁) (ih _ hm₂)) ha
        _ = _ := by rw [pow_succ]; ring
  exact fun m => he m.natAbs m le_rfl

/-- A single coupling-dependent geometric majorant works for all Fourier ratios. -/
private theorem eventually_norm_mathieuModeRatio_le {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    ∃ C > 0, ∀ᶠ q in 𝓝 (0 : ℂ), ∀ m : ℤ, ‖mathieuModeRatio ν m q‖ ≤ (C * ‖q‖) ^ m.natAbs := by
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  have hqsmall : ∀ᶠ q in 𝓝 (0 : ℂ), ‖q‖ < B / 2 := by
    have hb : (0 : ℝ) < B / 2 := div_pos hB zero_lt_two
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hb] with q hq
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  refine ⟨2 / B, div_pos zero_lt_two hB, ?_⟩
  filter_upwards [hgap, hqsmall, eventually_mathieuNormalSegment_zero hν,
    eventually_mathieuMeCoeff_center_ne_zero hν] with q hG hs hn hne
  let R (m : ℤ) := mathieuModeRatio ν m q
  have hr : 2 * (‖q‖ / B) < 1 := by
    rw [← mul_div_assoc, div_lt_one hB]
    linarith only [hs]
  have hR : R 0 = 1 := div_self hne
  have hsum : Summable (fun m : ℤ => ‖R m‖) := by
    simpa only [R, mathieuModeRatio, norm_div, mathieuMeCoeff_of_not_int hν] using
      (isMeCoeffSeq_mathieuLambdaData hn).2.1.div_const ‖(mathieuLambdaData ν q).2 0‖
  have hbdd : BddAbove (range fun m : ℤ => ‖R m‖) := by
    refine ⟨∑' m, ‖R m‖, ?_⟩
    rintro x ⟨m, rfl⟩
    exact hsum.le_tsum m fun i _ => norm_nonneg _
  have he := norm_le_geometric_of_neighbor_bound (div_nonneg (norm_nonneg _) hB.le)
    hr hR hbdd fun m hm => norm_mathieuModeRatio_le_neighbors hν hn hB (hG m hm)
  simpa only [R, div_mul_eq_mul_div, ← mul_div_assoc] using he

/-- The ratio at a fixed index has the expected power-law bound. -/
private theorem mathieuModeRatio_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℤ) :
    mathieuModeRatio ν m =O[𝓝 0] (fun q : ℂ => q ^ m.natAbs) := by
  obtain ⟨C, -, h⟩ := eventually_norm_mathieuModeRatio_le hν
  refine IsBigO.of_bound (C ^ m.natAbs) ?_
  filter_upwards [h] with q hq
  simpa only [mul_pow, norm_pow] using hq m

/-- The central recurrence makes the eigenvalue displacement quadratic in the coupling. -/
private theorem mathieuLambda_sub_sq_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) :
    (fun q : ℂ => mathieuLambda ν q - ν ^ 2) =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
  have h₁ := mathieuModeRatio_isBigO_zero hν 1
  have h₂ := mathieuModeRatio_isBigO_zero hν (-1)
  have h : (fun q : ℂ => q * (mathieuModeRatio ν 1 q + mathieuModeRatio ν (-1) q))
      =O[𝓝 0] (fun q : ℂ => q ^ 2) := by
    have h' := (isBigO_refl (fun q : ℂ => q) (𝓝 0)).mul
      ((by simpa using h₁ : mathieuModeRatio ν 1 =O[𝓝 0] (fun q : ℂ => q)).add
        (by simpa using h₂ : mathieuModeRatio ν (-1) =O[𝓝 0] (fun q : ℂ => q)))
    simpa only [← sq] using h'
  refine h.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuNormalSegment_zero hν, eventually_mathieuModeRatio_center hν]
    with q hq h0
  have hr := mathieuModeRatio_recurrence hν hq 0
  simpa only [Int.cast_zero, mul_zero, add_zero, zero_add, zero_sub, h0, mul_one] using hr.symm

/-- The noncentral denominator inverse in the divided recurrence. -/
private def mathieuModeResolvent (ν : ℂ) (m : ℤ) (q : ℂ) : ℂ :=
  (mathieuLambda ν q - (ν + 2 * m) ^ 2)⁻¹

/-- The resolvent at a fixed noncentral mode is bounded near zero. -/
private theorem mathieuModeResolvent_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {m : ℤ} (hm : m ≠ 0) :
    mathieuModeResolvent ν m =O[𝓝 0] (fun q : ℂ => q ^ (0 : ℕ)) := by
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  refine IsBigO.of_bound B⁻¹ ?_
  filter_upwards [hgap] with q hg
  rw [mathieuModeResolvent, norm_inv, pow_zero, norm_one, mul_one]
  exact inv_anti₀ hB (hg m hm)

/-- Inverting the noncentral denominator changes its zero-coupling value by order `q²`. -/
private theorem mathieuModeResolvent_sub_inv_isBigO_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν)
    {m : ℤ} (hm : m ≠ 0) :
    (fun q => mathieuModeResolvent ν m q - (mathieuModeGap ν m)⁻¹) =O[𝓝 0]
      (fun q : ℂ => q ^ 2) := by
  let D := mathieuModeGap ν m
  have hD : D ≠ 0 := sq_sub_add_two_mul_sq_ne_zero hν hm
  have hd : 0 < ‖D‖ := norm_pos_iff.mpr hD
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  obtain ⟨C, hC⟩ := isBigO_iff_isBigOWith.mp (mathieuLambda_sub_sq_isBigO_zero hν)
  refine IsBigO.of_bound (C / (B * ‖D‖)) ?_
  filter_upwards [hgap, hC.bound] with q hg hc
  let A := mathieuLambda ν q - (ν + 2 * m) ^ 2
  have hA : A ≠ 0 := norm_pos_iff.mp (hB.trans_le (hg m hm))
  have he : mathieuModeResolvent ν m q - D⁻¹ =
      -(mathieuLambda ν q - ν ^ 2) / (A * D) := by
    change A⁻¹ - D⁻¹ = _
    field_simp [hA, hD]
    dsimp only [A, D, mathieuModeGap]
    ring
  change ‖mathieuModeResolvent ν m q - D⁻¹‖ ≤ _
  rw [he, norm_div, norm_neg, norm_mul]
  calc
    _ ≤ (C * ‖q ^ 2‖) / (B * ‖D‖) :=
      div_le_div₀ ((norm_nonneg _).trans hc) hc (mul_pos hB hd)
        (mul_le_mul_of_nonneg_right (hg m hm) hd.le)
    _ = _ := by ring

/-- The divided recurrence at a noncentral index uses the resolvent times its neighbors. -/
private theorem eventually_mathieuModeRatio_eq_resolvent_mul {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) {m : ℤ} (hm : m ≠ 0) :
    mathieuModeRatio ν m =ᶠ[𝓝 0] fun q => mathieuModeResolvent ν m q *
      q * (mathieuModeRatio ν (m + 1) q + mathieuModeRatio ν (m - 1) q) := by
  obtain ⟨B, hB, hgap⟩ := eventually_norm_mathieuNoncentralDenominator hν
  filter_upwards [hgap, eventually_mathieuNormalSegment_zero hν] with q hG hq
  have hne := norm_pos_iff.mp (hB.trans_le (hG m hm))
  have hr := mathieuModeRatio_recurrence hν hq m
  have he := (eq_div_iff hne).2 ((mul_comm _ _).trans hr)
  change mathieuModeRatio ν m q = _
  rw [he, div_eq_mul_inv, mathieuModeResolvent]
  ring

/-- Multiplication adds the powers in two estimates at zero. -/
private theorem isBigO_mul_pow_at_zero {f g : ℂ → ℂ} {m n : ℕ}
    (hf : f =O[𝓝 0] (fun q : ℂ => q ^ m)) (hg : g =O[𝓝 0] (fun q : ℂ => q ^ n)) :
    (fun q => f q * g q) =O[𝓝 0] (fun q : ℂ => q ^ (m + n)) := by
  simpa only [pow_add] using hf.mul hg

/-- The leading term is obtained by successive division by unperturbed gaps. -/
private def leadingMathieuModeRatio (ν : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => (mathieuModeGap ν ((m + 1 : ℕ) : ℤ))⁻¹ * leadingMathieuModeRatio ν m

/-- The mode ratio differs from its leading term by a higher-order error. -/
private theorem mathieuModeRatio_sub_leading_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) :
    (fun q : ℂ => mathieuModeRatio ν (m : ℤ) q - leadingMathieuModeRatio ν m * q ^ m)
      =O[𝓝 0] (fun q : ℂ => q ^ (m + 2)) := by
  induction m with
  | zero =>
    refine (isBigO_zero (fun q : ℂ => q ^ 2) (𝓝 0)).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_mathieuModeRatio_center hν] with q hq
    simp only [Nat.cast_zero, hq, leadingMathieuModeRatio, pow_zero, mul_one, sub_self]
  | succ m ih =>
    let j : ℤ := ((m + 1 : ℕ) : ℤ)
    let Z := mathieuModeResolvent ν j
    let D := mathieuModeGap ν j
    let R := mathieuModeRatio ν
    let A := leadingMathieuModeRatio ν m
    have hj : j ≠ 0 := by dsimp only [j]; exact_mod_cast (Nat.succ_ne_zero m)
    have hZq : (fun q : ℂ => Z q * q) =O[𝓝 0] (fun q : ℂ => q ^ (1 : ℕ)) := by
      simpa only [zero_add, pow_one] using
        isBigO_mul_pow_at_zero (mathieuModeResolvent_isBigO_zero hν hj)
          (isBigO_refl (fun q : ℂ => q ^ (1 : ℕ)) (𝓝 0))
    have h₁ : (fun q => Z q * q * (R m q - A * q ^ m)) =O[𝓝 0]
        (fun q : ℂ => q ^ (m + 1 + 2)) := by
      simpa only [show 1 + (m + 2) = m + 1 + 2 by omega] using isBigO_mul_pow_at_zero hZq ih
    have hu : R ((m + 2 : ℕ) : ℤ) =O[𝓝 0] (fun q : ℂ => q ^ (m + 2)) := by
      simpa only [R, Int.natAbs_natCast] using mathieuModeRatio_isBigO_zero hν ((m + 2 : ℕ) : ℤ)
    have h₂ : (fun q => Z q * q * R ((m + 2 : ℕ) : ℤ) q) =O[𝓝 0]
        (fun q : ℂ => q ^ (m + 1 + 2)) := by
      simpa only [show 1 + (m + 2) = m + 1 + 2 by omega] using isBigO_mul_pow_at_zero hZq hu
    have h₃ : (fun q => (Z q - D⁻¹) * (A * q ^ (m + 1))) =O[𝓝 0]
        (fun q : ℂ => q ^ (m + 1 + 2)) := by
      simpa only [show 2 + (m + 1) = m + 1 + 2 by omega] using
        isBigO_mul_pow_at_zero (mathieuModeResolvent_sub_inv_isBigO_zero hν hj)
          (isBigO_const_mul_self A (fun q : ℂ => q ^ (m + 1)) (𝓝 0))
    refine ((h₁.add h₂).add h₃).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_mathieuModeRatio_eq_resolvent_mul hν hj] with q hq
    change _ = R j q - leadingMathieuModeRatio ν (m + 1) * q ^ (m + 1)
    have hrec : R j q = Z q * q * (R ((m + 2 : ℕ) : ℤ) q + R m q) := by
      simpa only [R, Z, show j + 1 = ((m + 2 : ℕ) : ℤ) by dsimp only [j]; push_cast; ring,
        show j - 1 = (m : ℤ) by dsimp only [j]; push_cast; ring] using hq
    rw [hrec, leadingMathieuModeRatio, pow_succ]
    change _ = Z q * q * (R ((m + 2 : ℕ) : ℤ) q + R m q) - (D⁻¹ * A) * (q ^ m * q)
    ring

/-- Nonintegrality excludes a zero shifted order. -/
private theorem mathieuOrder_add_succ_ne_zero {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) :
    ν + (m : ℂ) + 1 ≠ 0 := by
  intro h
  apply hν (-(m : ℤ) - 1)
  push_cast
  linear_combination -h

/-- Gamma at the shifted nonintegral order is nonzero. -/
private theorem gamma_mathieuOrder_add_succ_ne_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) : Complex.Gamma (ν + (m : ℂ) + 1) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n h
  apply hν (-(n : ℤ) - (m : ℤ) - 1)
  push_cast at h ⊢
  linear_combination -h

/-- Expressing the product of the unperturbed gaps by the Gamma recurrence. -/
private theorem leadingMathieuModeRatio_eq {ν : ℂ} (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) :
    leadingMathieuModeRatio ν m = (-1) ^ m * Complex.Gamma (ν + 1) /
      ((m.factorial : ℂ) * 2 ^ (2 * m) * Complex.Gamma (ν + m + 1)) := by
  induction m with
  | zero =>
    have hΓ := gamma_mathieuOrder_add_succ_ne_zero hν 0
    simpa [leadingMathieuModeRatio] using (div_self (by simpa using hΓ :
      Complex.Gamma (ν + 1) ≠ 0)).symm
  | succ m ih =>
    have hm := mathieuOrder_add_succ_ne_zero hν m
    have hΓ := gamma_mathieuOrder_add_succ_ne_zero hν m
    have hM : (m : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show m + 1 ≠ 0 by omega)
    rw [leadingMathieuModeRatio, ih, mathieuModeGap_eq, Nat.factorial_succ]
    push_cast
    have he : Complex.Gamma (ν + ((m : ℂ) + 1) + 1) =
        (ν + m + 1) * Complex.Gamma (ν + m + 1) := by
      simpa only [← add_assoc] using Complex.Gamma_add_one (ν + m + 1) hm
    rw [he, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ (-1 : ℂ)]
    rw [← add_assoc ν (m : ℂ) 1]
    field_simp [hm, hM, hΓ]
    ring

/-- Multiplying back by the bounded central coefficient gives the leading Fourier coefficient. -/
private theorem mathieuMeCoeff_sub_leading_isBigO_zero {ν : ℂ}
    (hν : ∀ m : ℤ, (m : ℂ) ≠ ν) (m : ℕ) :
    (fun q : ℂ => mathieuMeCoeff ν q m - (-1) ^ m * q ^ m * Complex.Gamma (ν + 1) /
        (m.factorial * 2 ^ (2 * m) * Complex.Gamma (ν + m + 1)) * mathieuMeCoeff ν q 0)
      =O[𝓝 0] (fun q : ℂ => q ^ (m + 2)) := by
  have hB := (continuousAt_mathieuMeCoeff_zero hν 0).tendsto.isBigO_one ℂ
  have h := (mathieuModeRatio_sub_leading_isBigO_zero hν m).mul hB
  simp only [mul_one] at h
  refine h.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [eventually_mathieuMeCoeff_center_ne_zero hν] with q hq
  rw [sub_mul, mathieuModeRatio, div_mul_cancel₀ _ hq, leadingMathieuModeRatio_eq hν]
  ring

end DLMF.Mathieu
