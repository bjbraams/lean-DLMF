/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Quadratic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.BrentSalamin

/-!
# Monotone arithmetic-geometric-mean approximants to pi

Andrews, Askey and Roy, *Special Functions*, Lemmas 3.2.9–3.2.10 and
Theorem 3.2.11, pp. 136–139. The correction terms use the squared differences
`aₙ² - bₙ²` of the arithmetic and geometric means.

## Main results

* `agm_squareRoot_integral_step`: the one-step identity for the complete elliptic integrals,
  obtained from the descending Landen transformation.
* `pi_eq_agm_correction_series`: the exact series for the normalized AGM corrections and its
  evaluation of `π`, from TauCeti's `TauCeti.Real.pi_eq_four_mul_agm_sq_div_one_sub_tsum` and
  `TauCeti.Real.hasSum_legendreEc_agm`.
* `strictMono_tendsto_agm_pi_approximants`: the finite quotients have positive denominators
  and increase strictly to `π`.
-/

public noncomputable section

open Filter MeasureTheory
open scoped NNReal

namespace DLMF.EllipticIntegrals

/-- Factoring the first axis out of the complete integrands gives Legendre's parameter. -/
private lemma agm_integral_eq_completeEllipticOfParameter {a b : ℝ} (ha : 0 < a) :
    let m := 1 - (b / a) ^ 2
    (∫ t : ℝ in 0..(Real.pi / 2), Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)) =
      a * DLMF.Elliptic.Real.completeEllipticEOfParameter m ∧
    (∫ t : ℝ in 0..(Real.pi / 2), (Real.sqrt (a ^ 2 * Real.cos t ^ 2 +
      b ^ 2 * Real.sin t ^ 2))⁻¹) = a⁻¹ * DLMF.Elliptic.Real.completeEllipticKOfParameter m := by
  intro m
  have hfactor (t : ℝ) : a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 =
      a ^ 2 * (1 - m * Real.sin t ^ 2) := by
    dsimp only [m]
    have hcos : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    rw [hcos, div_pow]
    field_simp [ha.ne']
    ring
  have hroot (t : ℝ) : Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) =
      a * Real.sqrt (1 - m * Real.sin t ^ 2) := by
    rw [hfactor, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hnonneg (t : ℝ) : 0 ≤ 1 - m * Real.sin t ^ 2 := by
    refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_pos ha)
    rw [← hfactor]
    positivity
  constructor
  · rw [DLMF.Elliptic.Real.completeEllipticEOfParameter, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by rw [hroot, Real.sqrt_eq_rpow]
  · rw [DLMF.Elliptic.Real.completeEllipticKOfParameter, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hroot, mul_inv, Real.rpow_neg (hnonneg t), Real.sqrt_eq_rpow]

/-- The descending Landen step for the angular integral of a square root. -/
private lemma agm_squareRoot_integral_step_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let a' := (a + b) / 2
    let b' := Real.sqrt (a * b)
    2 * (∫ t : ℝ in 0..(Real.pi / 2),
        Real.sqrt (a' ^ 2 * Real.cos t ^ 2 + b' ^ 2 * Real.sin t ^ 2)) -
      (∫ t : ℝ in 0..(Real.pi / 2), Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)) =
      a * b * ∫ t : ℝ in 0..(Real.pi / 2),
        (Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2))⁻¹ := by
  intro a' b'
  have ha' : 0 < a' := by dsimp only [a']; positivity
  obtain ⟨hE, hK⟩ := agm_integral_eq_completeEllipticOfParameter (b := b) ha
  have hE' := (agm_integral_eq_completeEllipticOfParameter (b := b') ha').1
  have hm : 1 - (b / a) ^ 2 < 1 := by nlinarith [sq_pos_of_pos (div_pos hb ha)]
  have hL := DLMF.Elliptic.Real.completeEllipticEOfParameter_landen_descending hm
  have hmroot : Real.sqrt (1 - (1 - (b / a) ^ 2)) = b / a := by
    rw [sub_sub_cancel, Real.sqrt_sq (div_pos hb ha).le]
  rw [hmroot] at hL
  have hm' : 1 - (b' / a') ^ 2 = ((1 - b / a) / (1 + b / a)) ^ 2 := by
    dsimp only [a', b']
    rw [div_pow, Real.sq_sqrt (mul_pos ha hb).le]
    field_simp [ha.ne', (add_pos ha hb).ne']
    ring
  rw [hE, hK, hE', hm', hL]
  dsimp only [a']
  field_simp [ha.ne']
  ring

/-- The one-step relation between the complete elliptic square-root and inverse-square-root
integrals along the arithmetic-geometric-mean sequence. Andrews–Askey–Roy,
*Special Functions*, Lemmas 3.2.9–3.2.10, pp. 136–138
(synopsis AAR-3.2.3–3.2.11). -/
theorem agm_squareRoot_integral_step (a₀ b₀ : ℝ≥0) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (n : ℕ) :
    let a := fun j : ℕ => (agmSeqA a₀ b₀ j : ℝ)
    let b := fun j : ℕ => (agmSeqG a₀ b₀ j : ℝ)
    2 * (∫ t : ℝ in 0..(Real.pi / 2),
        Real.sqrt (a (n + 1) ^ 2 * Real.cos t ^ 2 + b (n + 1) ^ 2 * Real.sin t ^ 2)) -
      (∫ t : ℝ in 0..(Real.pi / 2),
        Real.sqrt (a n ^ 2 * Real.cos t ^ 2 + b n ^ 2 * Real.sin t ^ 2)) =
      a n * b n * ∫ t : ℝ in 0..(Real.pi / 2),
        (Real.sqrt (a n ^ 2 * Real.cos t ^ 2 + b n ^ 2 * Real.sin t ^ 2))⁻¹ := by
  intro a b
  have hpos (j : ℕ) : 0 < agmSeqA a₀ b₀ j ∧ 0 < agmSeqG a₀ b₀ j := by
    induction j with
    | zero => exact ⟨ha₀, hb₀⟩
    | succ j ih =>
      rw [(agmSeq_succ a₀ b₀ j).1, (agmSeq_succ a₀ b₀ j).2]
      exact ⟨div_pos (add_pos ih.1 ih.2) two_pos, NNReal.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩
  have ha : 0 < a n := NNReal.coe_pos.mpr (hpos n).1
  have hb : 0 < b n := NNReal.coe_pos.mpr (hpos n).2
  have ha' : a (n + 1) = (a n + b n) / 2 := by
    dsimp only [a, b]
    rw [(agmSeq_succ a₀ b₀ n).1, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  have hb' : b (n + 1) = Real.sqrt (a n * b n) := by
    dsimp only [a, b]
    rw [(agmSeq_succ a₀ b₀ n).2, Real.coe_sqrt, NNReal.coe_mul]
  rw [ha', hb']
  exact agm_squareRoot_integral_step_of_pos ha hb

/-- AGM homogeneity relates the normalizations `(√2, 1)` and `(1, √(1/2))`. -/
private lemma agm_sqrt_two_one_sq :
    (NNReal.agm (NNReal.sqrt 2) 1 : ℝ) ^ 2 =
      2 * (NNReal.agm 1 (NNReal.sqrt (1 / 2)) : ℝ) ^ 2 := by
  have hb : NNReal.sqrt (1 / 2) = (NNReal.sqrt 2)⁻¹ := by rw [← NNReal.sqrt_inv]; norm_num
  have h : NNReal.agm (NNReal.sqrt 2) 1 = NNReal.sqrt 2 * NNReal.agm 1 (NNReal.sqrt (1 / 2)) := by
    rw [← NNReal.agm_mul_distrib, hb, mul_one, mul_inv_cancel₀ (by positivity)]
  rw [h, NNReal.coe_mul, mul_pow, Real.coe_sqrt,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ ↑(2 : ℝ≥0))]
  norm_num

/-- The exact AGM evaluation of the circle constant with its convergent correction series.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.2.11, p. 139
(synopsis AAR-3.2.3–3.2.11). -/
theorem pi_eq_agm_correction_series :
    let b₀ : ℝ≥0 := NNReal.sqrt (1 / 2)
    let c := fun n : ℕ => (agmSeqA 1 b₀ n : ℝ) ^ 2 - (agmSeqG 1 b₀ n : ℝ) ^ 2
    Summable (fun n : ℕ => (2 : ℝ) ^ n * c n) ∧
      (∑' n : ℕ, (2 : ℝ) ^ n * c n) < 1 ∧
      Real.pi = (NNReal.agm (NNReal.sqrt 2) 1 : ℝ) ^ 2 /
        (1 - ∑' n : ℕ, (2 : ℝ) ^ n * c n) := by
  intro b₀ c
  have hb₀sq : b₀ ^ 2 = 1 / 2 := NNReal.sq_sqrt _
  have hb₀ : 0 < b₀ := NNReal.sqrt_pos.mpr (by norm_num)
  have hb₀' : b₀ = (NNReal.sqrt 2)⁻¹ := by
    rw [← NNReal.sqrt_inv]
    norm_num [b₀]
  have hb₀r : (b₀ : ℝ) ^ 2 = 1 / 2 := by
    rw [← NNReal.coe_pow, hb₀sq]; norm_num
  have hshift : ∀ n, c (n + 1) =
      ((NNReal.agmSequences 1 b₀ n).2 : ℝ) ^ 2 - ((NNReal.agmSequences 1 b₀ n).1 : ℝ) ^ 2 :=
    fun _ => rfl
  have hc₀ : c 0 = 1 / 2 := by
    dsimp only [c, agmSeqA, agmSeqG]
    simpa only [NNReal.coe_one, one_pow, hb₀r] using (by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)
  have htail := TauCeti.Real.hasSum_legendreEc_agm (k := b₀) (by rw [hb₀r]; norm_num)
  have hb : NNReal.sqrt (1 - (b₀ : ℝ) ^ 2).toNNReal = b₀ := by
    rw [hb₀r, show (1 : ℝ) - 1 / 2 = (↑(1 / 2 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]
  rw [hb] at htail
  simp only [← hshift] at htail
  have hs' : Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * c (n + 1)) := by
    simpa only [pow_succ, mul_right_comm] using (htail.summable.mul_right (2 : ℝ))
  have hs : Summable (fun n : ℕ => (2 : ℝ) ^ n * c n) := (summable_nat_add_iff 1).1 hs'
  have hD : 1 - (∑' n : ℕ, (2 : ℝ) ^ (n + 2) * c (n + 1)) =
      2 * (1 - ∑' n : ℕ, (2 : ℝ) ^ n * c n) := by
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, pow_zero, one_mul, hc₀]
    have hs'' := hs'.hasSum.mul_right (2 : ℝ)
    have hpow : ∀ n, (2 : ℝ) ^ (n + 2) * c (n + 1) =
        (2 : ℝ) ^ (n + 1) * c (n + 1) * 2 := fun n => by rw [pow_succ]; ring
    simp only [hpow, hs''.tsum_eq]
    ring
  have hM : (0 : ℝ) < NNReal.agm 1 b₀ := NNReal.coe_pos.mpr (NNReal.agm_pos one_pos hb₀)
  have hπ := TauCeti.Real.pi_eq_four_mul_agm_sq_div_one_sub_tsum
  rw [← hb₀'] at hπ
  have hπ' : Real.pi = 4 * (NNReal.agm 1 b₀ : ℝ) ^ 2 /
      (2 * (1 - ∑' n : ℕ, (2 : ℝ) ^ n * c n)) := by
    rw [← hD]
    simpa only [← hshift] using hπ
  have hden := (div_pos_iff_of_pos_left
    (by positivity : (0 : ℝ) < 4 * (NNReal.agm 1 b₀ : ℝ) ^ 2)).mp (hπ' ▸ Real.pi_pos)
  refine ⟨hs, sub_pos.mp (pos_of_mul_pos_right hden (by norm_num : (0 : ℝ) ≤ 2)), ?_⟩
  rw [hπ', agm_sqrt_two_one_sq, ← div_div]
  congr 1
  ring

/-- The finite AGM correction quotients increase strictly to pi.
Andrews–Askey–Roy, *Special Functions*, Theorem 3.2.11, p. 139
(synopsis AAR-3.2.3–3.2.11). Their denominators remain strictly positive. -/
theorem strictMono_tendsto_agm_pi_approximants :
    let b₀ : ℝ≥0 := NNReal.sqrt (1 / 2)
    let a := fun n : ℕ => (agmSeqA 1 b₀ n : ℝ)
    let b := fun n : ℕ => (agmSeqG 1 b₀ n : ℝ)
    let D := fun m : ℕ => 1 - ∑ n ∈ Finset.range (m + 1), (2 : ℝ) ^ n * (a n ^ 2 - b n ^ 2)
    let P := fun m : ℕ => 2 * a (m + 1) ^ 2 / D m
    (∀ m, 0 < D m) ∧ StrictMono P ∧ Tendsto P atTop (nhds Real.pi) := by
  intro b₀ a b D P
  have hb₀sq : (b₀ : ℝ) ^ 2 = 1 / 2 := by
    rw [Real.coe_sqrt, Real.sq_sqrt (by positivity)]; norm_num
  have hb₀lt : b₀ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    nlinarith [b₀.coe_nonneg]
  have hs := pi_eq_agm_correction_series
  dsimp only at hs
  let w : ℕ → ℝ := fun n => (2 : ℝ) ^ n * (a n ^ 2 - b n ^ 2)
  have hsum : Summable w := hs.1
  have hwin : (∑' n, w n) < 1 := hs.2.1
  have hseq : ∀ n, b n < a n := by
    intro n
    cases n with
    | zero => exact_mod_cast hb₀lt
    | succ n =>
      exact NNReal.coe_lt_coe.mpr (NNReal.agmSequences_fst_lt_snd_of_ne hb₀lt.ne' n n)
  have hb_nonneg (n : ℕ) : 0 ≤ b n := (agmSeqG 1 b₀ n).coe_nonneg
  have hwn : ∀ n, 0 ≤ w n := fun n =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ (hb_nonneg n) (hseq n).le 2))
  have hDpos : ∀ m, 0 < D m := fun m => by
    exact sub_pos.mpr ((hsum.sum_le_tsum (Finset.range (m + 1)) (fun n _ => hwn n)).trans_lt hwin)
  have hDle : ∀ m, D m ≤ 1 := fun m => sub_le_self _ (Finset.sum_nonneg fun n _ => hwn n)
  refine ⟨hDpos, strictMono_nat_of_lt_succ fun m => ?_, ?_⟩
  · have hbmin : ∀ n, b₀ ≤ b n := by
      intro n
      cases n with
      | zero => rfl
      | succ n =>
        apply le_trans _ (NNReal.coe_le_coe.mpr (NNReal.agmSequences_fst_monotone (Nat.zero_le n)))
        dsimp only
        rw [NNReal.agmSequences_zero, one_mul]
        simp only [Real.coe_sqrt]
        exact (Real.le_sqrt b₀.coe_nonneg b₀.coe_nonneg).2 (by
          nlinarith [b₀.coe_nonneg, NNReal.coe_lt_coe.mpr hb₀lt])
    have hb : 0 ≤ b (m + 1) := hb_nonneg _
    have hpow : 2 ≤ (2 : ℝ) ^ (m + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ m + 1)
    have hcoef : 1 ≤ (2 : ℝ) ^ (m + 1) * a (m + 1) ^ 2 := by
      have hsqa := pow_le_pow_left₀ b₀.coe_nonneg ((hbmin (m + 1)).trans (hseq (m + 1)).le) 2
      rw [hb₀sq] at hsqa
      nlinarith [mul_le_mul hpow hsqa (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity :
        0 ≤ (2 : ℝ) ^ (m + 1))]
    have ha' : a (m + 2) = (a (m + 1) + b (m + 1)) / 2 := by
      dsimp only [a, b]
      rw [(agmSeq_succ 1 b₀ (m + 1)).1, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    have hnext : b (m + 1) < a (m + 2) ∧ a (m + 2) < a (m + 1) := by
      rw [ha']; constructor <;> linarith [hseq (m + 1)]
    have hdecrease : 0 ≤ a (m + 1) ^ 2 - a (m + 2) ^ 2 := by
      have hat : 0 ≤ a (m + 2) := by dsimp only [a]; positivity
      exact sub_nonneg.mpr (pow_le_pow_left₀ hat hnext.2.le 2)
    have hloss : a (m + 1) ^ 2 - a (m + 2) ^ 2 < a (m + 1) ^ 2 - b (m + 1) ^ 2 :=
      sub_lt_sub_left (pow_lt_pow_left₀ hnext.1 hb (by norm_num)) _
    have hstep : D (m + 1) = D m - w (m + 1) := by
      dsimp only [D, w]
      rw [Finset.sum_range_succ]
      ring
    dsimp only [P]
    rw [div_lt_div_iff₀ (hDpos _) (hDpos _), hstep]
    have hcost := (mul_le_mul_of_nonneg_right (hDle m) hdecrease).trans_lt
      ((by simpa only [one_mul] using hloss :
        1 * (a (m + 1) ^ 2 - a (m + 2) ^ 2) < a (m + 1) ^ 2 - b (m + 1) ^ 2).trans_le
          (le_mul_of_one_le_left (sub_nonneg.mpr (pow_le_pow_left₀ hb (hseq (m + 1)).le 2))
            hcoef))
    dsimp only [w]
    nlinarith only [hcost]
  · have ht := hsum.hasSum.tendsto_sum_nat
    have hden : Tendsto D atTop (nhds (1 - ∑' n, w n)) :=
      tendsto_const_nhds.sub (ht.comp (tendsto_add_atTop_nat 1))
    have ha := NNReal.tendsto_coe.mpr (tendsto_agmSeq 1 b₀).1
    have ha' := (ha.comp (tendsto_add_atTop_nat 1)).pow 2
    have hnum := ha'.const_mul (2 : ℝ)
    have hpos : 1 - (∑' n, w n) ≠ 0 := (sub_pos.mpr hwin).ne'
    have hfinal := hnum.div hden hpos
    have hπ : Real.pi = 2 * (NNReal.agm 1 b₀ : ℝ) ^ 2 / (1 - ∑' n, w n) := by
      rw [← agm_sqrt_two_one_sq]
      exact hs.2.2
    rw [← hπ] at hfinal
    exact hfinal

end DLMF.EllipticIntegrals
