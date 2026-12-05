/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
import DLMF.WignerSymbols.SixJ
import DLMF.WignerSymbols.NineJ
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn
import DLMF.WignerSymbols.Basic.TriangleConditions

/-!
# Clebsch–Gordan overlaps and recoupling normalizations

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§§5.4, 6.1 and 7.2. Fixed magnetic labels give explicit finite overlaps
with the canonical real Clebsch–Gordan phase convention.

## Main results

* `sum_four_clebschGordan_eq_wigner6j`: the three-spin recoupling overlap at a fixed total magnetic
  label, Rao–Lakshminarayanan (6.1)–(6.16).
* `sum_six_clebschGordan_eq_wigner9j`: the four-spin recoupling overlap is independent of the chosen
  total projection, Rao–Lakshminarayanan (7.19)–(7.36).

## Implementation notes

The three-spin overlap is derived from DLMF 34.5.23 (`wigner3j_mul_wigner6j`) applied with the
outer `3j` symbol `(j₁ f J; m₁, M-m₁, -M)`: projection conservation reduces its triple sum to
a single sum, the `3j` symmetries 34.3.8–34.3.10 turn the summand into the product of
Clebsch–Gordan coefficients, and the orthogonality 34.3.16 at the fixed projection `M` removes
the outer `3j` symbol. The four-spin overlap is derived in the same way from DLMF 34.7.4
(`wigner3j_mul_wigner9j`) with the outer `3j` symbol `(c f i; m_c, m_f, M)`.
-/

public noncomputable section
open Finset
namespace DLMF.WignerSymbols

/-- `2z + 1 ≥ 0` for the third entry of a triad. -/
theorem twoMulAddOne_nonneg {x y z : ℚ} (h : IsTriad x y z) :
    (0 : ℝ) ≤ 2 * (z : ℝ) + 1 := by
  have : (0 : ℚ) ≤ 2 * z + 1 := by linarith [(h.2.1.add h.2.2).nonneg]
  exact_mod_cast this

/-- The phase identity behind `clebschGordan_product_eq_threeJ_product`. -/
private theorem phase_threeSpin {j₁ j₂ j₃ J e f M m₁ c : ℚ}
    (hA : IsAdmissible3j j₁ j₂ e m₁ (-c) (-(m₁ + -c)) ∧
        IsAdmissible3j e j₃ J (m₁ + -c) (M - m₁ - -c) (-M) ∧
        IsAdmissible3j j₂ j₃ f (-c) (M - m₁ - -c) (-(M - m₁)) ∧
        IsAdmissible3j j₁ f J m₁ (M - m₁) (-M)) :
    signPow (j₁ - j₂ + (m₁ + -c)) * signPow (e - j₃ + M) * signPow (j₂ - j₃ + (M - m₁)) *
        signPow (j₁ - f + M) =
      signPow (j₁ + j₂ + j₃ + J) * signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
        signPow (j₁ + j₂ + e) * signPow (j₂ + j₃ + f) * signPow (e + j₃ + J) := by
  obtain ⟨⟨⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, ⟨a₃, ha₃⟩⟩, -, ⟨⟨p₂, hp₂⟩, -⟩, ⟨-, ⟨q₃, hq₃⟩⟩, -⟩,
    ⟨⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, ⟨b₃, hb₃⟩⟩, -, ⟨-, ⟨s₁, hs₁⟩⟩, ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩, -⟩,
    ⟨⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩, ⟨c₃, hc₃⟩⟩, -, -, ⟨-, ⟨z₁, hz₁⟩⟩, -⟩,
    ⟨⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩, ⟨d₃, hd₃⟩⟩, ⟨-, ⟨q₁, hq₁⟩⟩, -, -, -⟩⟩ := hA
  have hL : signPow (j₁ - j₂ + (m₁ + -c)) * signPow (e - j₃ + M) * signPow (j₂ - j₃ + (M - m₁)) *
      signPow (j₁ - f + M) = signPow ((j₁ - j₂ + (m₁ + -c)) + (e - j₃ + M) +
        (j₂ - j₃ + (M - m₁)) + (j₁ - f + M)) := by
    rw [signPow_mul_signPow_of_int ⟨(b₂ : ℤ) - v₁, by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨(c₂ : ℤ) - z₁, by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨(d₂ : ℤ) - v₁, by push_cast; linarith⟩]
  have hR : signPow (j₁ + j₂ + j₃ + J) * signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
      signPow (j₁ + j₂ + e) * signPow (j₂ + j₃ + f) * signPow (e + j₃ + J) =
      signPow ((j₁ - j₂ + (m₁ + -c)) + (e - j₃ + M) + (j₂ - j₃ + (M - m₁)) + (j₁ - f + M) +
        2 * (((2 * p₂ + v₁ + (b₁ + b₂ + b₃) + (d₁ + d₂ + d₃) : ℕ) : ℤ) - q₁ - (u₁ + v₁) +
          (c₁ + c₃) : ℤ)) := by
    rw [signPow_mul_signPow_of_int ⟨((s₁ + q₃ + p₂ : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((a₁ + a₂ + a₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((c₁ + c₂ + c₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((b₁ + b₂ + b₃ : ℕ) : ℤ), by push_cast; linarith⟩]
    congr 1
    push_cast
    linarith
  rw [hL, hR, signPow_add_two_mul_intCast]

/-- The product of the four Clebsch–Gordan coefficients of the three-spin recoupling overlap,
at the projection `m₂ = -c`, as the summand of DLMF 34.5.23 times the outer `3j` symbol. -/
private theorem clebschGordan_product_eq_threeJ_product {j₁ j₂ j₃ J e f M : ℚ} (m₁ c : ℚ) :
    clebschGordan j₁ m₁ j₂ (-c) e (m₁ + -c) * clebschGordan e (m₁ + -c) j₃ (M - m₁ - -c) J M *
      clebschGordan j₂ (-c) j₃ (M - m₁ - -c) f (M - m₁) * clebschGordan j₁ m₁ f (M - m₁) J M =
    signPow (j₁ + j₂ + j₃ + J) * Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) * (2 * (J : ℝ) + 1) *
      (wigner3j j₁ f J m₁ (M - m₁) (-M) *
        (signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
          wigner3j j₁ e j₂ m₁ (c - m₁) (-c) * wigner3j j₃ f j₂ (-(c + M - m₁)) (M - m₁) c *
          wigner3j j₃ e J (c + M - m₁) (-(c - m₁)) (-M))) := by
  -- the three `3j` symbols of 34.5.23 in the orientation of the Clebsch–Gordan coefficients
  have r₁ : wigner3j j₁ e j₂ m₁ (c - m₁) (-c) =
      signPow (j₁ + j₂ + e) * wigner3j j₁ j₂ e m₁ (-c) (-(m₁ + -c)) := by
    rw [show -(m₁ + -c) = c - m₁ by ring, wigner3j_cycle₂ j₁ j₂ e, wigner3j_swap e j₁ j₂,
      ← mul_assoc, show e + j₁ + j₂ = j₁ + j₂ + e by ring, signPow_sq, one_mul]
  have r₂ : wigner3j j₃ f j₂ (-(c + M - m₁)) (M - m₁) c =
      signPow (j₂ + j₃ + f) * wigner3j j₂ j₃ f (-c) (M - m₁ - -c) (-(M - m₁)) := by
    rw [wigner3j_neg j₂ j₃ f, ← mul_assoc, signPow_sq, one_mul, wigner3j_cycle j₂ j₃ f]
    congr 1 <;> ring
  have r₃ : wigner3j j₃ e J (c + M - m₁) (-(c - m₁)) (-M) =
      signPow (e + j₃ + J) * wigner3j e j₃ J (m₁ + -c) (M - m₁ - -c) (-M) := by
    rw [wigner3j_swap e j₃ J, ← mul_assoc, signPow_sq, one_mul]
    congr 1 <;> ring
  rw [r₁, r₂, r₃]
  simp only [clebschGordan_def]
  by_cases hA : IsAdmissible3j j₁ j₂ e m₁ (-c) (-(m₁ + -c)) ∧
      IsAdmissible3j e j₃ J (m₁ + -c) (M - m₁ - -c) (-M) ∧
      IsAdmissible3j j₂ j₃ f (-c) (M - m₁ - -c) (-(M - m₁)) ∧
      IsAdmissible3j j₁ f J m₁ (M - m₁) (-M)
  swap
  · simp only [not_and_or] at hA
    rcases hA with h | h | h | h <;> rw [wigner3j_of_not h] <;> ring
  have he := twoMulAddOne_nonneg hA.1.1
  have hJ := twoMulAddOne_nonneg hA.2.1.1
  have hsq : Real.sqrt (2 * (e : ℝ) + 1) * Real.sqrt (2 * (J : ℝ) + 1) *
      Real.sqrt (2 * (f : ℝ) + 1) * Real.sqrt (2 * (J : ℝ) + 1) =
      Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) * (2 * (J : ℝ) + 1) := by
    rw [show (((2 * e + 1) * (2 * f + 1) : ℚ) : ℝ) = (2 * (e : ℝ) + 1) * (2 * (f : ℝ) + 1) by
      push_cast; ring, Real.sqrt_mul he]
    linear_combination Real.sqrt (2 * (e : ℝ) + 1) * Real.sqrt (2 * (f : ℝ) + 1) *
      Real.mul_self_sqrt hJ
  calc _ = (signPow (j₁ - j₂ + (m₁ + -c)) * signPow (e - j₃ + M) *
        signPow (j₂ - j₃ + (M - m₁)) * signPow (j₁ - f + M)) *
        (Real.sqrt (2 * (e : ℝ) + 1) * Real.sqrt (2 * (J : ℝ) + 1) *
          Real.sqrt (2 * (f : ℝ) + 1) * Real.sqrt (2 * (J : ℝ) + 1)) *
        (wigner3j j₁ j₂ e m₁ (-c) (-(m₁ + -c)) * wigner3j e j₃ J (m₁ + -c) (M - m₁ - -c) (-M) *
          wigner3j j₂ j₃ f (-c) (M - m₁ - -c) (-(M - m₁)) *
          wigner3j j₁ f J m₁ (M - m₁) (-M)) := by ring
    _ = (signPow (j₁ + j₂ + j₃ + J) * signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
        signPow (j₁ + j₂ + e) * signPow (j₂ + j₃ + f) * signPow (e + j₃ + J)) *
        (Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) * (2 * (J : ℝ) + 1)) *
        (wigner3j j₁ j₂ e m₁ (-c) (-(m₁ + -c)) * wigner3j e j₃ J (m₁ + -c) (M - m₁ - -c) (-M) *
          wigner3j j₂ j₃ f (-c) (M - m₁ - -c) (-(M - m₁)) *
          wigner3j j₁ f J m₁ (M - m₁) (-M)) := by
      rw [phase_threeSpin hA, hsq]
    _ = _ := by ring

/-- The triple projection sum of DLMF 34.5.23 for `{j₁ f J; j₃ e j₂}` reduces to a single sum:
projection conservation fixes two of the three summation variables. -/
private theorem sum_threeJ_triple_eq_sum {j₁ j₂ j₃ J e f : ℚ} (hj₃ : IsAngularMomentum j₃)
    (he : IsAngularMomentum e)
    (m₁ M : ℚ) :
    ∑ a ∈ projections j₃, ∑ b ∈ projections e, ∑ c ∈ projections j₂,
      signPow (j₃ + e + j₂ + a + b + c) * wigner3j j₁ e j₂ m₁ b (-c) *
        wigner3j j₃ f j₂ (-a) (M - m₁) c * wigner3j j₃ e J a (-b) (-M) =
    ∑ c ∈ projections j₂, signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
      wigner3j j₁ e j₂ m₁ (c - m₁) (-c) * wigner3j j₃ f j₂ (-(c + M - m₁)) (M - m₁) c *
        wigner3j j₃ e J (c + M - m₁) (-(c - m₁)) (-M) := by
  simp_rw [sum_comm (s := projections j₃), sum_comm (s := projections e)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single (c + M - m₁)]
  · rw [sum_eq_single (c - m₁)]
    · intro b _ hb
      rw [wigner3j_eq_zero_of_sum_ne_zero _ _ _ (fun h => hb (by linarith))]
      ring
    · intro hb
      rw [wigner3j_of_not (j₁ := j₁) (fun h => hb ((mem_projections_of_isAngularMomentum he).mpr
        h.2.2.1))]
      ring
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [wigner3j_eq_zero_of_sum_ne_zero j₃ f j₂ (fun h => ha (by linarith))]
    ring
  · intro ha
    refine sum_eq_zero fun b _ => ?_
    rw [wigner3j_of_not (j₁ := j₃) (j₂ := f) (fun h => ha
      ((mem_projections_of_isAngularMomentum hj₃).mpr (by
        simpa only [neg_neg] using isProjection_neg_swap h.2.1)))]
    ring

/-- `(2J+1) ∑_{m₁} (j₁ f J; m₁, M-m₁, -M)² = 1` (DLMF 34.3.16 at a fixed projection). -/
private theorem sum_wigner3j_sq_of_projection {j₁ f J M : ℚ} (h₄ : IsTriad j₁ f J)
    (hf : IsAngularMomentum f)
    (hM : IsProjection J M) :
    (2 * (J : ℝ) + 1) * ∑ m₁ ∈ projections j₁,
      wigner3j j₁ f J m₁ (M - m₁) (-M) * wigner3j j₁ f J m₁ (M - m₁) (-M) = 1 := by
  have H := wigner3j_orthogonality_m h₄ (isProjection_neg_swap hM) J (-M)
  simp only [and_self, ite_true] at H
  refine Eq.trans ?_ H
  rw [mul_sum]
  refine sum_congr rfl fun m₁ _ => ?_
  rw [sum_eq_single (M - m₁)]
  · ring
  · intro m₂ _ hm₂
    rw [wigner3j_eq_zero_of_sum_ne_zero _ _ _ (fun h => hm₂ (by linarith))]
    ring
  · intro hm
    rw [wigner3j_of_not (fun h => hm ((mem_projections_of_isAngularMomentum hf).mpr h.2.2.1))]
    ring


/-- The three-spin recoupling overlap at a fixed total magnetic label,
Rao–Lakshminarayanan (6.1)–(6.16). -/
theorem sum_four_clebschGordan_eq_wigner6j (j₁ j₂ j₃ J e f M : ℚ)
    (h₁ : IsTriad j₁ j₂ e) (h₂ : IsTriad e j₃ J)
    (h₃ : IsTriad j₂ j₃ f) (h₄ : IsTriad j₁ f J) (hM : IsProjection J M) :
    (∑ m₁ ∈ projections j₁, ∑ m₂ ∈ projections j₂,
      clebschGordan j₁ m₁ j₂ m₂ e (m₁ + m₂) *
        clebschGordan e (m₁ + m₂) j₃ (M - m₁ - m₂) J M *
        clebschGordan j₂ m₂ j₃ (M - m₁ - m₂) f (M - m₁) *
        clebschGordan j₁ m₁ f (M - m₁) J M) =
      signPow (j₁ + j₂ + j₃ + J) * Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) *
        wigner6j j₁ j₂ e j₃ J f := by
  have hj₂ : IsAngularMomentum j₂ := (h₁.1.add h₁.2.2).of_eq (by ring)
  have hj₃ : IsAngularMomentum j₃ := (h₃.1.add h₃.2.2).of_eq (by ring)
  have he : IsAngularMomentum e := (h₂.1.add h₂.2.1).of_eq (by ring)
  have hf : IsAngularMomentum f := (h₃.2.1.add h₃.2.2).of_eq (by ring)
  have h6 : wigner6j j₁ j₂ e j₃ J f = wigner6j j₁ f J j₃ e j₂ := by
    rw [wigner6j_swap_columns_two_three, wigner6j_flip]
  calc _ = ∑ m₁ ∈ projections j₁, ∑ c ∈ projections j₂,
        signPow (j₁ + j₂ + j₃ + J) * Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) *
          (2 * (J : ℝ) + 1) * (wigner3j j₁ f J m₁ (M - m₁) (-M) *
          (signPow (j₃ + e + j₂ + (c + M - m₁) + (c - m₁) + c) *
            wigner3j j₁ e j₂ m₁ (c - m₁) (-c) * wigner3j j₃ f j₂ (-(c + M - m₁)) (M - m₁) c *
            wigner3j j₃ e J (c + M - m₁) (-(c - m₁)) (-M))) := by
        refine sum_congr rfl fun m₁ _ => ?_
        rw [← sum_projections_neg hj₂]
        exact sum_congr rfl fun c _ => clebschGordan_product_eq_threeJ_product m₁ c
    _ = signPow (j₁ + j₂ + j₃ + J) * Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) *
          (2 * (J : ℝ) + 1) * ∑ m₁ ∈ projections j₁, wigner3j j₁ f J m₁ (M - m₁) (-M) *
            (wigner3j j₁ f J m₁ (M - m₁) (-M) * wigner6j j₁ f J j₃ e j₂) := by
        rw [mul_sum]
        refine sum_congr rfl fun m₁ _ => ?_
        rw [wigner3j_mul_wigner6j, sum_threeJ_triple_eq_sum hj₃ he, mul_sum, mul_sum]
    _ = signPow (j₁ + j₂ + j₃ + J) * Real.sqrt ((2 * e + 1) * (2 * f + 1) : ℚ) *
          wigner6j j₁ f J j₃ e j₂ * ((2 * (J : ℝ) + 1) * ∑ m₁ ∈ projections j₁,
            wigner3j j₁ f J m₁ (M - m₁) (-M) * wigner3j j₁ f J m₁ (M - m₁) (-M)) := by
        rw [mul_sum, mul_sum, mul_sum]
        exact sum_congr rfl fun m₁ _ => by ring
    _ = _ := by rw [sum_wigner3j_sq_of_projection h₄ hf hM, mul_one, h6]


/-- The phase identity behind `clebschGordan_product_eq_threeJ_product₉`. -/
private theorem phase_fourSpin {a b c d e f g h i M ma mb md me : ℚ}
    (hs : ma + mb + md + me = M)
    (hA : IsAdmissible3j a b c ma mb (-(ma + mb)) ∧ IsAdmissible3j d e f md me (-(md + me)) ∧
        IsAdmissible3j c f i (ma + mb) (md + me) (-M) ∧ IsAdmissible3j a d g ma md (-(ma + md)) ∧
        IsAdmissible3j b e h mb me (-(mb + me)) ∧ IsAdmissible3j g h i (ma + md) (mb + me) (-M)) :
    signPow (a - b + (ma + mb)) * signPow (d - e + (md + me)) * signPow (c - f + M) *
        signPow (a - d + (ma + md)) * signPow (b - e + (mb + me)) * signPow (g - h + M) =
      signPow (c + f + i) * signPow (g + h + i) := by
  obtain ⟨⟨⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩⟩, ⟨-, ⟨qa, hqa⟩⟩, ⟨-, ⟨qb, hqb⟩⟩, -, -⟩,
    ⟨-, ⟨⟨pd, hpd⟩, ⟨qd, hqd⟩⟩, ⟨⟨pe, hpe⟩, -⟩, -, -⟩,
    ⟨⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩, -, -, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, -⟩,
    -,
    ⟨⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, ⟨B₃, hB₃⟩⟩, -⟩,
    ⟨⟨⟨H₁, hH₁⟩, ⟨H₂, hH₂⟩, ⟨H₃, hH₃⟩⟩, -⟩⟩ := hA
  rw [signPow_mul_signPow_of_int ⟨(qd : ℤ) - pe, by push_cast; linarith⟩,
    signPow_mul_signPow_of_int ⟨(C₂ : ℤ) - v, by push_cast; linarith⟩,
    signPow_mul_signPow_of_int ⟨(qa : ℤ) - pd, by push_cast; linarith⟩,
    signPow_mul_signPow_of_int ⟨(qb : ℤ) - pe, by push_cast; linarith⟩,
    signPow_mul_signPow_of_int ⟨(H₂ : ℤ) - v, by push_cast; linarith⟩,
    signPow_mul_signPow_of_int ⟨((H₁ + H₂ + H₃ : ℕ) : ℤ), by push_cast; linarith⟩,
    ← signPow_add_two_mul_intCast (c + f + i + (g + h + i))
      (((A₁ + A₂ + A₃ : ℕ) : ℤ) - (B₁ + B₂ + B₃ : ℕ) - (C₁ + C₂ + C₃ : ℕ) + u - v)]
  congr 1
  push_cast
  linarith

/-- The product of the six Clebsch–Gordan coefficients of the four-spin recoupling overlap as the
summand of DLMF 34.7.4 times the outer `3j` symbol `(c f i; -(ma+mb), -(md+me), M)`. -/
private theorem clebschGordan_product_eq_threeJ_product₉ {a b c d e f g h i M : ℚ}
    (ma mb md me : ℚ) (hs : ma + mb + md + me = M) :
    clebschGordan a ma b mb c (ma + mb) * clebschGordan d md e me f (md + me) *
      clebschGordan c (ma + mb) f (md + me) i M * clebschGordan a ma d md g (ma + md) *
      clebschGordan b mb e me h (mb + me) * clebschGordan g (ma + md) h (mb + me) i M =
    Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) * (2 * (i : ℝ) + 1) *
      (wigner3j c f i (-(ma + mb)) (-(md + me)) M *
        (wigner3j a b c ma mb (-(ma + mb)) * wigner3j d e f md me (-(md + me)) *
          wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
          wigner3j b e h mb me (-(mb + me)))) := by
  rw [wigner3j_neg c f i (-(ma + mb)), wigner3j_neg g h i (-(ma + md))]
  simp only [neg_neg, clebschGordan_def]
  by_cases hA : IsAdmissible3j a b c ma mb (-(ma + mb)) ∧ IsAdmissible3j d e f md me (-(md + me)) ∧
      IsAdmissible3j c f i (ma + mb) (md + me) (-M) ∧ IsAdmissible3j a d g ma md (-(ma + md)) ∧
      IsAdmissible3j b e h mb me (-(mb + me)) ∧ IsAdmissible3j g h i (ma + md) (mb + me) (-M)
  swap
  · simp only [not_and_or] at hA
    rcases hA with h' | h' | h' | h' | h' | h' <;> rw [wigner3j_of_not h'] <;> ring
  have hc := twoMulAddOne_nonneg hA.1.1
  have hf := twoMulAddOne_nonneg hA.2.1.1
  have hg := twoMulAddOne_nonneg hA.2.2.2.1.1
  have hi := twoMulAddOne_nonneg hA.2.2.1.1
  have hsq : Real.sqrt (2 * (c : ℝ) + 1) * Real.sqrt (2 * (f : ℝ) + 1) *
      Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (g : ℝ) + 1) * Real.sqrt (2 * (h : ℝ) + 1) *
      Real.sqrt (2 * (i : ℝ) + 1) =
      Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) *
        (2 * (i : ℝ) + 1) := by
    rw [show (((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) : ℝ) =
      (2 * (c : ℝ) + 1) * (2 * (f : ℝ) + 1) * (2 * (g : ℝ) + 1) * (2 * (h : ℝ) + 1) by
      push_cast; ring, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul hc]
    linear_combination Real.sqrt (2 * (c : ℝ) + 1) * Real.sqrt (2 * (f : ℝ) + 1) *
      Real.sqrt (2 * (g : ℝ) + 1) * Real.sqrt (2 * (h : ℝ) + 1) * Real.mul_self_sqrt hi
  calc _ = (signPow (a - b + (ma + mb)) * signPow (d - e + (md + me)) * signPow (c - f + M) *
        signPow (a - d + (ma + md)) * signPow (b - e + (mb + me)) * signPow (g - h + M)) *
        (Real.sqrt (2 * (c : ℝ) + 1) * Real.sqrt (2 * (f : ℝ) + 1) *
          Real.sqrt (2 * (i : ℝ) + 1) * Real.sqrt (2 * (g : ℝ) + 1) *
          Real.sqrt (2 * (h : ℝ) + 1) * Real.sqrt (2 * (i : ℝ) + 1)) *
        (wigner3j a b c ma mb (-(ma + mb)) * wigner3j d e f md me (-(md + me)) *
          wigner3j c f i (ma + mb) (md + me) (-M) * wigner3j a d g ma md (-(ma + md)) *
          wigner3j b e h mb me (-(mb + me)) * wigner3j g h i (ma + md) (mb + me) (-M)) := by ring
    _ = (signPow (c + f + i) * signPow (g + h + i)) *
        (Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) *
          (2 * (i : ℝ) + 1)) *
        (wigner3j a b c ma mb (-(ma + mb)) * wigner3j d e f md me (-(md + me)) *
          wigner3j c f i (ma + mb) (md + me) (-M) * wigner3j a d g ma md (-(ma + md)) *
          wigner3j b e h mb me (-(mb + me)) * wigner3j g h i (ma + md) (mb + me) (-M)) := by
      rw [phase_fourSpin hs hA, hsq]
    _ = _ := by ring

/-- Collapse of a projection sum against a `3j` symbol whose third projection is summed. -/
theorem sum_wigner3j_third {j₁ j₂ j : ℚ} (hj : IsAngularMomentum j) (m₁ m₂ : ℚ)
    (F : ℚ → ℝ) :
    ∑ m ∈ projections j, wigner3j j₁ j₂ j m₁ m₂ m * F m =
      wigner3j j₁ j₂ j m₁ m₂ (-(m₁ + m₂)) * F (-(m₁ + m₂)) := by
  rw [sum_eq_single (-(m₁ + m₂))]
  · intro m _ hm
    rw [wigner3j_eq_zero_of_sum_ne_zero j₁ j₂ j (fun h => hm (by linarith)), zero_mul]
  · intro hm
    rw [wigner3j_of_not (fun h => hm ((mem_projections_of_isAngularMomentum hj).mpr h.2.2.2.1)),
      zero_mul]

/-- The six projection sums of DLMF 34.7.4, summed against the outer `3j` symbol over the
projections of `c` and `f`, collapse to four: projection conservation fixes the other four. -/
private theorem sum_threeJ_nine_eq_sum {a b c d e f g h i : ℚ} (hc : IsAngularMomentum c)
    (hf : IsAngularMomentum f) (hg : IsAngularMomentum g) (hh : IsAngularMomentum h) (M : ℚ) :
    ∑ mc ∈ projections c, ∑ mf ∈ projections f, wigner3j c f i mc mf M *
      ∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e, ∑ mg ∈ projections g, ∑ mh ∈ projections h,
        wigner3j a b c ma mb mc * wigner3j d e f md me mf * wigner3j g h i mg mh M *
          wigner3j a d g ma md mg * wigner3j b e h mb me mh =
    ∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e, wigner3j c f i (-(ma + mb)) (-(md + me)) M *
        (wigner3j a b c ma mb (-(ma + mb)) * wigner3j d e f md me (-(md + me)) *
          wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
          wigner3j b e h mb me (-(mb + me))) := by
  have inner (mc mf ma mb md me : ℚ) : ∑ mg ∈ projections g, ∑ mh ∈ projections h,
      wigner3j a b c ma mb mc * wigner3j d e f md me mf * wigner3j g h i mg mh M *
        wigner3j a d g ma md mg * wigner3j b e h mb me mh =
      wigner3j a b c ma mb mc * wigner3j d e f md me mf *
        wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
        wigner3j b e h mb me (-(mb + me)) := by
    have h1 := sum_wigner3j_third (j₁ := b) (j₂ := e) hh mb me (fun mh => wigner3j a b c ma mb mc *
      wigner3j d e f md me mf * wigner3j g h i (-(ma + md)) mh M *
      wigner3j a d g ma md (-(ma + md)))
    have h2 := sum_wigner3j_third (j₁ := a) (j₂ := d) hg ma md (fun mg => ∑ mh ∈ projections h,
      wigner3j a b c ma mb mc * wigner3j d e f md me mf * wigner3j g h i mg mh M *
      wigner3j b e h mb me mh)
    calc _ = ∑ mg ∈ projections g, wigner3j a d g ma md mg * ∑ mh ∈ projections h,
        wigner3j a b c ma mb mc * wigner3j d e f md me mf * wigner3j g h i mg mh M *
          wigner3j b e h mb me mh := by
          simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ mh ∈ projections h, wigner3j b e h mb me mh * (wigner3j a b c ma mb mc *
          wigner3j d e f md me mf * wigner3j g h i (-(ma + md)) mh M *
          wigner3j a d g ma md (-(ma + md))) := by
          rw [h2, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1]; ring
  simp_rw [inner, mul_sum]
  simp_rw [sum_comm (s := projections f)]
  simp_rw [sum_comm (s := projections c)]
  refine sum_congr rfl fun ma _ => sum_congr rfl fun mb _ => sum_congr rfl fun md _ =>
    sum_congr rfl fun me _ => ?_
  have h3 := sum_wigner3j_third (j₁ := a) (j₂ := b) hc ma mb (fun mc => ∑ mf ∈ projections f,
    wigner3j c f i mc mf M * (wigner3j d e f md me mf *
      wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
      wigner3j b e h mb me (-(mb + me))))
  have h4 := sum_wigner3j_third (j₁ := d) (j₂ := e) hf md me (fun mf =>
    wigner3j c f i (-(ma + mb)) mf M * (wigner3j a b c ma mb (-(ma + mb)) *
      wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
      wigner3j b e h mb me (-(mb + me))))
  calc _ = ∑ mc ∈ projections c, wigner3j a b c ma mb mc * ∑ mf ∈ projections f,
      wigner3j c f i mc mf M * (wigner3j d e f md me mf *
        wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
        wigner3j b e h mb me (-(mb + me))) := by
        rw [sum_comm]; simp_rw [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ mf ∈ projections f, wigner3j d e f md me mf *
      (wigner3j c f i (-(ma + mb)) mf M * (wigner3j a b c ma mb (-(ma + mb)) *
        wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
        wigner3j b e h mb me (-(mb + me)))) := by
        rw [h3, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [h4]; ring

/-- The four-spin recoupling overlap is independent of the chosen total projection, without the
triad condition on `(g, h, i)`. Stronger than Rao–Lakshminarayanan (7.19)–(7.36), which
assume all six triad conditions. -/
theorem sum_six_clebschGordan_eq_wigner9j' (a b c d e f g h i M : ℚ)
    (hab : IsTriad a b c) (hde : IsTriad d e f) (hcf : IsTriad c f i)
    (had : IsTriad a d g) (hbe : IsTriad b e h) (hM : IsProjection i M) :
    (∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e,
        if ma + mb + md + me = M then
          clebschGordan a ma b mb c (ma + mb) *
          clebschGordan d md e me f (md + me) *
          clebschGordan c (ma + mb) f (md + me) i M *
          clebschGordan a ma d md g (ma + md) *
          clebschGordan b mb e me h (mb + me) *
          clebschGordan g (ma + md) h (mb + me) i M else 0) =
      Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) *
        wigner9j a b c d e f g h i := by
  have hc : IsAngularMomentum c := (hab.2.1.add hab.2.2).of_eq (by ring)
  have hf : IsAngularMomentum f := (hde.2.1.add hde.2.2).of_eq (by ring)
  have hg : IsAngularMomentum g := (had.2.1.add had.2.2).of_eq (by ring)
  have hh : IsAngularMomentum h := (hbe.2.1.add hbe.2.2).of_eq (by ring)
  have H := wigner3j_orthogonality_m hcf hM i M
  simp only [and_self, ite_true] at H
  set R := Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ)
  calc _ = ∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e, R * (2 * (i : ℝ) + 1) *
        (wigner3j c f i (-(ma + mb)) (-(md + me)) M *
          (wigner3j a b c ma mb (-(ma + mb)) * wigner3j d e f md me (-(md + me)) *
            wigner3j g h i (-(ma + md)) (-(mb + me)) M * wigner3j a d g ma md (-(ma + md)) *
            wigner3j b e h mb me (-(mb + me)))) := by
        refine sum_congr rfl fun ma _ => sum_congr rfl fun mb _ => sum_congr rfl fun md _ =>
          sum_congr rfl fun me _ => ?_
        split_ifs with hs
        · exact clebschGordan_product_eq_threeJ_product₉ ma mb md me hs
        · rw [wigner3j_eq_zero_of_sum_ne_zero g h i (fun h' => hs (by linarith))]
          ring
    _ = R * (2 * (i : ℝ) + 1) * ∑ mc ∈ projections c, ∑ mf ∈ projections f,
        wigner3j c f i mc mf M * (wigner3j c f i mc mf M * wigner9j a b c d e f g h i) := by
        simp_rw [wigner3j_mul_wigner9j]
        rw [sum_threeJ_nine_eq_sum hc hf hg hh]
        simp only [mul_sum]
    _ = R * wigner9j a b c d e f g h i * ∑ mc ∈ projections c, ∑ mf ∈ projections f,
        (2 * (i : ℝ) + 1) * wigner3j c f i mc mf M * wigner3j c f i mc mf M := by
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [H, mul_one]

/-- The four-spin recoupling overlap is independent of the chosen total projection,
Rao–Lakshminarayanan (7.19)–(7.36). -/
theorem sum_six_clebschGordan_eq_wigner9j (a b c d e f g h i M : ℚ)
    (hab : IsTriad a b c) (hde : IsTriad d e f) (hcf : IsTriad c f i)
    (had : IsTriad a d g) (hbe : IsTriad b e h) (_hgh : IsTriad g h i)
    (hM : IsProjection i M) :
    (∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e,
        if ma + mb + md + me = M then
          clebschGordan a ma b mb c (ma + mb) *
          clebschGordan d md e me f (md + me) *
          clebschGordan c (ma + mb) f (md + me) i M *
          clebschGordan a ma d md g (ma + md) *
          clebschGordan b mb e me h (mb + me) *
          clebschGordan g (ma + md) h (mb + me) i M else 0) =
      Real.sqrt ((2 * c + 1) * (2 * f + 1) * (2 * g + 1) * (2 * h + 1) : ℚ) *
        wigner9j a b c d e f g h i :=
  sum_six_clebschGordan_eq_wigner9j' a b c d e f g h i M hab hde hcf had hbe hM

end DLMF.WignerSymbols
