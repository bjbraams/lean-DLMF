/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.WignerSymbols.Basic.Definitions
import DLMF.WignerSymbols.SixJ
import DLMF.WignerSymbols.ThreeJ
import DLMF.WignerSymbols.ThreeJHahn

/-!
# The `9j` symbol

Statements of DLMF §34.6 (the representation 34.6.1 as a sum of products of six `3j` symbols)
and §34.7 (special case, symmetry, orthogonality and sums) for `wigner9j`, which is defined by
the sum 34.6.2 of products of three `6j` symbols.

## Main results

* `wigner9j_eq_sum_threeJ`: DLMF 34.6.1.
* `wigner9j_zero`: DLMF 34.7.1, the case of a zero entry.
* `wigner9j_transpose`, `wigner9j_cycle_rows`, `wigner9j_cycle_columns`,
  `wigner9j_swap_rows`, `wigner9j_swap_columns`: the symmetries of DLMF §34.7(ii).
* `wigner9j_orthogonality`: DLMF 34.7.2.
* `wigner9j_sum_rule`: DLMF 34.7.3.
* `wigner3j_mul_wigner9j`: DLMF 34.7.4.
* `wigner9j_sum_wigner6j`: DLMF 34.7.5.

## Implementation notes

The `9j` symbol vanishes unless every row and every column is a triad (each of them is a
triad of one of the three `6j` factors). Summations over angular momenta run over
`halfIntegersUpTo x` for a bound `x` beyond which the summands vanish, and summations over
projections over `projections j`. The relations are stated for all rational arguments, both
sides vanishing outside the admissible range.

DLMF 34.7.4 is derived from DLMF 34.5.23: the product of `(j₁₃ j₂₃ j₃₃; m)` with the three `6j`
factors of 34.6.2 is expanded by three applications of 34.5.23, and the sum over `x` with its
projections collapses by the completeness relation 34.3.17. DLMF 34.7.3 is derived from 34.6.1
for the second `9j` symbol and 34.7.4 for the first; the sums over `j₁₃` and `j₂₄` collapse by
34.3.17, leaving 34.6.1 for the right side.
-/

public noncomputable section

open Finset

namespace DLMF.WignerSymbols

/-! ## The `9j` symbol as a sum over half-integers -/

/-- The sum over `t = 0, 1, …, ⌊2b⌋` of a function of `t/2` is its sum over the half-integers
`halfIntegersUpTo b`. -/
theorem sum_range_eq_sum_halfIntegersUpTo (b : ℚ) (G : ℚ → ℝ) :
    ∑ t ∈ range (⌊2 * b⌋.toNat + 1), G ((t : ℚ) / 2) = ∑ x ∈ halfIntegersUpTo b, G x := by
  rw [halfIntegersUpTo_def, Finset.sum_image]
  intro x _ y _ h
  have h' : (x : ℚ) = y := by
    have := h
    simp only at this
    linarith
  exact_mod_cast h'

/-- DLMF 34.6.2 written as a sum over the half-integers `x ∈ {0, 1/2, …, j₁₁ + j₃₃}`:
`{9j} = ∑_x (-1)^{2x} (2x+1) {j₁₁ j₂₁ j₃₁; j₃₂ j₃₃ x}{j₁₂ j₂₂ j₃₂; j₂₁ x j₂₃}`
`{j₁₃ j₂₃ j₃₃; x j₁₁ j₁₂}`. -/
theorem wigner9j_eq_sum_halfIntegersUpTo (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      ∑ x ∈ halfIntegersUpTo (j₁₁ + j₃₃), signPow (2 * x) * (2 * (x : ℝ) + 1) *
        wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x * wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃ *
        wigner6j j₁₃ j₂₃ j₃₃ x j₁₁ j₁₂ := by
  rw [wigner9j, ← sum_range_eq_sum_halfIntegersUpTo]
  refine sum_congr rfl fun t _ => ?_
  rw [show 2 * ((t : ℚ) / 2) = ((t : ℕ) : ℚ) by ring, signPow_natCast]
  push_cast
  ring

/-! ## DLMF 34.7.4 from DLMF 34.5.23 -/

/-- The phase identity of the completeness step. -/
private theorem wigner9j_phase_completeness {a b d h x μx μa μb νh νd ρh ρd : ℚ} :
    signPow (2 * x) * signPow (x + a + b + μx + μa + μb) * wigner3j x h d (-μx) νh (-νd) *
        wigner3j x h d μx ρh (-ρd) =
      signPow (a + b + h + d + μa + μb + ρd - ρh) * wigner3j h d x (-νh) νd μx *
        wigner3j h d x ρh (-ρd) μx := by
  rw [wigner3j_neg x h d (-μx), neg_neg, neg_neg, wigner3j_cycle x h d μx,
    wigner3j_cycle x h d μx]
  by_cases hA : IsAdmissible3j h d x ρh (-ρd) μx
  swap
  · rw [wigner3j_of_not hA]; ring
  obtain ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -, -, -, hs⟩ := hA
  have key : signPow (2 * x) * signPow (x + a + b + μx + μa + μb) * signPow (x + h + d) =
      signPow (a + b + h + d + μa + μb + ρd - ρh) := by
    rw [mul_assoc, signPow_mul_signPow_of_int ⟨((t₁ + t₂ + t₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      mul_comm, signPow_mul_signPow_of_int ⟨((t₂ + t₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      ← signPow_add_two_mul_intCast (a + b + h + d + μa + μb + ρd - ρh) ((t₂ + t₃ : ℕ) : ℤ)]
    congr 1
    push_cast
    linarith
  rw [← key]
  ring

/-- The three applications of DLMF 34.5.23 to the summand of the `9j` symbol. -/
private theorem wigner3j_mul_three_wigner6j (a b c d e f g h i x mc mf mi : ℚ) :
    wigner3j c f i mc mf mi *
        (wigner6j a d g h i x * wigner6j b e h d x f * wigner6j c f i x a b) =
      ∑ μx ∈ projections x, ∑ μa ∈ projections a, ∑ μb ∈ projections b,
      ∑ νe ∈ projections e, ∑ νh ∈ projections h, ∑ νd ∈ projections d,
      ∑ ρg ∈ projections g, ∑ ρh ∈ projections h, ∑ ρd ∈ projections d,
        signPow (x + a + b + μx + μa + μb) * signPow (e + h + d + νe + νh + νd) *
          signPow (g + h + d + ρg + ρh + ρd) * wigner3j c a b mc μa (-μb) *
          wigner3j x h d (-μx) νh (-νd) * wigner3j e f d (-νe) mf νd *
          wigner3j e h b νe (-νh) μb * wigner3j x h d μx ρh (-ρd) *
          wigner3j g a d (-ρg) (-μa) ρd * wigner3j g h i ρg (-ρh) mi := by
  rw [show wigner6j a d g h i x = wigner6j x a i g h d by
      rw [wigner6j_flip, wigner6j_swap_columns_two_three, wigner6j_swap_columns],
    show wigner6j b e h d x f = wigner6j x f b e h d by
      rw [wigner6j_flip, wigner6j_swap_columns, wigner6j_swap_columns_two_three]]
  calc _ = ∑ μx ∈ projections x, ∑ μa ∈ projections a, ∑ μb ∈ projections b,
        signPow (x + a + b + μx + μa + μb) * wigner3j c a b mc μa (-μb) *
          (wigner3j x a i μx (-μa) mi * wigner6j x a i g h d) *
          (wigner3j x f b (-μx) mf μb * wigner6j x f b e h d) := by
        rw [show ∀ u v w z : ℝ, u * (v * w * z) = v * w * (u * z) by intros; ring,
          wigner3j_mul_wigner6j]
        simp_rw [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp_rw [wigner3j_mul_wigner6j, mul_sum, sum_mul]
        iterate 9 refine sum_congr rfl fun _ _ => ?_
        ring

/-- The summand of the `9j` symbol times `(c f i; m_c m_f m_i)`, written for the completeness sum
over the projections of `x`. -/
private theorem wigner3j_mul_three_wigner6j_eq_completeness (a b c d e f g h i x mc mf mi : ℚ) :
    signPow (2 * x) * (2 * (x : ℝ) + 1) * (wigner3j c f i mc mf mi *
        (wigner6j a d g h i x * wigner6j b e h d x f * wigner6j c f i x a b)) =
      ∑ μa ∈ projections a, ∑ μb ∈ projections b,
      ∑ νe ∈ projections e, ∑ νh ∈ projections h, ∑ νd ∈ projections d,
      ∑ ρg ∈ projections g, ∑ ρh ∈ projections h, ∑ ρd ∈ projections d,
      ∑ μx ∈ projections x,
        (2 * (x : ℝ) + 1) * wigner3j h d x (-νh) νd μx * wigner3j h d x ρh (-ρd) μx *
          (signPow (a + b + h + d + μa + μb + ρd - ρh) * signPow (e + h + d + νe + νh + νd) *
            signPow (g + h + d + ρg + ρh + ρd) * wigner3j c a b mc μa (-μb) *
            wigner3j e f d (-νe) mf νd * wigner3j e h b νe (-νh) μb *
            wigner3j g a d (-ρg) (-μa) ρd * wigner3j g h i ρg (-ρh) mi) := by
  rw [wigner3j_mul_three_wigner6j, mul_sum]
  simp_rw [mul_sum]
  simp_rw [sum_comm (s := projections x)]
  iterate 9 refine sum_congr rfl fun _ _ => ?_
  rename_i μa _ μb _ νe _ νh _ νd _ ρg _ ρh _ ρd _ μx _
  linear_combination (2 * (x : ℝ) + 1) * signPow (e + h + d + νe + νh + νd) *
    signPow (g + h + d + ρg + ρh + ρd) * wigner3j c a b mc μa (-μb) *
    wigner3j e f d (-νe) mf νd * wigner3j e h b νe (-νh) μb *
    wigner3j g a d (-ρg) (-μa) ρd * wigner3j g h i ρg (-ρh) mi *
    wigner9j_phase_completeness (a := a) (b := b) (d := d) (h := h) (x := x) (μx := μx)
      (μa := μa) (μb := μb)
      (νh := νh) (νd := νd) (ρh := ρh) (ρd := ρd)

/-- The completeness sum over `x` and its projections (DLMF 34.3.17) collapses the projection
sums over `h` and `d`. -/
private theorem sum_completeness_hd {h d νh νd : ℚ} (F : ℚ → ℚ → ℝ)
    (hF : ¬(IsProjection h (-νh) ∧ IsProjection d νd) → F (-νh) (-νd) = 0) :
    ∑ ρh ∈ projections h, ∑ ρd ∈ projections d, ∑ x ∈ halfIntegersUpTo (h + d),
      ∑ μx ∈ projections x, (2 * (x : ℝ) + 1) * wigner3j h d x (-νh) νd μx *
        wigner3j h d x ρh (-ρd) μx * F ρh ρd = F (-νh) (-νd) := by
  by_cases hp : IsProjection h (-νh) ∧ IsProjection d νd
  swap
  · rw [hF hp]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      sum_eq_zero fun _ _ => ?_
    rw [wigner3j_of_not fun h' => hp ⟨h'.2.1, h'.2.2.1⟩]
    ring
  have hh : IsAngularMomentum h := (hp.1.1.add hp.1.2).of_eq (by ring)
  have hd : IsAngularMomentum d := (hp.2.1.add hp.2.2).of_eq (by ring)
  have H (ρh ρd : ℚ) : ∑ x ∈ halfIntegersUpTo (h + d), ∑ μx ∈ projections x,
      (2 * (x : ℝ) + 1) * wigner3j h d x (-νh) νd μx * wigner3j h d x ρh (-ρd) μx * F ρh ρd =
      if ρh = -νh ∧ ρd = -νd then F ρh ρd else 0 := by
    have hiff : (-νh = ρh ∧ νd = -ρd) ↔ (ρh = -νh ∧ ρd = -νd) :=
      ⟨fun h' => ⟨h'.1.symm, by rw [h'.2, neg_neg]⟩, fun h' => ⟨h'.1.symm, by rw [h'.2, neg_neg]⟩⟩
    simp_rw [← sum_mul, wigner3j_orthogonality_j hp.1 hp.2 ρh (-ρd), hiff]
    split_ifs <;> ring
  simp_rw [H]
  rw [sum_eq_single (-νh)]
  · rw [sum_eq_single (-νd)]
    · simp
    · intro ρd _ hne
      simp [hne]
    · intro hn
      exact absurd ((mem_projections_of_isAngularMomentum hd).mpr
        (isProjection_neg_swap hp.2)) hn
  · intro ρh _ hne
    simp [hne]
  · intro hn
    exact absurd ((mem_projections_of_isAngularMomentum hh).mpr hp.1) hn

/-- The phase identity matching the collapsed sum with the summand of DLMF 34.7.4. -/
private theorem wigner9j_phase_target {a b c d e f g h i mc mf mi μa μb νe νh νd ρg : ℚ} :
    wigner3j a b c μa (-μb) mc * wigner3j d e f νd (-νe) mf * wigner3j g h i ρg νh mi *
        wigner3j a d g μa νd ρg * wigner3j b e h (-μb) (-νe) νh =
      signPow (a + b + h + d + μa + μb + -νd - -νh) * signPow (e + h + d + νe + νh + νd) *
        signPow (g + h + d + ρg + -νh + -νd) * wigner3j c a b mc μa (-μb) *
        wigner3j e f d (-νe) mf νd * wigner3j e h b νe (-νh) μb *
        wigner3j g a d (-ρg) (-μa) (-νd) * wigner3j g h i ρg (-(-νh)) mi := by
  rw [wigner3j_neg e h b νe (-νh) μb, wigner3j_neg g a d (-ρg) (-μa) (-νd)]
  simp only [neg_neg]
  rw [wigner3j_cycle c a b, wigner3j_cycle₂ e f d, wigner3j_cycle₂ e h b, wigner3j_cycle g a d]
  by_cases hA : IsAdmissible3j a b c μa (-μb) mc ∧ IsAdmissible3j d e f νd (-νe) mf ∧
      IsAdmissible3j g h i ρg νh mi ∧ IsAdmissible3j a d g μa νd ρg ∧
      IsAdmissible3j b e h (-μb) (-νe) νh
  swap
  · simp only [not_and_or] at hA
    rcases hA with h' | h' | h' | h' | h' <;> rw [wigner3j_of_not h'] <;> ring
  obtain ⟨⟨-, -, ⟨⟨pb, hpb⟩, -⟩, -, -⟩, ⟨-, ⟨⟨pd, hpd⟩, ⟨qd, hqd⟩⟩, ⟨⟨pe, hpe⟩, -⟩, -, -⟩,
    ⟨-, ⟨-, ⟨qg, hqg⟩⟩, ⟨⟨ph, hph⟩, ⟨qh, hqh⟩⟩, -, -⟩,
    ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -, -, -, hs₁⟩,
    ⟨⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩, -, -, -, hs₂⟩⟩ := hA
  have key : signPow (a + b + h + d + μa + μb + νh - νd) * signPow (e + h + d + νe + νh + νd) *
      signPow (g + h + d + ρg - νh - νd) * signPow (e + h + b) * signPow (g + a + d) = 1 := by
    rw [signPow_mul_signPow_of_int ⟨((pe + qh + qd : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((qg + ph + pd : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((u₁ + u₂ + u₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      signPow_mul_signPow_of_int ⟨((t₁ + t₂ + t₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      show a + b + h + d + μa + μb + νh - νd + (e + h + d + νe + νh + νd) +
        (g + h + d + ρg - νh - νd) + (e + h + b) + (g + a + d) =
        ((0 : ℕ) : ℚ) + 2 * ((t₁ + t₂ + t₃ + pb + pe + pd + u₂ + u₃ : ℕ) : ℤ) by
          push_cast; linarith,
      signPow_add_two_mul_intCast, signPow_natCast, pow_zero]
  calc _ = (signPow (a + b + h + d + μa + μb + νh - νd) * signPow (e + h + d + νe + νh + νd) *
        signPow (g + h + d + ρg - νh - νd) * signPow (e + h + b) * signPow (g + a + d)) *
        (wigner3j a b c μa (-μb) mc * wigner3j d e f νd (-νe) mf * wigner3j g h i ρg νh mi *
        wigner3j a d g μa νd ρg * wigner3j b e h (-μb) (-νe) νh) := by rw [key, one_mul]
    _ = _ := by ring_nf

/-- The right side of DLMF 34.7.4 reindexed for `wigner3j_mul_wigner9j_eq_sum`. -/
private theorem wigner3j_mul_wigner9j_rhs {a b c d e f g h i mc mf mi : ℚ}
    (hb : IsAngularMomentum b) (he : IsAngularMomentum e) :
    (∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
    ∑ me ∈ projections e, ∑ mg ∈ projections g, ∑ mh ∈ projections h,
      wigner3j a b c ma mb mc * wigner3j d e f md me mf *
        wigner3j g h i mg mh mi * wigner3j a d g ma md mg *
        wigner3j b e h mb me mh) =
    ∑ μa ∈ projections a, ∑ μb ∈ projections b,
    ∑ νe ∈ projections e, ∑ νh ∈ projections h, ∑ νd ∈ projections d,
    ∑ ρg ∈ projections g,
      signPow (a + b + h + d + μa + μb + -νd - -νh) * signPow (e + h + d + νe + νh + νd) *
        signPow (g + h + d + ρg + -νh + -νd) * wigner3j c a b mc μa (-μb) *
        wigner3j e f d (-νe) mf νd * wigner3j e h b νe (-νh) μb *
        wigner3j g a d (-ρg) (-μa) (-νd) * wigner3j g h i ρg (-(-νh)) mi := by
  simp_rw [sum_comm (s := projections d)]
  simp_rw [sum_comm (s := projections g)]
  refine sum_congr rfl fun μa _ => ?_
  refine Eq.trans (sum_projections_neg hb _).symm (sum_congr rfl fun μb _ => ?_)
  refine Eq.trans (sum_projections_neg he _).symm (sum_congr rfl fun νe _ => ?_)
  iterate 3 refine sum_congr rfl fun _ _ => ?_
  exact wigner9j_phase_target

/-- DLMF 34.7.4 in the letters `a, …, i`. -/
private theorem wigner3j_mul_wigner9j_eq_sum (a b c d e f g h i mc mf mi : ℚ) :
    wigner3j c f i mc mf mi * wigner9j a b c d e f g h i =
      ∑ ma ∈ projections a, ∑ mb ∈ projections b, ∑ md ∈ projections d,
      ∑ me ∈ projections e, ∑ mg ∈ projections g, ∑ mh ∈ projections h,
        wigner3j a b c ma mb mc * wigner3j d e f md me mf *
          wigner3j g h i mg mh mi * wigner3j a d g ma md mg *
          wigner3j b e h mb me mh := by
  by_cases hb : IsAngularMomentum b
  swap
  · have h0 (x : ℚ) : wigner6j b e h d x f = 0 :=
      wigner6j_of_not fun hA => hb ((hA.1.1.add hA.1.2.1).of_eq (by ring))
    have h1 (ma mb : ℚ) : wigner3j a b c ma mb mc = 0 :=
      wigner3j_of_not fun hA => hb ((hA.2.2.1.1.add hA.2.2.1.2).of_eq (by ring))
    rw [wigner9j_eq_sum_halfIntegersUpTo]
    simp [h0, h1]
  by_cases he : IsAngularMomentum e
  swap
  · have h0 (x : ℚ) : wigner6j b e h d x f = 0 :=
      wigner6j_of_not fun hA => he ((hA.1.1.add hA.1.2.2).of_eq (by ring))
    have h1 (md me : ℚ) : wigner3j d e f md me mf = 0 :=
      wigner3j_of_not fun hA => he ((hA.2.2.1.1.add hA.2.2.1.2).of_eq (by ring))
    rw [wigner9j_eq_sum_halfIntegersUpTo]
    simp [h0, h1]
  rw [wigner3j_mul_wigner9j_rhs hb he]
  calc _ = ∑ x ∈ halfIntegersUpTo (h + d), signPow (2 * x) * (2 * (x : ℝ) + 1) *
        (wigner3j c f i mc mf mi *
          (wigner6j a d g h i x * wigner6j b e h d x f * wigner6j c f i x a b)) := by
        rw [wigner9j_eq_sum_halfIntegersUpTo, mul_sum]
        refine Eq.trans (sum_congr rfl fun _ _ => by ring) (sum_halfIntegersUpTo_eq_of_support _
          fun x hx => ?_)
        by_cases hA : IsAdmissible6j a d g h i x
        · exact ⟨mem_halfIntegersUpTo_of_isTriad hA.2.1.cycle.cycle,
            mem_halfIntegersUpTo_of_isTriad hA.2.2.1.cycle.cycle⟩
        · exact absurd (by rw [wigner6j_of_not hA]; ring) hx
    _ = _ := by
        rw [sum_congr rfl fun x _ =>
          wigner3j_mul_three_wigner6j_eq_completeness a b c d e f g h i x mc mf mi]
        simp_rw [sum_comm (s := halfIntegersUpTo (h + d))]
        iterate 6 refine sum_congr rfl fun _ _ => ?_
        refine Eq.trans (sum_completeness_hd _ ?_) rfl
        intro hn
        simp only [not_and_or] at hn
        rcases hn with hn | hn
        · rw [wigner3j_of_not (j₁ := g) (j₂ := h) fun h' => hn (by
            simpa only [neg_neg] using isProjection_neg_swap h'.2.2.1)]
          ring
        · rw [wigner3j_of_not (j₁ := e) (j₂ := f) fun h' => hn h'.2.2.2.1]
          ring

/-- DLMF 34.6.1: the `9j` symbol as the sum over all projections `m_{rs}` of the product of
the six `3j` symbols of its rows and columns. -/
@[dlmf 34.6.E1]
theorem wigner9j_eq_sum_threeJ (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      ∑ m₁₁ ∈ projections j₁₁, ∑ m₁₂ ∈ projections j₁₂, ∑ m₁₃ ∈ projections j₁₃,
      ∑ m₂₁ ∈ projections j₂₁, ∑ m₂₂ ∈ projections j₂₂, ∑ m₂₃ ∈ projections j₂₃,
      ∑ m₃₁ ∈ projections j₃₁, ∑ m₃₂ ∈ projections j₃₂, ∑ m₃₃ ∈ projections j₃₃,
        wigner3j j₁₁ j₁₂ j₁₃ m₁₁ m₁₂ m₁₃ * wigner3j j₂₁ j₂₂ j₂₃ m₂₁ m₂₂ m₂₃ *
          wigner3j j₃₁ j₃₂ j₃₃ m₃₁ m₃₂ m₃₃ * wigner3j j₁₁ j₂₁ j₃₁ m₁₁ m₂₁ m₃₁ *
          wigner3j j₁₂ j₂₂ j₃₂ m₁₂ m₂₂ m₃₂ * wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ := by
  by_cases ht : IsTriad j₁₃ j₂₃ j₃₃
  · calc _ = wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ *
          ∑ m₁₃ ∈ projections j₁₃, ∑ m₂₃ ∈ projections j₂₃, ∑ m₃₃ ∈ projections j₃₃,
            wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ * wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ := by
          rw [wigner3j_sum_sq ht, mul_one]
      _ = ∑ m₁₃ ∈ projections j₁₃, ∑ m₂₃ ∈ projections j₂₃, ∑ m₃₃ ∈ projections j₃₃,
            wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ * (wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ *
              wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃) := by
          simp only [mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp_rw [wigner3j_mul_wigner9j_eq_sum, mul_sum]
          simp_rw [sum_comm (s := projections j₁₃)]
          simp_rw [sum_comm (s := projections j₂₃)]
          simp_rw [sum_comm (s := projections j₃₃)]
          iterate 9 refine sum_congr rfl fun _ _ => ?_
          ring
  · have h0 (m₁₃ m₂₃ m₃₃ : ℚ) : wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ = 0 :=
      wigner3j_of_not fun h => ht h.1
    simp only [h0, mul_zero, sum_const_zero]
    refine sum_eq_zero fun t _ => ?_
    rw [wigner6j_of_not (j₁ := j₁₃) (fun h => ht h.1), mul_zero]

/-! ## §34.7(i) Special case -/

/-- The sum `j₁ + j₂ + j₃` of a triad is a natural number. -/
private lemma isNatQ_add_add_of_isTriad {a b c : ℚ} (h : IsTriad a b c) : IsNatQ (a + b + c) :=
  ((h.1.add h.2.1).add h.2.2).of_eq (by ring)

/-- `2a` is a natural number for the first entry of a triad. -/
private lemma isNatQ_two_mul_of_isTriad {a b c : ℚ} (h : IsTriad a b c) : IsNatQ (2 * a) :=
  (h.1.add h.2.1).of_eq (by ring)

/-- DLMF 34.7.1: `{j₁₁ j₁₂ j₁₃; j₂₁ j₂₂ j₁₃; j₃₁ j₃₁ 0}`
`= (-1)^{j₁₂+j₂₁+j₁₃+j₃₁} ((2j₁₃+1)(2j₃₁+1))^{-1/2} {j₁₁ j₁₂ j₁₃; j₂₂ j₂₁ j₃₁}`. -/
@[dlmf 34.7.E1]
theorem wigner9j_zero (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₃₁ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₁₃ j₃₁ j₃₁ 0 =
      signPow (j₁₂ + j₂₁ + j₁₃ + j₃₁) / Real.sqrt ((2 * (j₁₃ : ℝ) + 1) * (2 * j₃₁ + 1)) *
        wigner6j j₁₁ j₁₂ j₁₃ j₂₂ j₂₁ j₃₁ := by
  have hM : ∀ x : ℚ, wigner6j j₁₂ j₂₂ j₃₁ j₂₁ x j₁₃ = wigner6j x j₁₂ j₁₃ j₂₂ j₂₁ j₃₁ := by
    intro x
    rw [wigner6j_flip, wigner6j_swap_columns]
  have h3 : ∀ x : ℚ, x ≠ j₁₁ → wigner6j j₁₃ j₁₃ 0 x j₁₁ j₁₂ = 0 := by
    intro x hx
    apply wigner6j_of_not
    rintro ⟨-, -, -, ⟨-, ⟨b, hb⟩, ⟨c, hc⟩⟩⟩
    apply hx
    linarith [(b.cast_nonneg : (0 : ℚ) ≤ b), (c.cast_nonneg : (0 : ℚ) ≤ c)]
  have hF3 : wigner6j j₁₃ j₁₃ 0 j₁₁ j₁₁ j₁₂ = wigner6j j₁₂ j₁₁ j₁₃ 0 j₁₃ j₁₁ := by
    rw [wigner6j_flip j₁₃ j₁₃ 0 j₁₁ j₁₁ j₁₂, wigner6j_swap_columns j₁₃ j₁₁ j₁₂ j₁₁ j₁₃ 0,
      wigner6j_swap_columns_two_three j₁₁ j₁₃ j₁₂ j₁₃ j₁₁ 0,
          wigner6j_swap_columns j₁₁ j₁₂ j₁₃ j₁₃ 0 j₁₁]
  have hF1 : wigner6j j₁₁ j₂₁ j₃₁ j₃₁ 0 j₁₁ = wigner6j j₂₁ j₁₁ j₃₁ 0 j₃₁ j₁₁ :=
    wigner6j_swap_columns _ _ _ _ _ _
  unfold wigner9j
  by_cases hk : IsNatQ (2 * j₁₁)
  · obtain ⟨k, hk⟩ := hk
    have hj : ((k : ℚ) / 2) = j₁₁ := by linarith
    rw [Finset.sum_eq_single k]
    · rw [hj, hM, hF1, hF3]
      by_cases t1 : IsTriad j₂₁ j₁₁ j₃₁
      · by_cases t3 : IsTriad j₁₂ j₁₁ j₁₃
        · rw [wigner6j_zero t1, wigner6j_zero t3]
          obtain ⟨n₁, hn₁⟩ := isNatQ_add_add_of_isTriad t1
          obtain ⟨n₂, hn₂⟩ := isNatQ_add_add_of_isTriad t3
          obtain ⟨e₁, he₁⟩ := (t1.symm23.cycle.cycle).2.1.add t1.symm23.cycle.cycle.2.2
          obtain ⟨e₃, he₃⟩ := (t3.symm23.cycle.cycle).2.1.add t3.symm23.cycle.cycle.2.2
          rw [signPow_of_eq (n := (n₁ : ℤ)) (by rw [hn₁]; push_cast; ring),
            signPow_of_eq (n := (n₂ : ℤ)) (by rw [hn₂]; push_cast; ring),
            signPow_of_eq (n := (n₁ : ℤ) + n₂ - k) (by push_cast; linarith)]
          have hx : (2 * (j₁₁ : ℝ) + 1) = (k : ℝ) + 1 := by
            have := congrArg (fun q : ℚ => (q : ℝ)) hk
            push_cast at this; linarith
          have h31 : (2 * (j₃₁ : ℝ) + 1) = (e₁ : ℝ) + 1 := by
            have := congrArg (fun q : ℚ => (q : ℝ)) he₁
            push_cast at this; linarith
          have h13 : (2 * (j₁₃ : ℝ) + 1) = (e₃ : ℝ) + 1 := by
            have := congrArg (fun q : ℚ => (q : ℝ)) he₃
            push_cast at this; linarith
          rw [hx, h31, h13, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num)]
          have hs : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hs0 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
          have hs1 : Real.sqrt ((e₁ : ℝ) + 1) ≠ 0 := by positivity
          have hs3 : Real.sqrt ((e₃ : ℝ) + 1) ≠ 0 := by positivity
          simp only [zpow_natCast]
          field_simp
          rw [hs]
          have : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [this, one_mul]
        · rw [wigner6j_of_not (fun h => t3 h.1), wigner6j_of_not (fun h => t3 h.1.symm12)]
          ring
      · rw [wigner6j_of_not (fun h => t1 h.1), wigner6j_of_not (fun h => t1 h.2.1.symm12)]
        ring
    · intro t _ ht
      rw [h3 _ (fun h => ht (by
        have : (t : ℚ) = k := by linarith
        exact_mod_cast this))]
      ring
    · intro hk'
      exfalso; apply hk'
      rw [mem_range, add_zero, hk, Int.floor_natCast, Int.toNat_natCast]
      omega
  · rw [Finset.sum_eq_zero, wigner6j_of_not (fun h => hk (isNatQ_two_mul_of_isTriad h.1))]
    · ring
    · intro t _
      rw [h3 _ (fun h => hk ⟨t, by linarith⟩)]
      ring

/-! ## §34.7(ii) Symmetry

Even (cyclic) permutations of rows or columns and the transposition leave the `9j` symbol
unchanged; odd permutations of rows or columns give the phase `(-1)^R`, `R` the sum of all
nine arguments. Together these generate the 72 symmetries of DLMF §34.7(ii). -/

/-- DLMF §34.7(ii): invariance under transposition. -/
@[dlmf 34.7.ii]
theorem wigner9j_transpose (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      wigner9j j₁₁ j₂₁ j₃₁ j₁₂ j₂₂ j₃₂ j₁₃ j₂₃ j₃₃ := by
  unfold wigner9j
  refine Finset.sum_congr rfl fun t _ => ?_
  set x : ℚ := (t : ℚ) / 2
  have e1 : wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x = wigner6j j₃₁ j₃₂ j₃₃ x j₁₁ j₂₁ := by
    rw [wigner6j_flip_first_two j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x,
        wigner6j_swap_columns_two_three j₃₂ j₃₃ j₃₁ j₁₁ j₂₁ x,
      wigner6j_swap_columns j₃₂ j₃₁ j₃₃ j₁₁ x j₂₁]
  have e3 : wigner6j j₁₃ j₂₃ j₃₃ x j₁₁ j₁₂ = wigner6j j₁₁ j₁₂ j₁₃ j₂₃ j₃₃ x := by
    rw [wigner6j_flip j₁₃ j₂₃ j₃₃ x j₁₁ j₁₂, wigner6j_swap_columns j₁₃ j₁₁ j₁₂ x j₂₃ j₃₃,
      wigner6j_swap_columns_two_three j₁₁ j₁₃ j₁₂ j₂₃ x j₃₃]
  have e2 : wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃ = wigner6j j₂₁ j₂₂ j₂₃ j₁₂ x j₃₂ := by
    rw [wigner6j_swap_columns j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃, wigner6j_flip j₂₂ j₁₂ j₃₂ x j₂₁ j₂₃,
      wigner6j_swap_columns j₂₂ j₂₁ j₂₃ x j₁₂ j₃₂]
  rw [e1, e2, e3]
  ring

/-- DLMF §34.7(ii): invariance under the cyclic permutation of the rows. -/
@[dlmf 34.7.ii]
theorem wigner9j_cycle_rows (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      wigner9j j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ j₁₁ j₁₂ j₁₃ := by
  rw [wigner9j_eq_sum_threeJ, wigner9j_eq_sum_threeJ]
  simp_rw [Finset.sum_comm (s := projections j₁₁), Finset.sum_comm (s := projections j₁₂),
    Finset.sum_comm (s := projections j₁₃), wigner3j_cycle₂ j₂₁ j₃₁ j₁₁,
    wigner3j_cycle₂ j₂₂ j₃₂ j₁₂, wigner3j_cycle₂ j₂₃ j₃₃ j₁₃]
  iterate 9 refine sum_congr rfl fun _ _ => ?_
  ring

/-- DLMF §34.7(ii): invariance under the cyclic permutation of the columns. -/
@[dlmf 34.7.ii]
theorem wigner9j_cycle_columns (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      wigner9j j₁₂ j₁₃ j₁₁ j₂₂ j₂₃ j₂₁ j₃₂ j₃₃ j₃₁ := by
  rw [wigner9j_transpose, wigner9j_cycle_rows, wigner9j_transpose]

/-- DLMF §34.7(ii): interchanging two rows gives the phase `(-1)^R`. -/
@[dlmf 34.7.ii]
theorem wigner9j_swap_rows (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      signPow (j₁₁ + j₁₂ + j₁₃ + j₂₁ + j₂₂ + j₂₃ + j₃₁ + j₃₂ + j₃₃) *
        wigner9j j₂₁ j₂₂ j₂₃ j₁₁ j₁₂ j₁₃ j₃₁ j₃₂ j₃₃ := by
  by_cases hc : IsTriad j₁₁ j₂₁ j₃₁ ∧ IsTriad j₁₂ j₂₂ j₃₂ ∧ IsTriad j₁₃ j₂₃ j₃₃
  · obtain ⟨n₁, hn₁⟩ := isNatQ_add_add_of_isTriad hc.1
    obtain ⟨n₂, hn₂⟩ := isNatQ_add_add_of_isTriad hc.2.1
    obtain ⟨n₃, hn₃⟩ := isNatQ_add_add_of_isTriad hc.2.2
    have hs : signPow (j₁₁ + j₁₂ + j₁₃ + j₂₁ + j₂₂ + j₂₃ + j₃₁ + j₃₂ + j₃₃) =
        signPow (j₂₁ + j₁₁ + j₃₁) * signPow (j₂₂ + j₁₂ + j₃₂) * signPow (j₂₃ + j₁₃ + j₃₃) := by
      rw [signPow_of_eq (n := ((n₁ + n₂ + n₃ : ℕ) : ℤ)) (by push_cast; linarith),
        signPow_of_eq (n := ((n₁ : ℕ) : ℤ)) (by push_cast; linarith),
        signPow_of_eq (n := ((n₂ : ℕ) : ℤ)) (by push_cast; linarith),
        signPow_of_eq (n := ((n₃ : ℕ) : ℤ)) (by push_cast; linarith)]
      simp only [zpow_natCast, pow_add]
    have H : wigner9j j₂₁ j₂₂ j₂₃ j₁₁ j₁₂ j₁₃ j₃₁ j₃₂ j₃₃ =
        signPow (j₁₁ + j₁₂ + j₁₃ + j₂₁ + j₂₂ + j₂₃ + j₃₁ + j₃₂ + j₃₃) *
          wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ := by
      rw [wigner9j_eq_sum_threeJ, wigner9j_eq_sum_threeJ, hs]
      simp_rw [Finset.sum_comm (s := projections j₁₁), Finset.sum_comm (s := projections j₁₂),
        Finset.sum_comm (s := projections j₁₃), wigner3j_swap j₂₁ j₁₁ j₃₁,
        wigner3j_swap j₂₂ j₁₂ j₃₂, wigner3j_swap j₂₃ j₁₃ j₃₃, Finset.mul_sum]
      iterate 9 refine sum_congr rfl fun _ _ => ?_
      ring
    rw [H, ← mul_assoc, signPow_sq, one_mul]
  · have hz : ∀ {a b c d e f g h i : ℚ}, ¬ (IsTriad a d g ∧ IsTriad b e h ∧ IsTriad c f i) →
        wigner9j a b c d e f g h i = 0 := by
      intro a b c d e f g h i hn
      unfold wigner9j
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases not_and_or.mp hn with h1 | hn'
      · rw [wigner6j_of_not (fun hh => h1 hh.1)]; ring
      rcases not_and_or.mp hn' with h2 | h3
      · rw [wigner6j_of_not (j₁ := b) (fun hh => h2 hh.1)]; ring
      · rw [wigner6j_of_not (j₁ := c) (fun hh => h3 hh.1)]; ring
    rw [hz hc, hz (fun h' => hc ⟨h'.1.symm12, h'.2.1.symm12, h'.2.2.symm12⟩), mul_zero]

/-- DLMF §34.7(ii): interchanging two columns gives the phase `(-1)^R`. -/
@[dlmf 34.7.ii]
theorem wigner9j_swap_columns (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ) :
    wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      signPow (j₁₁ + j₁₂ + j₁₃ + j₂₁ + j₂₂ + j₂₃ + j₃₁ + j₃₂ + j₃₃) *
        wigner9j j₁₂ j₁₁ j₁₃ j₂₂ j₂₁ j₂₃ j₃₂ j₃₁ j₃₃ := by
  rw [wigner9j_transpose, wigner9j_swap_rows, wigner9j_transpose]
  ring_nf

/-! ## §34.7(iv) Orthogonality -/

/-- Orthogonality of the `6j` symbol (DLMF 34.5.14) multiplied by a factor `c` that vanishes
whenever `l₃` is not admissible (one of the triads `(j₁ l₂ l₃)`, `(l₁ j₂ l₃)` fails). -/
theorem mul_sum_wigner6j_orthogonality {j₁ j₂ l₁ l₂ l₃ : ℚ} (c : ℝ)
    (hc : ¬ (IsTriad j₁ l₂ l₃ ∧ IsTriad l₁ j₂ l₃) → c = 0) (l₃' : ℚ) :
    c * ∑ j₃ ∈ halfIntegersUpTo (j₁ + j₂), (2 * (j₃ : ℝ) + 1) * (2 * (l₃ : ℝ) + 1) *
        wigner6j j₁ j₂ j₃ l₁ l₂ l₃ * wigner6j j₁ j₂ j₃ l₁ l₂ l₃' =
      if l₃ = l₃' then c else 0 := by
  by_cases h : IsTriad j₁ l₂ l₃ ∧ IsTriad l₁ j₂ l₃
  · rw [wigner6j_orthogonality h.1 h.2]
    split_ifs <;> ring
  · simp [hc h]

/-- DLMF 34.6.2 in the orientation used for the orthogonality 34.7.2:
`{j₁ j₂ l; j₃ j₄ k; a b j} = ∑_x (-1)^{2x} (2x+1) {j₁ j x; b j₃ a}{j₃ j₄ k; j₂ x b}`
`{j₁ j₂ l; k j x}`. -/
theorem wigner9j_eq_sum_orthogonalityForm (j₁ j₂ l j₃ j₄ k a b j : ℚ) :
    wigner9j j₁ j₂ l j₃ j₄ k a b j =
      ∑ x ∈ halfIntegersUpTo (j₁ + j), signPow (2 * x) * (2 * (x : ℝ) + 1) *
        wigner6j j₁ j x b j₃ a * wigner6j j₃ j₄ k j₂ x b * wigner6j j₁ j₂ l k j x := by
  rw [wigner9j_eq_sum_halfIntegersUpTo]
  refine sum_congr rfl fun x _ => ?_
  rw [wigner6j_flip j₁ j₃ a b j x, wigner6j_swap_columns j₂ j₄ b j₃ x k,
    wigner6j_flip j₄ j₂ b x j₃ k, wigner6j_swap_columns j₄ j₃ k x j₂ b,
    wigner6j_flip l k j x j₁ j₂, wigner6j_swap_columns l j₁ j₂ x k j,
    wigner6j_swap_columns_two_three j₁ l j₂ k x j]


/-- The innermost summation (over `j₁₂`) in the proof of DLMF 34.7.2, by 34.5.14. -/
private theorem wigner9j_orthogonality_sum_inner (j₁ j₂ j₃ j₄ j₁₃ j₂₄ j k x y : ℚ) :
    (wigner6j j₁ j x j₂₄ j₃ j₁₃ * wigner6j j₃ j₄ k j₂ x j₂₄) *
      ∑ l ∈ halfIntegersUpTo (j₁ + j₂), (2 * (l : ℝ) + 1) * (2 * (x : ℝ) + 1) *
        wigner6j j₁ j₂ l k j x * wigner6j j₁ j₂ l k j y =
      if x = y then wigner6j j₁ j x j₂₄ j₃ j₁₃ * wigner6j j₃ j₄ k j₂ x j₂₄ else 0 := by
  refine mul_sum_wigner6j_orthogonality _ (fun h => ?_) y
  rcases not_and_or.mp h with h' | h'
  · rw [wigner6j_of_not (fun hh => h' hh.1), zero_mul]
  · rw [wigner6j_of_not (j₁ := j₃) (fun hh => h' hh.2.2.2.cycle.cycle), mul_zero]

/-- The middle summation (over `j₃₄`) in the proof of DLMF 34.7.2, by 34.5.14. -/
private theorem wigner9j_orthogonality_sum_middle {j₂ j₄ j₂₄ : ℚ} (h₂ : IsTriad j₂ j₄ j₂₄)
    (j₁ j₃ j₁₃ j j₁₃' j₂₄' y : ℚ) :
    (wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₁ j y j₂₄' j₃ j₁₃') *
      ∑ k ∈ halfIntegersUpTo (j₃ + j₄), (2 * (k : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
        wigner6j j₃ j₄ k j₂ y j₂₄ * wigner6j j₃ j₄ k j₂ y j₂₄' =
      if j₂₄ = j₂₄' then wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₁ j y j₂₄' j₃ j₁₃' else 0 := by
  refine mul_sum_wigner6j_orthogonality _ (fun h => ?_) j₂₄'
  rcases not_and_or.mp h with h' | h'
  · rw [wigner6j_of_not (fun hh => h' hh.2.2.2.cycle), zero_mul]
  · exact absurd h₂ h'

/-- DLMF 34.7.2: `∑_{j₁₂, j₃₄} (2j₁₂+1)(2j₃₄+1)(2j₁₃+1)(2j₂₄+1)`
`{j₁ j₂ j₁₂; j₃ j₄ j₃₄; j₁₃ j₂₄ j}{j₁ j₂ j₁₂; j₃ j₄ j₃₄; j₁₃' j₂₄' j} = δ_{j₁₃,j₁₃'} δ_{j₂₄,j₂₄'}`,
for `(j₁ j₃ j₁₃)`, `(j₂ j₄ j₂₄)` and `(j₁₃ j₂₄ j)` triads. -/
@[dlmf 34.7.E2]
theorem wigner9j_orthogonality {j₁ j₂ j₃ j₄ j₁₃ j₂₄ j : ℚ} (h₁ : IsTriad j₁ j₃ j₁₃)
    (h₂ : IsTriad j₂ j₄ j₂₄) (h₃ : IsTriad j₁₃ j₂₄ j) (j₁₃' j₂₄' : ℚ) :
    ∑ j₁₂ ∈ halfIntegersUpTo (j₁ + j₂), ∑ j₃₄ ∈ halfIntegersUpTo (j₃ + j₄),
        (2 * (j₁₂ : ℝ) + 1) * (2 * (j₃₄ : ℝ) + 1) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
          wigner9j j₁ j₂ j₁₂ j₃ j₄ j₃₄ j₁₃ j₂₄ j * wigner9j j₁ j₂ j₁₂ j₃ j₄ j₃₄ j₁₃' j₂₄' j =
      if j₁₃ = j₁₃' ∧ j₂₄ = j₂₄' then 1 else 0 := by
  classical
  have step₁ := wigner9j_orthogonality_sum_inner j₁ j₂ j₃ j₄ j₁₃ j₂₄ j
  have step₂ := wigner9j_orthogonality_sum_middle h₂ j₁ j₃ j₁₃ j j₁₃' j₂₄'
  simp_rw [wigner9j_eq_sum_orthogonalityForm, mul_sum, sum_mul]
  simp_rw [sum_comm (s := halfIntegersUpTo (j₁ + j₂))]
  calc _ = ∑ k ∈ halfIntegersUpTo (j₃ + j₄), ∑ y ∈ halfIntegersUpTo (j₁ + j),
        ∑ x ∈ halfIntegersUpTo (j₁ + j),
          (2 * (k : ℝ) + 1) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) * signPow (2 * x) *
            (signPow (2 * y) * (2 * (y : ℝ) + 1) * wigner6j j₁ j y j₂₄' j₃ j₁₃' *
              wigner6j j₃ j₄ k j₂ y j₂₄') *
            ((wigner6j j₁ j x j₂₄ j₃ j₁₃ * wigner6j j₃ j₄ k j₂ x j₂₄) *
              ∑ l ∈ halfIntegersUpTo (j₁ + j₂), (2 * (l : ℝ) + 1) * (2 * (x : ℝ) + 1) *
                wigner6j j₁ j₂ l k j x * wigner6j j₁ j₂ l k j y) := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun l _ => by ring
    _ = ∑ k ∈ halfIntegersUpTo (j₃ + j₄), ∑ y ∈ halfIntegersUpTo (j₁ + j),
          (2 * (k : ℝ) + 1) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) * signPow (2 * y) *
            (signPow (2 * y) * (2 * (y : ℝ) + 1) * wigner6j j₁ j y j₂₄' j₃ j₁₃' *
              wigner6j j₃ j₄ k j₂ y j₂₄') *
            (wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₃ j₄ k j₂ y j₂₄) := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun y hy => ?_
        simp_rw [step₁, mul_ite, mul_zero]
        rw [sum_ite_eq']
        simp only [hy, ite_true]
    _ = ∑ y ∈ halfIntegersUpTo (j₁ + j), (2 * (j₁₃ : ℝ) + 1) * (2 * (y : ℝ) + 1) *
          ((wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₁ j y j₂₄' j₃ j₁₃') *
            ∑ k ∈ halfIntegersUpTo (j₃ + j₄), (2 * (k : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
              wigner6j j₃ j₄ k j₂ y j₂₄ * wigner6j j₃ j₄ k j₂ y j₂₄') := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        linear_combination (2 * (k : ℝ) + 1) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
          (2 * (y : ℝ) + 1) * wigner6j j₁ j y j₂₄' j₃ j₁₃' * wigner6j j₃ j₄ k j₂ y j₂₄' *
          wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₃ j₄ k j₂ y j₂₄ * signPow_sq (2 * y)
    _ = ∑ y ∈ halfIntegersUpTo (j₁ + j), (2 * (j₁₃ : ℝ) + 1) * (2 * (y : ℝ) + 1) *
          (if j₂₄ = j₂₄' then wigner6j j₁ j y j₂₄ j₃ j₁₃ * wigner6j j₁ j y j₂₄' j₃ j₁₃'
            else 0) := sum_congr rfl fun y _ => by rw [step₂]
    _ = _ := by
        by_cases h24 : j₂₄ = j₂₄'
        · subst h24
          simp only [ite_true, and_true]
          rw [← wigner6j_orthogonality h₁ h₃.cycle j₁₃']
          exact sum_congr rfl fun y _ => by ring
        · simp [h24]

/-! ## §34.7(vi) Sums -/

/-! ## DLMF 34.7.3 from DLMF 34.6.1 and 34.7.4 -/

/-- The `9j` symbol vanishes unless its first row is a triad. -/
theorem wigner9j_eq_zero_of_row₁ {j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ}
    (h : ¬IsTriad j₁₁ j₁₂ j₁₃) : wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ = 0 := by
  unfold wigner9j
  refine sum_eq_zero fun t _ => ?_
  rw [wigner6j_of_not (j₁ := j₁₃) fun h' => h h'.2.1.cycle, mul_zero]

/-- The `9j` symbol vanishes unless its second row is a triad. -/
theorem wigner9j_eq_zero_of_row₂ {j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ : ℚ}
    (h : ¬IsTriad j₂₁ j₂₂ j₂₃) : wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ = 0 := by
  unfold wigner9j
  refine sum_eq_zero fun t _ => ?_
  rw [wigner6j_of_not (j₁ := j₁₂) fun h' => h h'.2.2.1, mul_zero, zero_mul]

/-- The phase of the swapped `3j` symbol in the sum rule. -/
private theorem wigner9j_sum_rule_phase {j₂ j₄ j₂₄ j₂₃ j₃₄ m₂₁ m₂₂ n₂₃ : ℚ} :
    signPow (2 * j₂ + j₂₄ + j₂₃ - j₃₄) * signPow (j₄ + j₂ + j₂₄) *
        wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃ =
      signPow (j₂ + j₂₃ - j₃₄ - j₄) * wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃ := by
  by_cases hA : IsAdmissible3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃
  swap
  · rw [wigner3j_of_not hA]; ring
  obtain ⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -⟩ := hA
  rw [signPow_mul_signPow_of_int ⟨((t₁ + t₂ + t₃ : ℕ) : ℤ), by push_cast; linarith⟩,
    show 2 * j₂ + j₂₄ + j₂₃ - j₃₄ + (j₄ + j₂ + j₂₄) =
      j₂ + j₂₃ - j₃₄ - j₄ + 2 * ((t₁ + t₂ + t₃ : ℕ) : ℤ) by push_cast; linarith,
    signPow_add_two_mul_intCast]

/-- Moving a summation outside a double sum. -/
theorem sum_sum_sum_comm (A B C : Finset ℚ) (f : ℚ → ℚ → ℚ → ℝ) :
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, f x y z = ∑ z ∈ C, ∑ x ∈ A, ∑ y ∈ B, f x y z := by
  calc _ = ∑ x ∈ A, ∑ z ∈ C, ∑ y ∈ B, f x y z := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Moving two summations innermost in a fifteen-fold sum. -/
private theorem sum_reorder₁₅ (S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ S₉ T₁ T₂ T₃ T₄ T₅ T₆ : Finset ℚ)
    (F : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, ∑ a₃ ∈ S₃, ∑ a₄ ∈ S₄, ∑ a₅ ∈ S₅, ∑ a₆ ∈ S₆, ∑ a₇ ∈ S₇, ∑ a₈ ∈ S₈,
      ∑ a₉ ∈ S₉, ∑ b₁ ∈ T₁, ∑ b₂ ∈ T₂, ∑ b₃ ∈ T₃, ∑ b₄ ∈ T₄, ∑ b₅ ∈ T₅, ∑ b₆ ∈ T₆,
        F a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ =
    ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, ∑ a₄ ∈ S₄, ∑ a₅ ∈ S₅, ∑ a₇ ∈ S₇, ∑ a₈ ∈ S₈,
      ∑ a₉ ∈ S₉, ∑ b₁ ∈ T₁, ∑ b₂ ∈ T₂, ∑ b₃ ∈ T₃, ∑ b₄ ∈ T₄, ∑ b₅ ∈ T₅, ∑ b₆ ∈ T₆,
      ∑ a₃ ∈ S₃, ∑ a₆ ∈ S₆, F a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  iterate 8 (rw [sum_sum_sum_comm]; refine sum_congr rfl fun _ _ => ?_)
  rw [sum_sum_sum_comm]

/-- One summand of the expansion of DLMF 34.7.3 by DLMF 34.7.4. -/
private theorem wigner9j_sum_rule_expand_inner (j₁ j₂ j₃ j₄ j₁₂ j₃₄ j₁₄ j₂₃ j j₁₃ j₂₄ : ℚ)
    (n₁₁ n₁₂ n₁₃ n₂₁ n₂₂ n₂₃ n₃₁ n₃₂ n₃₃ : ℚ) :
    signPow (2 * j₂ + j₂₄ + j₂₃ - j₃₄) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
        wigner9j j₁ j₃ j₁₃ j₂ j₄ j₂₄ j₁₂ j₃₄ j *
        (wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₄ j₂ j₂₄ n₂₁ n₂₂ n₂₃ *
          wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ * wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ *
          wigner3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂ * wigner3j j₁₃ j₂₄ j n₁₃ n₂₃ n₃₃) =
      ∑ m₁₁ ∈ projections j₁, ∑ m₁₂ ∈ projections j₃, ∑ m₂₁ ∈ projections j₂,
      ∑ m₂₂ ∈ projections j₄, ∑ m₃₁ ∈ projections j₁₂, ∑ m₃₂ ∈ projections j₃₄,
        signPow (2 * j₂ + j₂₄ + j₂₃ - j₃₄) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
          (wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₄ j₂ j₂₄ n₂₁ n₂₂ n₂₃ *
            wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ * wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ *
            wigner3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂) *
          (wigner3j j₁ j₃ j₁₃ m₁₁ m₁₂ n₁₃ * wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃ *
            wigner3j j₁₂ j₃₄ j m₃₁ m₃₂ n₃₃ * wigner3j j₁ j₂ j₁₂ m₁₁ m₂₁ m₃₁ *
            wigner3j j₃ j₄ j₃₄ m₁₂ m₂₂ m₃₂) := by
  rw [show ∀ u v w : ℝ, u * v * (w * wigner3j j₁₃ j₂₄ j n₁₃ n₂₃ n₃₃) =
      u * w * (wigner3j j₁₃ j₂₄ j n₁₃ n₂₃ n₃₃ * v) by intros; ring, wigner3j_mul_wigner9j_eq_sum]
  simp only [mul_sum]

/-- The summand of DLMF 34.7.3 as a sum over projections, by DLMF 34.6.1 and 34.7.4. -/
private theorem wigner9j_sum_rule_expand (j₁ j₂ j₃ j₄ j₁₂ j₃₄ j₁₄ j₂₃ j j₁₃ j₂₄ : ℚ) :
    signPow (2 * j₂ + j₂₄ + j₂₃ - j₃₄) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
        wigner9j j₁ j₂ j₁₂ j₃ j₄ j₃₄ j₁₃ j₂₄ j * wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j =
      ∑ n₁₁ ∈ projections j₁, ∑ n₁₂ ∈ projections j₃, ∑ n₂₁ ∈ projections j₄,
      ∑ n₂₂ ∈ projections j₂, ∑ n₃₁ ∈ projections j₁₄, ∑ n₃₂ ∈ projections j₂₃,
      ∑ n₃₃ ∈ projections j, ∑ m₁₁ ∈ projections j₁, ∑ m₁₂ ∈ projections j₃,
      ∑ m₂₁ ∈ projections j₂, ∑ m₂₂ ∈ projections j₄, ∑ m₃₁ ∈ projections j₁₂,
      ∑ m₃₂ ∈ projections j₃₄, ∑ n₁₃ ∈ projections j₁₃, ∑ n₂₃ ∈ projections j₂₄,
        (2 * (j₁₃ : ℝ) + 1) * wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₁ j₃ j₁₃ m₁₁ m₁₂ n₁₃ *
          ((2 * (j₂₄ : ℝ) + 1) * wigner3j j₂ j₄ j₂₄ n₂₂ n₂₁ n₂₃ *
            wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃) *
          (signPow (j₂ + j₂₃ - j₃₄ - j₄) * wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ *
            wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ * wigner3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂ *
            wigner3j j₁₂ j₃₄ j m₃₁ m₃₂ n₃₃ * wigner3j j₁ j₂ j₁₂ m₁₁ m₂₁ m₃₁ *
            wigner3j j₃ j₄ j₃₄ m₁₂ m₂₂ m₃₂) := by
  rw [wigner9j_transpose j₁ j₂ j₁₂ j₃ j₄ j₃₄ j₁₃ j₂₄ j,
    wigner9j_eq_sum_threeJ j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j, mul_sum]
  conv_lhs => simp only [mul_sum]
  refine Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      wigner9j_sum_rule_expand_inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine Eq.trans (sum_reorder₁₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  iterate 15 refine sum_congr rfl fun _ _ => ?_
  rename_i n₁₁ _ n₁₂ _ n₂₁ _ n₂₂ _ n₃₁ _ n₃₂ _ n₃₃ _ m₁₁ _ m₁₂ _ m₂₁ _ m₂₂ _ m₃₁ _ m₃₂ _
    n₁₃ _ n₂₃ _
  rw [wigner3j_swap j₄ j₂ j₂₄ n₂₁ n₂₂ n₂₃]
  linear_combination (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
    wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₂ j₄ j₂₄ n₂₂ n₂₁ n₂₃ *
    wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ * wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ *
    wigner3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂ * wigner3j j₁ j₃ j₁₃ m₁₁ m₁₂ n₁₃ *
    wigner3j j₁₂ j₃₄ j m₃₁ m₃₂ n₃₃ * wigner3j j₁ j₂ j₁₂ m₁₁ m₂₁ m₃₁ *
    wigner3j j₃ j₄ j₃₄ m₁₂ m₂₂ m₃₂ *
    wigner9j_sum_rule_phase (j₂ := j₂) (j₄ := j₄) (j₂₄ := j₂₄) (j₂₃ := j₂₃) (j₃₄ := j₃₄)
      (m₂₁ := m₂₁) (m₂₂ := m₂₂) (n₂₃ := n₂₃)

/-- The two completeness sums (DLMF 34.3.17) over `j₁₃` and `j₂₄`. -/
private theorem sum_completeness_two {j₁ j₂ j₃ j₄ n₁₁ n₁₂ n₂₁ n₂₂ : ℚ} (h₁ : IsProjection j₁ n₁₁)
    (h₃ : IsProjection j₃ n₁₂) (h₂ : IsProjection j₂ n₂₂) (h₄ : IsProjection j₄ n₂₁)
    (m₁₁ m₁₂ m₂₁ m₂₂ : ℚ) (Z : ℝ) :
    ∑ j₁₃ ∈ halfIntegersUpTo (j₁ + j₃), ∑ n₁₃ ∈ projections j₁₃,
      ∑ j₂₄ ∈ halfIntegersUpTo (j₂ + j₄), ∑ n₂₃ ∈ projections j₂₄,
        (2 * (j₁₃ : ℝ) + 1) * wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₁ j₃ j₁₃ m₁₁ m₁₂ n₁₃ *
          ((2 * (j₂₄ : ℝ) + 1) * wigner3j j₂ j₄ j₂₄ n₂₂ n₂₁ n₂₃ *
            wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃) * Z =
      (if n₁₁ = m₁₁ ∧ n₁₂ = m₁₂ then 1 else 0) * (if n₂₂ = m₂₁ ∧ n₂₁ = m₂₂ then 1 else 0) * Z := by
  rw [← wigner3j_orthogonality_j h₁ h₃ m₁₁ m₁₂, ← wigner3j_orthogonality_j h₂ h₄ m₂₁ m₂₂,
    mul_assoc]
  conv_rhs => simp only [sum_mul]
  conv_rhs => simp only [mul_sum]
  iterate 4 refine sum_congr rfl fun _ _ => ?_
  ring

/-- The phase relating the collapsed sum to DLMF 34.6.1 for the right side of 34.7.3. -/
private theorem wigner9j_sum_rule_phase₂
    {j₁ j₂ j₃ j₄ j₁₂ j₃₄ j₁₄ j₂₃ j n₁₁ n₁₂ n₂₁ n₂₂ n₃₁ n₃₂ n₃₃ m₃₁ m₃₂ : ℚ} :
    signPow (j₂ + j₂₃ - j₃₄ - j₄) * wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ *
        wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ * wigner3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂ *
        wigner3j j₁₂ j₃₄ j m₃₁ m₃₂ n₃₃ * wigner3j j₁ j₂ j₁₂ n₁₁ n₂₂ m₃₁ *
        wigner3j j₃ j₄ j₃₄ n₁₂ n₂₁ m₃₂ =
      wigner3j j₁ j₂ j₁₂ n₁₁ n₂₂ m₃₁ * wigner3j j₄ j₃ j₃₄ n₂₁ n₁₂ m₃₂ *
        wigner3j j₁₄ j₂₃ j n₃₁ n₃₂ n₃₃ * wigner3j j₁ j₄ j₁₄ n₁₁ n₂₁ n₃₁ *
        wigner3j j₂ j₃ j₂₃ n₂₂ n₁₂ n₃₂ * wigner3j j₁₂ j₃₄ j m₃₁ m₃₂ n₃₃ := by
  rw [wigner3j_swap j₄ j₃ j₃₄, wigner3j_swap j₂ j₃ j₂₃]
  by_cases hA : IsAdmissible3j j₃ j₄ j₃₄ n₁₂ n₂₁ m₃₂ ∧ IsAdmissible3j j₃ j₂ j₂₃ n₁₂ n₂₂ n₃₂
  swap
  · simp only [not_and_or] at hA
    rcases hA with h' | h' <;> rw [wigner3j_of_not h'] <;> ring
  obtain ⟨⟨⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩, ⟨t₃, ht₃⟩⟩, -⟩, ⟨⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, ⟨u₃, hu₃⟩⟩, -⟩⟩ := hA
  have key : signPow (j₄ + j₃ + j₃₄) * signPow (j₂ + j₃ + j₂₃) =
      signPow (j₂ + j₂₃ - j₃₄ - j₄) := by
    rw [signPow_mul_signPow_of_int ⟨((u₁ + u₂ + u₃ : ℕ) : ℤ), by push_cast; linarith⟩,
      show j₄ + j₃ + j₃₄ + (j₂ + j₃ + j₂₃) =
        j₂ + j₂₃ - j₃₄ - j₄ + 2 * ((t₁ + t₂ + t₃ : ℕ) : ℤ) by push_cast; linarith,
      signPow_add_two_mul_intCast]
  rw [← key]
  ring

/-- A permutation of a ninefold sum. -/
private theorem sum_perm₉ (A B C D E F G H I : Finset ℚ)
    (Φ : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, ∑ g ∈ G, ∑ h ∈ H, ∑ i ∈ I,
      Φ a b c d e f g h i =
    ∑ a ∈ A, ∑ d ∈ D, ∑ h ∈ H, ∑ c ∈ C, ∑ b ∈ B, ∑ i ∈ I, ∑ e ∈ E, ∑ f ∈ F, ∑ g ∈ G,
      Φ a b c d e f g h i := by
  simp_rw [sum_comm (s := A)]
  simp_rw [sum_comm (s := D)]
  simp_rw [sum_comm (s := H)]
  simp_rw [sum_comm (s := C)]
  simp_rw [sum_comm (s := B)]
  simp_rw [sum_comm (s := I)]

/-- Moving the summations over `j₁₃, n₁₃` and `j₂₄, n₂₃` innermost. -/
private theorem sum_reorder₁₇ (H₁ H₂ : Finset ℚ) (P Q : ℚ → Finset ℚ)
    (S₁ S₂ S₃ S₄ S₅ S₆ S₇ S₈ S₉ S₁₀ S₁₁ S₁₂ S₁₃ : Finset ℚ)
    (F : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ x ∈ H₁, ∑ y ∈ H₂, ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, ∑ a₃ ∈ S₃, ∑ a₄ ∈ S₄, ∑ a₅ ∈ S₅, ∑ a₆ ∈ S₆,
      ∑ a₇ ∈ S₇, ∑ a₈ ∈ S₈, ∑ a₉ ∈ S₉, ∑ a₁₀ ∈ S₁₀, ∑ a₁₁ ∈ S₁₁, ∑ a₁₂ ∈ S₁₂, ∑ a₁₃ ∈ S₁₃,
      ∑ u ∈ P x, ∑ v ∈ Q y, F x y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ u v =
    ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, ∑ a₃ ∈ S₃, ∑ a₄ ∈ S₄, ∑ a₅ ∈ S₅, ∑ a₆ ∈ S₆,
      ∑ a₇ ∈ S₇, ∑ a₈ ∈ S₈, ∑ a₉ ∈ S₉, ∑ a₁₀ ∈ S₁₀, ∑ a₁₁ ∈ S₁₁, ∑ a₁₂ ∈ S₁₂, ∑ a₁₃ ∈ S₁₃,
      ∑ x ∈ H₁, ∑ u ∈ P x, ∑ y ∈ H₂, ∑ v ∈ Q y,
        F x y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ u v := by
  calc _ = ∑ x ∈ H₁, ∑ a₁ ∈ S₁, ∑ a₂ ∈ S₂, ∑ a₃ ∈ S₃, ∑ a₄ ∈ S₄, ∑ a₅ ∈ S₅, ∑ a₆ ∈ S₆,
      ∑ a₇ ∈ S₇, ∑ a₈ ∈ S₈, ∑ a₉ ∈ S₉, ∑ a₁₀ ∈ S₁₀, ∑ a₁₁ ∈ S₁₁, ∑ a₁₂ ∈ S₁₂, ∑ a₁₃ ∈ S₁₃,
      ∑ u ∈ P x, ∑ y ∈ H₂, ∑ v ∈ Q y,
        F x y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃ u v := by
        refine sum_congr rfl fun _ _ => ?_
        iterate 13 refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
        exact sum_comm
    _ = _ := by
        iterate 13 refine Eq.trans sum_comm (sum_congr rfl fun _ _ => ?_)
        rfl

/-- The completeness sums collapse the projection sums over `m₁₁, m₁₂, m₂₁, m₂₂`. -/
private theorem wigner9j_sum_rule_collapse {j₁ j₂ j₃ j₄ j₁₂ j₃₄ n₁₁ n₁₂ n₂₁ n₂₂ : ℚ}
    (h₁ : IsProjection j₁ n₁₁)
    (h₃ : IsProjection j₃ n₁₂) (h₂ : IsProjection j₂ n₂₂) (h₄ : IsProjection j₄ n₂₁)
    (k₁ : n₁₁ ∈ projections j₁) (k₃ : n₁₂ ∈ projections j₃) (k₂ : n₂₂ ∈ projections j₂)
    (k₄ : n₂₁ ∈ projections j₄) (G : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → ℝ) :
    ∑ m₁₁ ∈ projections j₁, ∑ m₁₂ ∈ projections j₃, ∑ m₂₁ ∈ projections j₂,
      ∑ m₂₂ ∈ projections j₄, ∑ m₃₁ ∈ projections j₁₂, ∑ m₃₂ ∈ projections j₃₄,
      ∑ j₁₃ ∈ halfIntegersUpTo (j₁ + j₃), ∑ n₁₃ ∈ projections j₁₃,
      ∑ j₂₄ ∈ halfIntegersUpTo (j₂ + j₄), ∑ n₂₃ ∈ projections j₂₄,
        (2 * (j₁₃ : ℝ) + 1) * wigner3j j₁ j₃ j₁₃ n₁₁ n₁₂ n₁₃ * wigner3j j₁ j₃ j₁₃ m₁₁ m₁₂ n₁₃ *
          ((2 * (j₂₄ : ℝ) + 1) * wigner3j j₂ j₄ j₂₄ n₂₂ n₂₁ n₂₃ *
            wigner3j j₂ j₄ j₂₄ m₂₁ m₂₂ n₂₃) * G m₁₁ m₁₂ m₂₁ m₂₂ m₃₁ m₃₂ =
      ∑ m₃₁ ∈ projections j₁₂, ∑ m₃₂ ∈ projections j₃₄, G n₁₁ n₁₂ n₂₂ n₂₁ m₃₁ m₃₂ := by
  simp only [sum_completeness_two h₁ h₃ h₂ h₄]
  rw [sum_eq_single n₁₁ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd k₁ h),
    sum_eq_single n₁₂ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd k₃ h),
    sum_eq_single n₂₂ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd k₂ h),
    sum_eq_single n₂₁ (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd k₄ h)]
  simp

/-- DLMF 34.7.3: the sum rule
`∑_{j₁₃, j₂₄} (-1)^{2j₂+j₂₄+j₂₃-j₃₄} (2j₁₃+1)(2j₂₄+1)`
`{j₁ j₂ j₁₂; j₃ j₄ j₃₄; j₁₃ j₂₄ j}{j₁ j₃ j₁₃; j₄ j₂ j₂₄; j₁₄ j₂₃ j}`
`= {j₁ j₂ j₁₂; j₄ j₃ j₃₄; j₁₄ j₂₃ j}`. -/
@[dlmf 34.7.E3]
theorem wigner9j_sum_rule (j₁ j₂ j₃ j₄ j₁₂ j₃₄ j₁₄ j₂₃ j : ℚ) :
    ∑ j₁₃ ∈ halfIntegersUpTo (j₁ + j₃), ∑ j₂₄ ∈ halfIntegersUpTo (j₂ + j₄),
        signPow (2 * j₂ + j₂₄ + j₂₃ - j₃₄) * (2 * (j₁₃ : ℝ) + 1) * (2 * (j₂₄ : ℝ) + 1) *
          wigner9j j₁ j₂ j₁₂ j₃ j₄ j₃₄ j₁₃ j₂₄ j * wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j =
      wigner9j j₁ j₂ j₁₂ j₄ j₃ j₃₄ j₁₄ j₂₃ j := by
  by_cases h₁ : IsAngularMomentum j₁
  swap
  · have hz (j₁₃ j₂₄ : ℚ) : wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j = 0 :=
      wigner9j_eq_zero_of_row₁ fun h => h₁ ((h.1.add h.2.1).of_eq (by ring))
    rw [wigner9j_eq_zero_of_row₁ (j₂₁ := j₄) (j₂₂ := j₃) (j₂₃ := j₃₄) (j₃₁ := j₁₄) (j₃₂ := j₂₃)
      (j₃₃ := j) fun h => h₁ ((h.1.add h.2.1).of_eq (by ring))]
    simp [hz]
  by_cases h₃ : IsAngularMomentum j₃
  swap
  · have hz (j₁₃ j₂₄ : ℚ) : wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j = 0 :=
      wigner9j_eq_zero_of_row₁ fun h => h₃ ((h.1.add h.2.2).of_eq (by ring))
    rw [wigner9j_eq_zero_of_row₂ (j₁₁ := j₁) (j₁₂ := j₂) (j₁₃ := j₁₂) (j₃₁ := j₁₄) (j₃₂ := j₂₃)
      (j₃₃ := j) fun h => h₃ ((h.1.add h.2.2).of_eq (by ring))]
    simp [hz]
  by_cases h₂ : IsAngularMomentum j₂
  swap
  · have hz (j₁₃ j₂₄ : ℚ) : wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j = 0 :=
      wigner9j_eq_zero_of_row₂ fun h => h₂ ((h.1.add h.2.2).of_eq (by ring))
    rw [wigner9j_eq_zero_of_row₁ (j₂₁ := j₄) (j₂₂ := j₃) (j₂₃ := j₃₄) (j₃₁ := j₁₄) (j₃₂ := j₂₃)
      (j₃₃ := j) fun h => h₂ ((h.1.add h.2.2).of_eq (by ring))]
    simp [hz]
  by_cases h₄ : IsAngularMomentum j₄
  swap
  · have hz (j₁₃ j₂₄ : ℚ) : wigner9j j₁ j₃ j₁₃ j₄ j₂ j₂₄ j₁₄ j₂₃ j = 0 :=
      wigner9j_eq_zero_of_row₂ fun h => h₄ ((h.1.add h.2.1).of_eq (by ring))
    rw [wigner9j_eq_zero_of_row₂ (j₁₁ := j₁) (j₁₂ := j₂) (j₁₃ := j₁₂) (j₃₁ := j₁₄) (j₃₂ := j₂₃)
      (j₃₃ := j) fun h => h₄ ((h.1.add h.2.1).of_eq (by ring))]
    simp [hz]
  rw [wigner9j_eq_sum_threeJ j₁ j₂ j₁₂ j₄ j₃ j₃₄ j₁₄ j₂₃ j,
    sum_congr rfl fun j₁₃ _ => sum_congr rfl fun j₂₄ _ =>
      wigner9j_sum_rule_expand j₁ j₂ j₃ j₄ j₁₂ j₃₄ j₁₄ j₂₃ j j₁₃ j₂₄]
  refine Eq.trans (sum_reorder₁₇ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  refine Eq.trans (sum_congr rfl fun n₁₁ k₁ => sum_congr rfl fun n₁₂ k₃ =>
    sum_congr rfl fun n₂₁ k₄ => sum_congr rfl fun n₂₂ k₂ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      wigner9j_sum_rule_collapse ((mem_projections_of_isAngularMomentum h₁).mp k₁)
        ((mem_projections_of_isAngularMomentum h₃).mp k₃)
        ((mem_projections_of_isAngularMomentum h₂).mp k₂)
        ((mem_projections_of_isAngularMomentum h₄).mp k₄) k₁ k₃ k₂ k₄ _) ?_
  refine Eq.trans (sum_perm₉ _ _ _ _ _ _ _ _ _ _) ?_
  iterate 9 refine sum_congr rfl fun _ _ => ?_
  exact wigner9j_sum_rule_phase₂

/-- DLMF 34.7.4: `(j₁₃ j₂₃ j₃₃; m₁₃ m₂₃ m₃₃) {9j}` equals the sum over `m_{r1}, m_{r2}`
(`r = 1, 2, 3`) of the product of the five `3j` symbols of the three rows and of the first two
columns. -/
@[dlmf 34.7.E4]
theorem wigner3j_mul_wigner9j (j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ m₁₃ m₂₃ m₃₃ : ℚ) :
    wigner3j j₁₃ j₂₃ j₃₃ m₁₃ m₂₃ m₃₃ * wigner9j j₁₁ j₁₂ j₁₃ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ =
      ∑ m₁₁ ∈ projections j₁₁, ∑ m₁₂ ∈ projections j₁₂, ∑ m₂₁ ∈ projections j₂₁,
      ∑ m₂₂ ∈ projections j₂₂, ∑ m₃₁ ∈ projections j₃₁, ∑ m₃₂ ∈ projections j₃₂,
        wigner3j j₁₁ j₁₂ j₁₃ m₁₁ m₁₂ m₁₃ * wigner3j j₂₁ j₂₂ j₂₃ m₂₁ m₂₂ m₂₃ *
          wigner3j j₃₁ j₃₂ j₃₃ m₃₁ m₃₂ m₃₃ * wigner3j j₁₁ j₂₁ j₃₁ m₁₁ m₂₁ m₃₁ *
          wigner3j j₁₂ j₂₂ j₃₂ m₁₂ m₂₂ m₃₂ := by
  exact wigner3j_mul_wigner9j_eq_sum _ _ _ _ _ _ _ _ _ _ _ _

/-- DLMF 34.7.5: `∑_{j'} (2j'+1) {j₁₁ j₁₂ j'; j₂₁ j₂₂ j₂₃; j₃₁ j₃₂ j₃₃}{j₁₁ j₁₂ j'; j₂₃ j₃₃ j}`
`= (-1)^{2j} {j₂₁ j₂₂ j₂₃; j₁₂ j j₃₂}{j₃₁ j₃₂ j₃₃; j j₁₁ j₂₁}`. -/
@[dlmf 34.7.E5]
theorem wigner9j_sum_wigner6j (j₁₁ j₁₂ j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ j : ℚ) :
    ∑ j' ∈ halfIntegersUpTo (j₁₁ + j₁₂),
        (2 * (j' : ℝ) + 1) * wigner9j j₁₁ j₁₂ j' j₂₁ j₂₂ j₂₃ j₃₁ j₃₂ j₃₃ *
          wigner6j j₁₁ j₁₂ j' j₂₃ j₃₃ j =
      signPow (2 * j) * wigner6j j₂₁ j₂₂ j₂₃ j₁₂ j j₃₂ * wigner6j j₃₁ j₃₂ j₃₃ j j₁₁ j₂₁ := by
  classical
  have e₃ (y x : ℚ) : wigner6j y j₂₃ j₃₃ x j₁₁ j₁₂ = wigner6j j₁₁ j₁₂ y j₂₃ j₃₃ x := by
    rw [wigner6j_flip y j₂₃ j₃₃ x j₁₁ j₁₂, wigner6j_swap_columns y j₁₁ j₁₂ x j₂₃ j₃₃,
      wigner6j_swap_columns_two_three j₁₁ y j₁₂ j₂₃ x j₃₃]
  have key (x : ℚ) := mul_sum_wigner6j_orthogonality (j₁ := j₁₁) (j₂ := j₁₂) (l₁ := j₂₃)
    (l₂ := j₃₃) (l₃ := x)
    (signPow (2 * x) * wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x * wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃)
    (fun h => by
      rcases not_and_or.mp h with h' | h'
      · rw [wigner6j_of_not (j₁ := j₁₁) (j₂ := j₂₁) (fun hh => h' hh.2.1)]; ring
      · rw [wigner6j_of_not (j₁ := j₁₂) (j₂ := j₂₂) (fun hh => h' hh.2.1.cycle.cycle)]; ring) j
  calc _ = ∑ y ∈ halfIntegersUpTo (j₁₁ + j₁₂), ∑ x ∈ halfIntegersUpTo (j₁₁ + j₃₃),
        (2 * (y : ℝ) + 1) * (signPow (2 * x) * (2 * (x : ℝ) + 1) *
          wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x * wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃ *
            wigner6j j₁₁ j₁₂ y j₂₃ j₃₃ x) * wigner6j j₁₁ j₁₂ y j₂₃ j₃₃ j := by
        refine sum_congr rfl fun y _ => ?_
        rw [wigner9j_eq_sum_halfIntegersUpTo, mul_sum, sum_mul]
        exact sum_congr rfl fun x _ => by rw [e₃]
    _ = ∑ x ∈ halfIntegersUpTo (j₁₁ + j₃₃),
        (signPow (2 * x) * wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x * wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃) *
          ∑ y ∈ halfIntegersUpTo (j₁₁ + j₁₂), (2 * (y : ℝ) + 1) * (2 * (x : ℝ) + 1) *
            wigner6j j₁₁ j₁₂ y j₂₃ j₃₃ x * wigner6j j₁₁ j₁₂ y j₂₃ j₃₃ j := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
    _ = ∑ x ∈ halfIntegersUpTo (j₁₁ + j₃₃), if x = j then
        signPow (2 * x) * wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ x * wigner6j j₁₂ j₂₂ j₃₂ j₂₁ x j₂₃
          else 0 := sum_congr rfl fun x _ => key x
    _ = _ := by
        rw [sum_ite_eq']
        have e₁ : wigner6j j₃₁ j₃₂ j₃₃ j j₁₁ j₂₁ = wigner6j j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ j := by
          rw [wigner6j_flip_first_two j₁₁ j₂₁ j₃₁ j₃₂ j₃₃ j,
            wigner6j_swap_columns_two_three j₃₂ j₃₃ j₃₁ j₁₁ j₂₁ j,
            wigner6j_swap_columns j₃₂ j₃₁ j₃₃ j₁₁ j j₂₁]
        have e₂ : wigner6j j₂₁ j₂₂ j₂₃ j₁₂ j j₃₂ = wigner6j j₁₂ j₂₂ j₃₂ j₂₁ j j₂₃ := by
          rw [wigner6j_swap_columns j₁₂ j₂₂ j₃₂ j₂₁ j j₂₃,
            wigner6j_flip j₂₂ j₁₂ j₃₂ j j₂₁ j₂₃, wigner6j_swap_columns j₂₂ j₂₁ j₂₃ j j₁₂ j₃₂]
        rw [e₁, e₂]
        split_ifs with hj
        · ring
        · rw [wigner6j_of_not (j₁ := j₁₁) (fun hh => hj
            (mem_halfIntegersUpTo_of_isTriad hh.2.1.cycle.cycle))]
          ring

end DLMF.WignerSymbols
