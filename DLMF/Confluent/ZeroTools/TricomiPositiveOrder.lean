/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.TricomiRotated
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.ConnectionWronskians
import DLMF.Gamma.Integrals.BarnesAndRamanujan

/-!
# Nonvanishing of Tricomi U at positive order

The Gamma-normalized order shifts decay rapidly by the rotated Laplace representation.
The three-term recurrence in the order then gives a monotone sequence of imaginary
boundary terms, each proportional to a discrete Wronskian. At a hypothetical zero,
the first Wronskian vanishes, and rapid decay gives the same limit at infinity.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

namespace DLMF.Confluent

/-- Order shifts of Tricomi's function with their Gamma integral normalization. -/
private def tricomiOrderMoment (a b : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  Gamma ((a : ℂ) + n) * kummerU ((a : ℂ) + n) b z

/-- The order shifts inside the rotated Laplace integral are powers of the same quotient. -/
private theorem tricomiKernel_add_nat (a b z : ℂ) (n : ℕ) {t : ℂ} (ht : 0 < t.re) :
    tricomiKernel (a + n) b z t = (t / (1 + t)) ^ n * tricomiKernel a b z t := by
  have ht0 : t ≠ 0 := slitPlane_ne_zero (Or.inl ht)
  have ht1 : 1 + t ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
  unfold tricomiKernel
  rw [show a + n - 1 = a - 1 + n by ring, show b - (a + n) - 1 = b - a - 1 + -(n : ℂ) by ring,
    cpow_add _ _ ht0, cpow_add _ _ ht1, cpow_neg, cpow_natCast, cpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

/-- Gamma-normalized positive order shifts have arbitrarily fast polynomial decay. -/
private theorem exists_norm_tricomiOrderMoment_mul_pow_le {a b : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : z ∈ slitPlane) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      (n : ℝ) ^ m * ‖tricomiOrderMoment a b z n‖ ≤ C / n := by
  let α := -arg z / 2
  let ω := exp (α * I)
  let c := Real.cos α
  let κ := (z * ω).re
  have harg : |arg z| < π := by
    refine abs_lt.mpr ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne ?_⟩
    exact (mem_slitPlane_iff_arg.mp hz).1
  have hα : |α| < π / 2 := by
    dsimp [α]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo (abs_lt.mp hα)
  have hκ : 0 < κ := by
    dsimp only [κ, ω]
    rw [re_mul_exp_mul_I, show arg z + α = -α by dsimp [α]; ring, Real.cos_neg]
    exact mul_pos (norm_pos_iff.mpr (slitPlane_ne_zero hz)) hc
  have hω : ‖ω‖ = 1 := norm_exp_ofReal_mul_I α
  let N := ⌈|((b : ℂ) - a - 1).re|⌉₊
  let D := ((m + 1).factorial : ℝ) / c ^ (m + 1)
  let G := fun r : ℝ => Real.exp (-κ * r) * r ^ (a - 1) * (1 + r) ^ (N + (m + 1))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : IntegrableOn G (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_rpow_mul_one_add_pow (by linarith) hκ _
  have hG0 : 0 ≤ ∫ r in Ioi (0 : ℝ), G r := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro r hr
    have hr' : 0 < r := hr
    dsimp [G]
    positivity
  refine ⟨D * (∫ r in Ioi (0 : ℝ), G r), mul_nonneg hD hG0, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let K := fun r : ℝ => tricomiKernel ((a : ℂ) + n) b z (r * ω)
  have hpoint (r : ℝ) (hr : 0 < r) :
      ‖(n : ℂ) ^ m * K r‖ ≤ D / n * G r := by
    let t : ℂ := r * ω
    have htr : 0 < t.re := re_ofReal_mul_exp_pos hr hα
    have ht : ‖t‖ = r := norm_mul_exp_I_eq r hr.le α
    let d := c / (1 + r)
    have hd : 0 < d := by dsimp [d]; positivity
    have hP : (n : ℝ) ^ m * ‖t / (1 + t)‖ ^ n ≤ D / n * (1 + r) ^ (m + 1) := by
      have hωc : ω * conj ω = 1 := by rw [mul_conj, normSq_eq_norm_sq, hω]; norm_num
      have hden : r + c ≤ ‖1 + t‖ := by
        have h := Complex.re_le_norm ((1 + t) * conj ω)
        rw [norm_mul, norm_conj, hω, mul_one] at h
        rw [add_mul, one_mul, show t * conj ω = (r : ℂ) by
          dsimp [t]; rw [mul_assoc, hωc, mul_one], add_re, conj_re, ofReal_re] at h
        rw [show ω.re = c from exp_ofReal_mul_I_re α, add_comm] at h
        exact h
      have hc1 : c ≤ 1 := Real.cos_le_one _
      have hq : ‖t / (1 + t)‖ ≤ Real.exp (-d) := by
        rw [norm_div, ht]
        calc
          _ ≤ r / (r + c) := div_le_div_of_nonneg_left hr.le (by positivity) hden
          _ = 1 - c / (r + c) := by field_simp; ring
          _ ≤ 1 - d := sub_le_sub_left
            (div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)) _
          _ ≤ _ := by linarith [Real.add_one_le_exp (-d)]
      have hfac : 0 < ((m + 1).factorial : ℝ) := by positivity
      have hp := Real.pow_div_factorial_le_exp ((n : ℝ) * d) (by positivity) (m + 1)
      rw [div_le_iff₀ hfac] at hp
      have hp' := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(n : ℝ) * d)).le
      have h_exp : Real.exp ((n : ℝ) * d) * Real.exp (-(n : ℝ) * d) = 1 := by
        rw [← Real.exp_add, show (n : ℝ) * d + -(n : ℝ) * d = 0 by ring, Real.exp_zero]
      have h_exp_fac : Real.exp ((n : ℝ) * d) * (m + 1).factorial *
          Real.exp (-(n : ℝ) * d) = (m + 1).factorial := by
        calc
          _ = (m + 1).factorial * (Real.exp ((n : ℝ) * d) * Real.exp (-(n : ℝ) * d)) := by ring
          _ = _ := by rw [h_exp, mul_one]
      rw [h_exp_fac] at hp'
      calc
        _ ≤ (n : ℝ) ^ m * Real.exp (-(n : ℝ) * d) := by
          rw [show -(n : ℝ) * d = (n : ℝ) * (-d) by ring, Real.exp_nat_mul]
          gcongr
        _ = (((n : ℝ) * d) ^ (m + 1) * Real.exp (-(n : ℝ) * d)) *
              (((1 + r) ^ (m + 1)) / (c ^ (m + 1) * n)) := by
          dsimp [d]
          rw [mul_pow, div_pow, pow_succ (n : ℝ)]
          field_simp
        _ ≤ _ := by
          rw [show D / n * (1 + r) ^ (m + 1) =
            ((m + 1).factorial : ℝ) * ((1 + r) ^ (m + 1) / (c ^ (m + 1) * n)) by
            dsimp [D]; ring]
          gcongr
    have hK : ‖tricomiKernel (a : ℂ) b z t‖ ≤ Real.exp (-κ * r) * r ^ (a - 1) *
        (1 + r) ^ N := by
      have h := norm_tricomiKernel_le (a : ℂ) (b : ℂ) z t htr.le
        (Nat.le_ceil _ : |((b : ℂ) - a - 1).re| ≤ N)
      have hre : (z * t).re = κ * r := by
        rw [show z * t = (r : ℂ) * (z * ω) by dsimp [t]; ring, re_ofReal_mul, mul_comm]
      rw [ht, hre] at h
      simpa only [ofReal_re, ofReal_im, sub_im, one_im, sub_zero, abs_zero, mul_zero,
        Real.exp_zero, one_mul, mul_one, neg_mul] using h
    dsimp only [K]
    rw [tricomiKernel_add_nat _ _ _ n htr, norm_mul, norm_mul, norm_pow, norm_pow,
      Complex.norm_natCast, ← mul_assoc]
    calc
      _ ≤ (D / n * (1 + r) ^ (m + 1)) *
          (Real.exp (-κ * r) * r ^ (a - 1) * (1 + r) ^ N) := by gcongr
      _ = _ := by simp only [G, pow_add]; ring
  have hA : 0 < ((a : ℂ) + n).re := by
    simp only [add_re, ofReal_re, natCast_re]
    positivity
  have he : tricomiOrderMoment a b z n = ω * (∫ r in Ioi (0 : ℝ), K r) := by
    rw [tricomiOrderMoment, kummerU_eq_tricomiRotated hA hα hκ, tricomiRotated, ← mul_assoc,
      mul_one_div, div_self (Gamma_ne_zero_of_re_pos hA), one_mul]
  calc
    _ = ‖∫ r in Ioi (0 : ℝ), (n : ℂ) ^ m * K r‖ := by
      rw [he, norm_mul, hω, one_mul, integral_const_mul, norm_mul, norm_pow, Complex.norm_natCast]
    _ ≤ ∫ r in Ioi (0 : ℝ), (D / n) * G r :=
      norm_integral_le_of_norm_le (hG.const_mul (D / n))
        (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)
    _ = _ := by rw [integral_const_mul]; ring

/-- The Gamma-normalized contiguous relation with real off-diagonal coefficients. -/
private theorem tricomiOrderMoment_recurrence {a b : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ≠ 0) (n : ℕ) :
    (↑(a + (n : ℝ)) : ℂ) * tricomiOrderMoment a b z n +
      (↑(b - 2 * (a + (n : ℝ) + 1)) : ℂ) * tricomiOrderMoment a b z (n + 1) -
      z * tricomiOrderMoment a b z (n + 1) +
      (↑(a + (n : ℝ) + 2 - b) : ℂ) * tricomiOrderMoment a b z (n + 2) = 0 := by
  let A : ℂ := (a : ℂ) + n
  have hA : 0 < A.re := by simp [A]; positivity
  have hA1 : 0 < (A + 1).re := by simp; linarith
  have h := kummerU_contiguous_a (A + 1) b z hz
  rw [add_sub_cancel_right] at h
  simp only [tricomiOrderMoment, ofReal_add, ofReal_sub, ofReal_mul, ofReal_natCast, ofReal_one,
    ofReal_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ← add_assoc]
  change A * (Gamma A * kummerU A b z) +
    ((b : ℂ) - 2 * (A + 1)) * (Gamma (A + 1) * kummerU (A + 1) b z) -
    z * (Gamma (A + 1) * kummerU (A + 1) b z) +
    (A + 2 - b) * (Gamma (A + 2) * kummerU (A + 2) b z) = 0
  rw [show A + 2 = A + 1 + 1 by ring,
    Gamma_add_one _ (slitPlane_ne_zero (Or.inl hA1)),
    Gamma_add_one _ (slitPlane_ne_zero (Or.inl hA))]
  linear_combination A * Gamma A * h

/-- The positive symmetrizing weight for the order recurrence. -/
private def tricomiOrderWeight (a b : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (a + n + 1 - b) / Real.Gamma (a + n)

/-- Exact cancellation between the neighboring off-diagonal coefficients. -/
private theorem tricomiOrderWeight_succ_mul {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) (n : ℕ) :
    tricomiOrderWeight a b (n + 1) * (a + (n : ℝ)) =
      tricomiOrderWeight a b n * (a + (n : ℝ) + 1 - b) := by
  have hA : 0 < a + (n : ℝ) := by positivity
  have hB : 0 < a + (n : ℝ) + 1 - b := by linarith
  simp only [tricomiOrderWeight, Nat.cast_add, Nat.cast_one, ← add_assoc]
  rw [show a + (n : ℝ) + 1 + 1 - b = (a + (n : ℝ) + 1 - b) + 1 by ring,
    Real.Gamma_add_one hB.ne', Real.Gamma_add_one hA.ne']
  field_simp [(Real.Gamma_pos_of_pos hA).ne', hA.ne']

/-- The normalized moment tends to zero even with the weighted off-diagonal coefficient. -/
private theorem tendsto_weight_mul_norm_tricomiOrderMoment {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 1) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun n : ℕ => tricomiOrderWeight a b n * (a + n + 1 - b) *
      ‖tricomiOrderMoment a b z n‖) atTop (𝓝 0) := by
  obtain ⟨K, T, hK, _, hratio⟩ := DLMF.Gamma.RamanujanIntegral.exists_Gamma_ratio_le (a + 1 - b) a
  obtain ⟨m, hm⟩ := exists_nat_ge (1 - b)
  obtain ⟨C, hC, hmoment⟩ := exists_norm_tricomiOrderMoment_mul_pow_le (b := b) ha hz (m + 1)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ (hnat.const_div_atTop (K * (a + 2 - b) * C))
  · filter_upwards with n
    have hA : 0 < a + (n : ℝ) := by positivity
    have hB : 0 < a + (n : ℝ) + 1 - b := by linarith
    have hw : 0 < tricomiOrderWeight a b n :=
      div_pos (Real.Gamma_pos_of_pos hB) (Real.Gamma_pos_of_pos hA)
    positivity
  filter_upwards [hnat.eventually_ge_atTop T, eventually_ge_atTop (1 : ℕ)] with n hnT hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : 0 < a + (n : ℝ) := by positivity
  have hB : 0 < a + (n : ℝ) + 1 - b := by linarith
  have hB' : a + (n : ℝ) + 1 - b ≤ (a + 2 - b) * (n : ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ a + 1 - b by linarith) (sub_nonneg.mpr hn')]
  have hW : tricomiOrderWeight a b n ≤ K * (n : ℝ) ^ m := by
    unfold tricomiOrderWeight
    apply (div_le_iff₀ (Real.Gamma_pos_of_pos hA)).2
    have hr := hratio (n : ℝ) hnT
    rw [show (n : ℝ) + (a + 1 - b) = a + n + 1 - b by ring,
      add_comm (n : ℝ) a, show a + 1 - b - a = 1 - b by ring] at hr
    refine hr.trans ?_
    have he := Real.rpow_le_rpow_of_exponent_le hn' hm
    rw [Real.rpow_natCast] at he
    gcongr
  calc tricomiOrderWeight a b n * (a + (n : ℝ) + 1 - b) * ‖tricomiOrderMoment a b z n‖
      ≤ (K * (n : ℝ) ^ m) * ((a + 2 - b) * (n : ℝ)) * ‖tricomiOrderMoment a b z n‖ := by
        gcongr
    _ = (K * (a + 2 - b)) * ((n : ℝ) ^ (m + 1) * ‖tricomiOrderMoment a b z n‖) := by
      rw [pow_succ]; ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hmoment n (by omega))
        (mul_nonneg hK (by linarith))

/-- The imaginary part of the normalized recurrence measures the increase of a
discrete Wronskian. -/
private theorem tricomiOrderMoment_recurrence_im {a b : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ≠ 0) (n : ℕ) (F : ℕ → ℂ) (hF : F = tricomiOrderMoment a b z) :
    (a + (n : ℝ) + 2 - b) * (F (n + 2) * conj (F (n + 1))).im -
      (a + (n : ℝ)) * (F (n + 1) * conj (F n)).im =
      z.im * ‖F (n + 1)‖ ^ 2 := by
  have h := tricomiOrderMoment_recurrence (b := b) ha hz n
  rw [← hF] at h
  have hi := congrArg Complex.im (congrArg (· * conj (F (n + 1))) h)
  simp only [add_mul, sub_mul, zero_mul, add_im, sub_im, zero_im, mul_assoc,
    im_ofReal_mul, mul_conj, ofReal_im, add_zero, im_mul_ofReal,
    normSq_eq_norm_sq] at hi
  have hflip : (F n * conj (F (n + 1))).im = -(F (n + 1) * conj (F n)).im := by
    simp only [mul_im, conj_re, conj_im]
    ring
  rw [hflip] at hi
  linear_combination hi

/-- For positive first parameter and real `b ≤ 1`, Tricomi's function has no zero off
the real axis. The discrete Lagrange identity uses the three-term recurrence in the order. -/
theorem kummerU_ne_zero_of_pos_order_of_im_ne_zero {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    {z : ℂ} (him : z.im ≠ 0) : kummerU a b z ≠ 0 := by
  let F := tricomiOrderMoment a b z
  let w := tricomiOrderWeight a b
  let B (n : ℕ) := a + (n : ℝ) + 1 - b
  let W (n : ℕ) := w n * B n * (F (n + 1) * conj (F n)).im / z.im
  have hz : z ∈ slitPlane := Or.inr him
  have hB (n : ℕ) : 0 < B n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [B]
    linarith
  have hw (n : ℕ) : 0 < w n :=
    div_pos (Real.Gamma_pos_of_pos (hB n)) (Real.Gamma_pos_of_pos (by positivity))
  have hstep (n : ℕ) : W (n + 1) - W n = w (n + 1) * ‖F (n + 1)‖ ^ 2 := by
    have hc : w n * B n = w (n + 1) * (a + (n : ℝ)) :=
      (tricomiOrderWeight_succ_mul ha hb n).symm
    dsimp only [W]
    rw [hc, ← sub_div]
    apply (div_eq_iff him).2
    have h := tricomiOrderMoment_recurrence_im (b := b) ha (slitPlane_ne_zero hz) n F rfl
    have hB' : B (n + 1) = a + (n : ℝ) + 2 - b := by push_cast [B]; ring
    rw [hB']
    linear_combination w (n + 1) * h
  have hmono : Monotone W := monotone_nat_of_le_succ fun n => by
    have hpos : 0 ≤ w (n + 1) * ‖F (n + 1)‖ ^ 2 := mul_nonneg (hw (n + 1)).le (sq_nonneg _)
    linarith [hstep n]
  obtain ⟨C, _, hC⟩ := exists_norm_tricomiOrderMoment_mul_pow_le (b := b) ha hz 0
  have hF : Tendsto (fun n => ‖F n‖) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (hn.const_div_atTop C)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simpa only [pow_zero, one_mul, F] using hC n hn
  have hFsucc : Tendsto (fun n => ‖F (n + 1)‖) atTop (𝓝 0) :=
    hF.comp (tendsto_add_atTop_nat 1)
  have hprod := ((tendsto_weight_mul_norm_tricomiOrderMoment ha hb hz).mul hFsucc).div_const |z.im|
  simp only [mul_zero, zero_div] at hprod
  have hWlim : Tendsto W atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (W n)) ?_ hprod
    filter_upwards with n
    simp only [W, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hw n), abs_of_pos (hB n)]
    have hi := abs_im_le_norm (F (n + 1) * conj (F n))
    rw [norm_mul, norm_conj, mul_comm (‖F (n + 1)‖)] at hi
    rw [mul_assoc (w n * B n)]
    gcongr
    exact mul_nonneg (hw n).le (hB n).le
  intro hzero
  have hF0 : F 0 = 0 := by simp [F, tricomiOrderMoment, hzero]
  have hW₀ : W 0 = 0 := by simp [W, hF0]
  have hWzero (n : ℕ) : W n = 0 := by
    refine le_antisymm (ge_of_tendsto hWlim ?_) ?_
    · filter_upwards [eventually_ge_atTop n] with k hk using hmono hk
    · rw [← hW₀]
      exact hmono (Nat.zero_le n)
  have hF1 : F 1 = 0 := by
    have h := (hstep 0).symm
    rw [hWzero, hW₀, sub_self] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Or.resolve_left (mul_eq_zero.mp h) (hw 1).ne'))
  have hU1 : kummerU ((a : ℂ) + 1) b z = 0 := by
    simp only [F, tricomiOrderMoment, Nat.cast_one] at hF1
    exact (mul_eq_zero.mp hF1).resolve_left (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have h := kummerU_contiguous_shift_a ((a : ℂ) + 1) b z (slitPlane_ne_zero hz)
  rw [add_sub_cancel_right, hzero, hU1, mul_zero, zero_add, zero_sub, neg_eq_zero] at h
  have hUder : deriv (kummerU (a : ℂ) b) z = 0 := by
    rw [deriv_kummerU _ _ hz, (mul_eq_zero.mp h).resolve_left (slitPlane_ne_zero hz), mul_zero]
  have hWronskian := wronskian_kummerU_reflected_ne_zero (a : ℂ) b hz
    (Or.inr (by simpa only [neg_im, neg_ne_zero] using him))
  exact hWronskian (by simp [ODE.wronskian, hzero, hUder])

end DLMF.Confluent
