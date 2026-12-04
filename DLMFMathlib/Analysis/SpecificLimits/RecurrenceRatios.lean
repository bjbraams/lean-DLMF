/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries

/-!
# First-order recurrence ratios and Raabe's test

A forward affine recurrence with a strict limiting contraction converges to its limiting
fixed point. The backward recurrence has the same conclusion under a linear growth bound.
For a ratio satisfying a Riccati recurrence and tending to one, these bounds identify the
first correction after multiplication by the index.

Raabe's summability criterion compares the first-order norm ratio to that of a summable
power series. For a complex ratio tending to one, the first-order correction in the norm
is the real part of the complex correction.
-/

public section

open Filter
open scoped Topology

/-- A forward contraction with a vanishing forcing term has a vanishing solution. -/
private theorem tendsto_zero_of_eventually_succ_le_mul_add {u v : ℕ → ℝ} {q : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hv : Tendsto v atTop (𝓝 0))
    (hrec : ∀ᶠ n in atTop, u (n + 1) ≤ q * u n + v n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp only [η]; positivity
  have hb : 0 < (1 - q) * η := mul_pos (sub_pos.mpr hq₁) hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrec.and (hv.eventually_le_const hb))
  have hiter (n : ℕ) : u (N + n) ≤ q ^ n * u N + η := by
    induction n with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using le_add_of_nonneg_right hη.le
    | succ n ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih hq
      obtain ⟨h₂, h₃⟩ := hN (N + n) (Nat.le_add_right N n)
      rw [pow_succ, ← Nat.add_assoc]
      nlinarith
  have hlim : Tendsto (fun n : ℕ => q ^ n * u N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).mul_const (u N)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually_lt_const hη)
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  have hk := hM k (by omega)
  have hj := hiter k
  dsimp only [η] at hk hj
  linarith

/-- A complex affine recurrence with convergent coefficients and a limiting contraction
converges to the fixed point of the limiting affine map. -/
theorem Complex.tendsto_of_eventually_succ_eq_mul_add {x a b : ℕ → ℂ} {A B : ℂ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hA : ‖A‖ < 1)
    (hrec : ∀ᶠ n in atTop, x (n + 1) = a n * x n + b n) :
    Tendsto x atTop (𝓝 (B / (1 - A))) := by
  let L := B / (1 - A)
  have hn : 1 - A ≠ 0 := by
    intro he
    have hh := sub_eq_zero.mp he
    rw [← hh, norm_one] at hA
    exact lt_irrefl _ hA
  have hL : A * L + B = L := by
    dsimp [L]
    field_simp [hn]
    ring
  obtain ⟨q, hq, hq₁⟩ := exists_between hA
  have hq₀ : 0 ≤ q := (norm_nonneg A).trans hq.le
  have hv : Tendsto (fun n => ‖a n * L + b n - L‖) atTop (𝓝 0) := by
    have h := (((ha.mul_const L).add hb).sub_const L).norm
    simpa only [hL, sub_self, norm_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_zero_of_eventually_succ_le_mul_add (fun _ => norm_nonneg _) hq₀ hq₁ hv ?_
  filter_upwards [hrec, ha.norm.eventually_le_const hq] with n he hn'
  change ‖x (n + 1) - L‖ ≤ q * ‖x n - L‖ + ‖a n * L + b n - L‖
  rw [he, show a n * x n + b n - L =
    a n * (x n - L) + (a n * L + b n - L) by ring]
  have hm : ‖a n * (x n - L)‖ ≤ q * ‖x n - L‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hn' (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add hm le_rfl)

/-- A backward contraction with a vanishing forcing term has a vanishing solution
if its growth is at most linear. -/
private theorem tendsto_zero_of_eventually_le_mul_succ_add {u v : ℕ → ℝ} {q C : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hv : Tendsto v atTop (𝓝 0))
    (hrec : ∀ᶠ n in atTop, u n ≤ q * u (n + 1) + v n)
    (hbound : ∀ᶠ n : ℕ in atTop, u n ≤ C * ((n : ℝ) + 1)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp only [η]; positivity
  have hb : 0 < (1 - q) * η := mul_pos (sub_pos.mpr hq₁) hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hrec.and (hv.eventually_le_const hb)).and hbound)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)]
  have hiter (k : ℕ) : u n - η ≤ q ^ k * (u (n + k) - η) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨⟨h₁, h₂⟩, _⟩ := hN (n + k) (by omega)
      have h₃ : u (n + k) - η ≤ q * (u (n + k + 1) - η) := by linarith
      rw [pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left h₃ (pow_nonneg hq _))
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁
  have hkpow : Tendsto (fun k : ℕ => (k : ℝ) * q ^ k) atTop (𝓝 0) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := q)
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hq₁)
    simpa only [pow_one] using h.tendsto_atTop_zero
  have hlim : Tendsto (fun k : ℕ => q ^ k * (C * ((n : ℝ) + k + 1))) atTop (𝓝 0) := by
    have h := (hpow.mul_const (C * ((n : ℝ) + 1))).add (hkpow.const_mul C)
    simp only [zero_mul, mul_zero, zero_add] at h
    exact h.congr fun k => by ring
  have hle : ∀ k : ℕ, u n - η ≤ q ^ k * (C * ((n : ℝ) + k + 1)) := by
    intro k
    have hbd := (hN (n + k) (by omega)).2
    push_cast at hbd
    exact (hiter k).trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq _))
  have hle₀ : u n - η ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hle)
  dsimp only [η] at hle₀
  linarith

/-- Subtracting the fixed point of the limiting affine recurrence gives a
contractive norm bound with a forcing term tending to zero. -/
private theorem exists_centered_affine_bound {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ → 𝕜} {A B : 𝕜} (hA : Tendsto a atTop (𝓝 A))
    (hB : Tendsto b atTop (𝓝 B)) (hq : ‖A‖ < 1) :
    let L := B / (1 - A)
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ w : 𝕜, ‖a n * w + b n - L‖ ≤ q * ‖w - L‖ + e n := by
  intro L
  have hne : 1 - A ≠ 0 := by
    intro he
    have hn : A = 1 := (sub_eq_zero.mp he).symm
    simp [hn] at hq
  have hL : A * L + B = L := by
    dsimp only [L]
    field_simp
    ring
  obtain ⟨q, hq', hq₁⟩ := exists_between hq
  let e := fun n => a n * L + b n - L
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, hL, sub_self] using ((hA.mul_const L).add hB).sub_const L
  refine ⟨q, (norm_nonneg _).trans hq'.le, hq₁, fun n => ‖e n‖,
    by simpa only [norm_zero] using he.norm, ?_⟩
  filter_upwards [hA.norm.eventually_le_const hq'] with n hn
  intro w
  rw [show a n * w + b n - L = a n * (w - L) + e n by dsimp only [e]; ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)

/-- For a strict limiting contraction, a forward affine recurrence converges
to the fixed point of the limiting affine map. -/
private theorem tendsto_of_eventually_affine_succ {𝕜 : Type*} [NormedField 𝕜]
    {a b x : ℕ → 𝕜} {A B : 𝕜} (hA : Tendsto a atTop (𝓝 A))
    (hB : Tendsto b atTop (𝓝 B)) (hq : ‖A‖ < 1)
    (hrec : ∀ᶠ n in atTop, x (n + 1) = a n * x n + b n) :
    Tendsto x atTop (𝓝 (B / (1 - A))) := by
  let L := B / (1 - A)
  obtain ⟨q, hq₀, hq₁, e, he, hbound⟩ := exists_centered_affine_bound hA hB hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_eventually_succ_le_mul_add (fun n => norm_nonneg (x n - L)) hq₀ hq₁ he ?_
  filter_upwards [hrec, hbound] with n hn hb
  exact hn ▸ hb (x n)

/-- A backward affine recurrence with a strict limiting contraction converges
to the fixed point under an eventual linear bound. -/
private theorem tendsto_of_eventually_affine_of_succ {𝕜 : Type*} [NormedField 𝕜]
    {a b x : ℕ → 𝕜} {A B : 𝕜} {C : ℝ}
    (hA : Tendsto a atTop (𝓝 A)) (hB : Tendsto b atTop (𝓝 B)) (hq : ‖A‖ < 1)
    (hrec : ∀ᶠ n in atTop, x n = a n * x (n + 1) + b n)
    (hbound : ∀ᶠ n : ℕ in atTop, ‖x n‖ ≤ C * ((n : ℝ) + 1)) :
    Tendsto x atTop (𝓝 (B / (1 - A))) := by
  let L := B / (1 - A)
  obtain ⟨q, hq₀, hq₁, e, he, hineq⟩ := exists_centered_affine_bound hA hB hq
  have hbound' : ∀ᶠ n : ℕ in atTop, ‖x n - L‖ ≤ (C + ‖L‖) * ((n : ℝ) + 1) := by
    filter_upwards [hbound] with n hn
    refine (norm_sub_le _ _).trans ?_
    nlinarith [norm_nonneg L, Nat.cast_nonneg (α := ℝ) n]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_zero_of_eventually_le_mul_succ_add
    (fun n => norm_nonneg (x n - L)) hq₀ hq₁ he ?_ hbound'
  filter_upwards [hrec, hineq] with n hn hb
  exact hn ▸ hb (x (n + 1))

/-- The first-order correction of a ratio tending to one under a Riccati
recurrence. A limiting multiplier off the unit circle permits a forward or
backward contraction, and the correction is the corresponding fixed point. -/
theorem Complex.tendsto_natCast_mul_sub_one_of_ratio_recurrence {s a b : ℕ → ℂ} {B κ : ℂ}
    (hs : Tendsto s atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 B)) (hB : ‖B‖ ≠ 1)
    (hdefect : Tendsto (fun n : ℕ => (n : ℂ) * (a n + b n - 1)) atTop (𝓝 κ))
    (hrec : ∀ᶠ n in atTop, s (n + 1) = a n + b n / s n) :
    Tendsto (fun n : ℕ => (n : ℂ) * (s n - 1)) atTop (𝓝 (κ / (1 + B))) := by
  let x := fun n : ℕ => (n : ℂ) * (s n - 1)
  let f := fun n : ℕ => (n : ℂ) * (a n + b n - 1)
  let r := fun n : ℕ => (n : ℂ) / (n + 1 : ℕ)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [r, Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℂ)
  rcases hB.lt_or_gt with hBlt | hBgt
  · have hR : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hr.inv₀ one_ne_zero
    have hcoef : Tendsto (fun n => -((r n)⁻¹ * (b n / s n))) atTop (𝓝 (-B)) := by
      simpa only [Pi.div_apply, one_mul, div_one] using (hR.mul (hb.div hs one_ne_zero)).neg
    have hforce : Tendsto (fun n => (r n)⁻¹ * f n) atTop (𝓝 κ) := by
      simpa only [one_mul] using hR.mul hdefect
    rw [← sub_neg_eq_add]
    refine tendsto_of_eventually_affine_succ hcoef hforce (by simpa only [norm_neg] using hBlt) ?_
    filter_upwards [hrec, hs.eventually_ne one_ne_zero, eventually_ne_atTop 0] with n hn hs₀ hn₀
    have hn₀' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀
    have hn₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [x, f, r]
    rw [hn]
    field_simp
    ring
  · have hB₀ : B ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hBgt)
    have hcoef : Tendsto (fun n => -(r n * (s n / b n))) atTop (𝓝 (-B⁻¹)) := by
      simpa only [Pi.div_apply, one_mul, one_div] using (hr.mul (hs.div hb hB₀)).neg
    have hforce : Tendsto (fun n => (s n / b n) * f n) atTop (𝓝 (κ / B)) := by
      simpa only [Pi.div_apply, f, one_div, one_mul, div_eq_mul_inv, mul_comm B⁻¹ κ] using
        (hs.div hb hB₀).mul hdefect
    have hfix : (κ / B) / (1 - (-B⁻¹)) = κ / (1 + B) := by
      rw [sub_neg_eq_add]
      have he : 1 + B⁻¹ = (1 + B) / B := by field_simp; ring
      rw [he, div_div_div_cancel_right₀ hB₀]
    rw [← hfix]
    refine tendsto_of_eventually_affine_of_succ hcoef hforce ?_ ?_ (C := 1) ?_
    · simpa only [norm_neg, norm_inv] using inv_lt_one_of_one_lt₀ hBgt
    · filter_upwards [hrec, hs.eventually_ne one_ne_zero, hb.eventually_ne hB₀] with n hn hs₀ hb₀
      have hn₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [x, f, r]
      rw [hn]
      field_simp
      ring
    · have hsmall := ((hs.sub_const 1).norm.eventually_lt_const
        (by norm_num : ‖(1 : ℂ) - 1‖ < 1))
      filter_upwards [hsmall] with n hn
      rw [norm_mul, Complex.norm_natCast, one_mul]
      have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [mul_le_mul_of_nonneg_left hn.le hn₀]


/-- The leading real correction to the norm of a complex ratio tending to one. -/
private theorem tendsto_natCast_mul_norm_sub_one {s : ℕ → ℂ} {σ : ℂ}
    (hs : Tendsto s atTop (𝓝 1))
    (hσ : Tendsto (fun n : ℕ => (n : ℂ) * (s n - 1)) atTop (𝓝 σ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (‖s n‖ - 1)) atTop (𝓝 σ.re) := by
  have hσr : Tendsto (fun n : ℕ => (n : ℝ) * (s n - 1).re) atTop (𝓝 σ.re) := by
    simpa only [Function.comp_def, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] using (Complex.continuous_re.tendsto σ).comp hσ
  have hrest : Tendsto (fun n : ℕ => (n : ℝ) * ‖s n - 1‖ ^ 2) atTop (𝓝 0) := by
    have h := hσ.norm.mul (hs.sub_const 1).norm
    simp only [sub_self, norm_zero, mul_zero] at h
    refine h.congr fun n => ?_
    rw [norm_mul, Complex.norm_natCast, pow_two, mul_assoc]
  have hsq : Tendsto (fun n : ℕ => (n : ℝ) * (‖s n‖ ^ 2 - 1)) atTop (𝓝 (2 * σ.re)) := by
    have h := (hσr.const_mul 2).add hrest
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [Complex.sq_norm (s n), Complex.sq_norm (s n - 1)]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    ring
  have hden : Tendsto (fun n => ‖s n‖ + 1) atTop (𝓝 (2 : ℝ)) := by
    simpa only [norm_one, one_add_one_eq_two] using hs.norm.add_const 1
  have ht := hsq.div hden (by norm_num)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  refine ht.congr fun n => ?_
  have hn : 0 < ‖s n‖ + 1 := by positivity
  apply (div_eq_iff hn.ne').mpr
  ring

/-- The first difference of the comparison ratio for the p-series. -/
private theorem tendsto_natCast_mul_rpow_inv_add_sub_one (p : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ((1 + (n : ℝ)⁻¹) ^ (-p) - 1)) atTop (𝓝 (-p)) := by
  have hf : HasDerivAt (fun t : ℝ => (1 + t) ^ (-p)) (-p) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -p)
      (Or.inl (by simp))
    simpa only [id_eq, add_zero, Real.one_rpow, one_mul, mul_one] using h
  have hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  simpa only [Function.comp_def, inv_inv, zero_add, add_zero, Real.one_rpow, smul_eq_mul]
    using hf.tendsto_slope_zero.comp hx

/-- Raabe's test for a normed sequence with an eventual nonzero denominator. -/
theorem summable_of_tendsto_natCast_mul_sub_one_norm_ratio {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} {s : ℝ} (hs : s < -1) (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * (‖u (n + 1)‖ / ‖u n‖ - 1))
      atTop (𝓝 s)) :
    Summable u := by
  obtain ⟨p, hp, hp_s⟩ := exists_between (by linarith : 1 < -s)
  have hlt := hlim.eventually_lt (tendsto_natCast_mul_rpow_inv_add_sub_one p) (by linarith)
  have hrec : ∀ᶠ n in atTop, ‖u (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ p ≤
      ‖u n‖ * (n : ℝ) ^ p := by
    filter_upwards [hlt, hu, eventually_gt_atTop 0] with n hn hne hnz
    have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hnz
    have hratio : ‖u (n + 1)‖ / ‖u n‖ ≤ (1 + (n : ℝ)⁻¹) ^ (-p) := by
      have hh := (mul_lt_mul_iff_of_pos_left hn₀).mp hn
      linarith
    have hscale : (1 + (n : ℝ)⁻¹) ^ (-p) * ((n + 1 : ℕ) : ℝ) ^ p = (n : ℝ) ^ p := by
      rw [Real.rpow_neg (by positivity), mul_comm, ← div_eq_mul_inv,
        ← Real.div_rpow (by positivity) (by positivity)]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
    calc
      ‖u (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ p ≤
          ((1 + (n : ℝ)⁻¹) ^ (-p) * ‖u n‖) * ((n + 1 : ℕ) : ℝ) ^ p :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (norm_pos_iff.mpr hne)).mp hratio)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ‖u n‖ * (n : ℝ) ^ p := by rw [← hscale]; ring
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrec.and (eventually_gt_atTop 0))
  let C := ‖u N‖ * (N : ℝ) ^ p
  have hC (n : ℕ) (hn : N ≤ n) : ‖u n‖ * (n : ℝ) ^ p ≤ C := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hN n hn).1.trans ih
  have hsumm : Summable (fun n : ℕ => C * (n : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -p < -1)).mul_left C
  refine hsumm.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr ((hN n hn).2)
  rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn₀ _)]
  exact hC n hn

/-- A complex sequence whose ratio is 1+σ/n+o(1/n) is summable when
the real part of σ is below -1 and the terms are eventually nonzero. -/
theorem Complex.summable_of_tendsto_natCast_mul_sub_one_ratio {u : ℕ → ℂ} {σ : ℂ} (hσ : σ.re < -1)
    (hu : ∀ᶠ n in atTop, u n ≠ 0)
    (hs : Tendsto (fun n => u (n + 1) / u n) atTop (𝓝 1))
    (hlim : Tendsto (fun n : ℕ => (n : ℂ) * (u (n + 1) / u n - 1)) atTop (𝓝 σ)) :
    Summable u := by
  exact summable_of_tendsto_natCast_mul_sub_one_norm_ratio hσ hu
    (by simpa only [norm_div] using tendsto_natCast_mul_norm_sub_one hs hlim)

