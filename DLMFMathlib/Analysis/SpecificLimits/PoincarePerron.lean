/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

/-!
# Perron's and Pincherle's theorems for three-term recurrences

For a second-order linear recurrence with convergent coefficients and limiting characteristic
roots `ρ₁, ρ₂` of distinct moduli, every solution that is nonzero arbitrarily far out has
eventually nonzero terms and the quotient `x_{p+1}/x_p` tends to one of the roots. If
`‖ρ₂‖ > 1` and the solution is bounded, the limit is the root `ρ₁` of smaller modulus.

The proof follows the two combinations `y_p = x_{p+1} - ρ₂x_p` and `z_p = x_{p+1} - ρ₁x_p`,
which satisfy `y_{p+1} ≈ ρ₁y_p` and `z_{p+1} ≈ ρ₂z_p`. The cone `‖y‖ ≤ ‖z‖` is invariant
on a tail, and the ratio of the smaller component to the larger one tends to zero. Over a
proper normed field, compactness of the unit sphere gives a solution in the smaller-root cone.

## Main results

* `limsup_norm_rpow_inv_natCast_of_equal_root_moduli`: upper exponential growth for equal
  characteristic root moduli, including a repeated root.
* `exists_ratio_limit_of_recurrence`: ratio convergence for distinct characteristic root moduli.
* `exists_fundamental_pair_of_recurrence`: independent solutions in the two cases.
* `tendsto_succ_div_of_recurrence_of_bounded`: `x_{p+1}/x_p → ρ₁` for a bounded solution of
  `x_{p+2} + a_p x_{p+1} + b_p x_p = 0` that is not eventually zero.
* `tendsto_succ_div_of_three_term_recurrence_of_bounded`: the same for
  `γ_p x_p + β_p x_{p+1} + α_p x_{p+2} = 0`.
* `tendsto_nestedFraction_of_minimal`: Pincherle's theorem, the convergence of the continued
  fraction `α_pγ_{p+1}/(β_{p+1} - α_{p+1}γ_{p+2}/(β_{p+2} - ⋯))` to `-α_p f_{p+1}/f_p` for a
  solution `f` with `f_{q+1}/f_q → ρ ∈ (0, 1)`.
-/

public section

open Filter
open scoped Topology

/-- A weighted norm in the triangular characteristic coordinates of a recurrence. -/
private def weightedNorm {𝕜 : Type*} [NormedField 𝕜]
    (weight : ℝ) (root x y : 𝕜) : ℝ :=
  max (weight * ‖x‖) ‖y - root * x‖

private theorem eventually_weightedNorm_bounds {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ → 𝕜} {r₁ r₂ : 𝕜}
    (ha : Tendsto a atTop (𝓝 (-(r₁ + r₂)))) (hb : Tendsto b atTop (𝓝 (r₁ * r₂)))
    (hr : ‖r₂‖ = ‖r₁‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y z : 𝕜, z + a n * y + b n * x = 0 →
      (‖r₁‖ - ε) * weightedNorm ε r₁ x y ≤ weightedNorm ε r₁ y z ∧
        weightedNorm ε r₁ y z ≤ (‖r₁‖ + ε) * weightedNorm ε r₁ x y := by
  let R := ‖r₁‖
  let δ := ε ^ 2 / (R + ε + 1)
  have hR : 0 ≤ R := norm_nonneg _
  have hden : 0 < R + ε + 1 := by positivity
  have hδ : 0 < δ := by positivity
  have hδa := Metric.tendsto_nhds.mp ha δ hδ
  have hδb := Metric.tendsto_nhds.mp hb δ hδ
  filter_upwards [hδa, hδb] with n han hbn
  simp only [dist_eq_norm, sub_neg_eq_add] at han hbn
  intro x y z hrec
  let u := y - r₁ * x
  let W := weightedNorm ε r₁ x y
  let V := weightedNorm ε r₁ y z
  let E := (a n + (r₁ + r₂)) * y + (b n - r₁ * r₂) * x
  have hX : ε * ‖x‖ ≤ W := le_max_left _ _
  have hU : ‖u‖ ≤ W := le_max_right _ _
  have hY₀ : ‖y‖ ≤ R * ‖x‖ + ‖u‖ := by
    have e : y = r₁ * x + u := by simp [u]
    nth_rewrite 1 [e]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
  have hY : ε * ‖y‖ ≤ (R + ε) * W := by
    calc ε * ‖y‖ ≤ R * (ε * ‖x‖) + ε * ‖u‖ := by nlinarith
      _ ≤ R * W + ε * W := add_le_add (mul_le_mul_of_nonneg_left hX hR)
        (mul_le_mul_of_nonneg_left hU hε.le)
      _ = _ := by ring
  have hError : ‖E‖ ≤ ε * W := by
    have hbound : ‖E‖ ≤ δ * ‖y‖ + δ * ‖x‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right han.le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hbn.le (norm_nonneg _))
    apply le_of_mul_le_mul_left (a := ε) _ hε
    calc ε * ‖E‖ ≤ δ * (ε * ‖y‖) + δ * (ε * ‖x‖) := by nlinarith
      _ ≤ δ * ((R + ε) * W) + δ * W :=
        add_le_add (mul_le_mul_of_nonneg_left hY hδ.le) (mul_le_mul_of_nonneg_left hX hδ.le)
      _ = ε * (ε * W) := by dsimp only [δ]; field_simp [hden.ne']
  have hzu : z - r₁ * y = r₂ * u - E := by
    dsimp only [u, E]
    linear_combination hrec
  have hV₁ : ε * ‖y‖ ≤ V := le_max_left _ _
  have hV₂ : ‖z - r₁ * y‖ ≤ V := le_max_right _ _
  constructor
  · have hleft : R * (ε * ‖x‖) ≤ V + ε * W := by
      calc R * (ε * ‖x‖) = ε * ‖r₁ * x‖ := by rw [norm_mul]; ring
        _ ≤ ε * (‖y‖ + ‖u‖) := by
          apply mul_le_mul_of_nonneg_left _ hε.le
          rw [show r₁ * x = y - u by simp [u]]
          exact norm_sub_le _ _
        _ ≤ V + ε * W := by
          rw [mul_add]
          exact add_le_add hV₁ (mul_le_mul_of_nonneg_left hU hε.le)
    have hright : R * ‖u‖ ≤ V + ε * W := by
      calc R * ‖u‖ = ‖r₂ * u‖ := by rw [norm_mul, hr]
        _ ≤ ‖z - r₁ * y‖ + ‖E‖ := by
          conv_lhs => rw [show r₂ * u = (z - r₁ * y) + E by rw [hzu, sub_add_cancel]]
          exact norm_add_le _ _
        _ ≤ _ := add_le_add hV₂ hError
    change (R - ε) * W ≤ V
    have hmax : R * W ≤ V + ε * W := by
      change R * max (ε * ‖x‖) ‖u‖ ≤ _
      rw [mul_max_of_nonneg _ _ hR]
      exact max_le hleft hright
    linarith
  · change max (ε * ‖y‖) ‖z - r₁ * y‖ ≤ (R + ε) * W
    refine max_le hY ?_
    rw [hzu]
    calc ‖r₂ * u - E‖ ≤ ‖r₂ * u‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ R * W + ε * W := by
        rw [norm_mul, hr]
        exact add_le_add (mul_le_mul_of_nonneg_left hU hR) hError
      _ = _ := by ring

private theorem eventually_geometric_bounds {𝕜 : Type*} [NormedField 𝕜]
    {a b x : ℕ → 𝕜} {r₁ r₂ : 𝕜}
    (ha : Tendsto a atTop (𝓝 (-(r₁ + r₂)))) (hb : Tendsto b atTop (𝓝 (r₁ * r₂)))
    (hr : ‖r₂‖ = ‖r₁‖)
    (hx : ∀ᶠ n in atTop, x (n + 2) + a n * x (n + 1) + b n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) {ε : ℝ} (hε : 0 < ε) (hεr : ε < ‖r₁‖) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n in atTop,
      c * (‖r₁‖ - ε) ^ n ≤ weightedNorm ε r₁ (x n) (x (n + 1)) ∧
        weightedNorm ε r₁ (x n) (x (n + 1)) ≤ C * (‖r₁‖ + ε) ^ n := by
  let W (n : ℕ) := weightedNorm ε r₁ (x n) (x (n + 1))
  let p := ‖r₁‖ - ε
  let q := ‖r₁‖ + ε
  have hp : 0 < p := sub_pos.mpr hεr
  have hq : 0 < q := by positivity
  have hstep : ∀ᶠ n in atTop, p * W n ≤ W (n + 1) ∧ W (n + 1) ≤ q * W n := by
    filter_upwards [eventually_weightedNorm_bounds ha hb hr hε, hx] with n hn hn'
    exact hn _ _ _ hn'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  obtain ⟨m, hm, hxm⟩ := frequently_atTop.mp hne N
  have hWm : 0 < W m :=
    (mul_pos hε (norm_pos_iff.mpr hxm)).trans_le (le_max_left _ _)
  have hpow (k : ℕ) : p ^ k * W m ≤ W (m + k) ∧ W (m + k) ≤ q ^ k * W m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hN (m + k) (by omega)
      constructor
      · rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih.1 hp.le).trans h.1
      · rw [pow_succ', mul_assoc]
        exact h.2.trans (mul_le_mul_of_nonneg_left ih.2 hq.le)
  refine ⟨W m / p ^ m, by positivity, W m / q ^ m, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m] with j hj
  obtain ⟨hl, hu⟩ := hpow (j - m)
  rw [Nat.add_sub_of_le hj] at hl hu
  have hre (t : ℝ) (ht : 0 < t) : W m / t ^ m * t ^ j = t ^ (j - m) * W m := by
    have H : t ^ j = t ^ (j - m) * t ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [H]
    field_simp [ht.ne']
  change W m / p ^ m * p ^ j ≤ W j ∧ W j ≤ W m / q ^ m * q ^ j
  rw [hre p hp, hre q hq]
  exact ⟨hl, hu⟩

/-- With characteristic roots of the same positive modulus, that modulus is the upper
exponential growth rate of every nonzero tail of a second-order recurrence. -/
theorem limsup_norm_rpow_inv_natCast_of_equal_root_moduli {𝕜 : Type*} [NormedField 𝕜]
    {a b x : ℕ → 𝕜} {r₁ r₂ : 𝕜}
    (ha : Tendsto a atTop (𝓝 (-(r₁ + r₂)))) (hb : Tendsto b atTop (𝓝 (r₁ * r₂)))
    (hr : ‖r₂‖ = ‖r₁‖) (hr₁ : r₁ ≠ 0)
    (hx : ∀ᶠ n in atTop, x (n + 2) + a n * x (n + 1) + b n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    limsup (fun n : ℕ => ‖x n‖ ^ ((n : ℝ)⁻¹)) atTop = ‖r₁‖ := by
  let R := ‖r₁‖
  let g (n : ℕ) : ℝ := ‖x n‖ ^ ((n : ℝ)⁻¹)
  have hR : 0 < R := norm_pos_iff.mpr hr₁
  have hupper (s : ℝ) (hs : R < s) : ∀ᶠ n in atTop, g n ≤ s := by
    let ε := min (R / 2) ((s - R) / 2)
    have hε : 0 < ε := lt_min (by positivity) (by linarith)
    have hεr : ε < R := (min_le_left _ _).trans_lt (by linarith)
    have hq : R + ε < s := by
      have := min_le_right (R / 2) ((s - R) / 2)
      linarith
    obtain ⟨_, _, C, _, hC⟩ := eventually_geometric_bounds ha hb hr hx hne hε hεr
    have hs₀ : 0 < s := hR.trans hs
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (R + ε) / s by positivity) ((div_lt_one hs₀).mpr hq)).const_mul (C / ε)
    rw [mul_zero] at hlim
    filter_upwards [hC, hlim.eventually_lt_const (show 0 < (1 : ℝ) by norm_num),
      eventually_gt_atTop 0] with n hn hsmall hn₀
    rw [div_pow] at hsmall
    have hsPow : 0 < s ^ n := pow_pos hs₀ _
    have hbound : ‖x n‖ ≤ s ^ n := by
      calc
        ‖x n‖ ≤ C / ε * (R + ε) ^ n := by
          have h₁ := (le_max_left (ε * ‖x n‖) ‖x (n + 1) - r₁ * x n‖).trans hn.2
          rw [div_mul_eq_mul_div, le_div_iff₀ hε, mul_comm ‖x n‖]
          exact h₁
        _ ≤ s ^ n := by
          apply le_of_lt
          rw [← mul_div_assoc, div_lt_one hsPow] at hsmall
          exact hsmall
    exact (Real.rpow_le_rpow (norm_nonneg _) hbound (by positivity)).trans_eq
      (Real.pow_rpow_inv_natCast hs₀.le hn₀.ne')
  have hbounded : IsBoundedUnder (· ≤ ·) atTop g :=
    ⟨R + 1, hupper _ (lt_add_one R)⟩
  have hco : IsCoboundedUnder (· ≤ ·) atTop g :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun n => Real.rpow_nonneg (norm_nonneg (x n)) _
  change limsup g atTop = R
  apply le_antisymm
  · rw [← forall_gt_iff_le]
    intro s hs
    obtain ⟨q, hq, hqs⟩ := exists_between hs
    exact (limsup_le_of_le hco (hupper q hq)).trans_lt hqs
  · apply le_limsup_of_le hbounded
    intro b hb'
    change ∀ᶠ n in atTop, g n ≤ b at hb'
    by_contra! hbr
    let s := max b (R / 2)
    have hs : 0 < s := (by positivity : 0 < R / 2).trans_le (le_max_right _ _)
    have hsR : s < R := max_lt hbr (by linarith)
    let ε := (R - s) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hsp : s < R - ε := by dsimp [ε]; linarith
    have hεr : ε < R := by linarith
    obtain ⟨c, hc, _, _, hgeom⟩ := eventually_geometric_bounds ha hb hr hx hne hε hεr
    have hn' : ∀ᶠ n in atTop, ‖x n‖ ≤ s ^ n := by
      filter_upwards [hb', eventually_gt_atTop 0] with n hn hn₀
      have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity)
        (inv_pos.mpr hnR)).mp
      rw [Real.pow_rpow_inv_natCast hs.le hn₀.ne']
      exact hn.trans (le_max_left _ _)
    let D := max ε (s + R)
    have hcontr : ∀ᶠ n in atTop, c ≤ D * (s / (R - ε)) ^ n := by
      filter_upwards [hgeom, hn', (tendsto_add_atTop_nat 1).eventually hn'] with n hg hn hsuc
      have hu : weightedNorm ε r₁ (x n) (x (n + 1)) ≤ D * s ^ n := by
        apply max_le
        · exact (mul_le_mul_of_nonneg_left hn hε.le).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · calc ‖x (n + 1) - r₁ * x n‖ ≤ ‖x (n + 1)‖ + R * ‖x n‖ := by
                simpa only [norm_mul] using norm_sub_le (x (n + 1)) (r₁ * x n)
            _ ≤ s ^ (n + 1) + R * s ^ n :=
              add_le_add hsuc (mul_le_mul_of_nonneg_left hn hR.le)
            _ ≤ D * s ^ n := by
              rw [pow_succ', ← add_mul]
              exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos (by linarith : 0 < R - ε) _)]
      exact hg.1.trans hu
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ s / (R - ε) by positivity) ((div_lt_one (by linarith)).mpr hsp)).const_mul D
    rw [mul_zero] at ht
    obtain ⟨n, hn, hn''⟩ := (hcontr.and (ht.eventually_lt_const hc)).exists
    exact (not_lt_of_ge hn) hn''

/-- Uniform bounds for the two characteristic components of a recurrence step. -/
private theorem eventually_characteristic_component_bounds {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜}
    (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in atTop, ∀ x y z : 𝕜, z + a p * y + b p * x = 0 →
      ‖z - ρ₂ * y‖ ≤ ‖ρ₁‖ * ‖y - ρ₂ * x‖ + δ * (‖y - ρ₂ * x‖ + ‖y - ρ₁ * x‖) ∧
      ‖ρ₂‖ * ‖y - ρ₁ * x‖ - δ * (‖y - ρ₂ * x‖ + ‖y - ρ₁ * x‖) ≤ ‖z - ρ₁ * y‖ := by
  have hd : ρ₂ - ρ₁ ≠ 0 := fun e => hρ.ne (congrArg norm (sub_eq_zero.mp e).symm)
  let D := ‖ρ₂ - ρ₁‖
  have hD : 0 < D := norm_pos_iff.mpr hd
  have hρ₂ : 0 < ‖ρ₂‖ := (norm_nonneg _).trans_lt hρ
  have ha' := (Metric.tendsto_nhds.mp ha) (δ * D / (2 * ‖ρ₂‖)) (by positivity)
  have hb' := (Metric.tendsto_nhds.mp hb) (δ * D / 2) (by positivity)
  filter_upwards [ha', hb'] with p hap hbp
  intro x y z hrec
  rw [dist_eq_norm, sub_neg_eq_add] at hap
  rw [dist_eq_norm] at hbp
  let u := y - ρ₂ * x
  let v := y - ρ₁ * x
  let E := (a p + (ρ₁ + ρ₂)) * y + (b p - ρ₁ * ρ₂) * x
  have ex : (ρ₂ - ρ₁) * x = v - u := by dsimp only [v, u]; ring
  have ey : (ρ₂ - ρ₁) * y = ρ₂ * v - ρ₁ * u := by dsimp only [v, u]; ring
  have nx : ‖x‖ ≤ (‖u‖ + ‖v‖) / D := by
    rw [le_div_iff₀ hD, mul_comm, ← norm_mul, ex]
    exact (norm_sub_le _ _).trans (by linarith)
  have ny : ‖y‖ ≤ ‖ρ₂‖ * (‖u‖ + ‖v‖) / D := by
    rw [le_div_iff₀ hD, mul_comm, ← norm_mul, ey]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hE : ‖E‖ ≤ δ * (‖u‖ + ‖v‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    have h₁ := mul_le_mul hap.le ny (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul hbp.le nx (norm_nonneg _) (by positivity)
    have h₁' :
        δ * D / (2 * ‖ρ₂‖) * (‖ρ₂‖ * (‖u‖ + ‖v‖) / D) = δ * (‖u‖ + ‖v‖) / 2 := by
      field_simp
    have h₂' : δ * D / 2 * ((‖u‖ + ‖v‖) / D) = δ * (‖u‖ + ‖v‖) / 2 := by
      field_simp
    linarith
  have h₁ : z - ρ₂ * y = ρ₁ * u - E := by
    dsimp only [u, E]
    linear_combination hrec
  have h₂ : z - ρ₁ * y = ρ₂ * v - E := by
    dsimp only [v, E]
    linear_combination hrec
  change ‖z - ρ₂ * y‖ ≤ ‖ρ₁‖ * ‖u‖ + δ * (‖u‖ + ‖v‖) ∧
    ‖ρ₂‖ * ‖v‖ - δ * (‖u‖ + ‖v‖) ≤ ‖z - ρ₁ * y‖
  rw [h₁, h₂]
  constructor
  · exact (norm_sub_le _ _).trans (by rw [norm_mul]; linarith)
  · have h := norm_sub_norm_le (ρ₂ * v) E
    rw [norm_mul] at h
    linarith

/-- In the cone `u < v` of `norm_ratio_dichotomy_of_component_bounds`, the ratio `u / v`
tends to zero. -/
private theorem tendsto_div_of_component_bounds_of_lt {u v : ℕ → ℝ} {r s : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (hr : 0 ≤ r) (hrs : r < s)
    (hpert : ∀ δ > 0, ∀ᶠ n in atTop,
      u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1))
    (hcone' : ∀ᶠ k in atTop, u k < v k) : Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := min (ε / 2) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηε : η < ε := (min_le_left _ _).trans_lt (by linarith)
  let δ := (s - r) * η / 8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ = (s - r) / 8 * η := by dsimp only [δ]; ring
  have hg : r + (s - r) / 4 < s - 2 * δ := by
    rw [hδ']
    nlinarith [mul_le_mul_of_nonneg_left hη₁ (show 0 ≤ (s - r) / 8 by positivity)]
  have hsg : 0 < s - 2 * δ := by linarith
  let q := (r + (s - r) / 4) / (s - 2 * δ)
  have hq : 0 ≤ q := div_nonneg (by positivity) hsg.le
  have hq₁ : q < 1 := (div_lt_one hsg).mpr hg
  let w : ℕ → ℝ := fun k => u k / v k
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg (hu k) (hv k)
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hcone'.and (hpert δ hδ))
  have hstep (k : ℕ) (hk : P ≤ k) : w (k + 1) ≤ q * max (w k) η := by
    obtain ⟨hk', hu', hv'⟩ := hP k hk
    have hvpos : 0 < v k := (hu k).trans_lt hk'
    have hvnext : 0 < v (k + 1) := (hu _).trans_lt (hP _ (by omega)).1
    let M := max (w k) η
    have hM : 0 ≤ M := hη.le.trans (le_max_right _ _)
    have huM : u k ≤ M * v k := (div_le_iff₀ hvpos).mp (le_max_left _ _)
    have hδv : δ * v k ≤ (s - r) / 8 * (M * v k) := by
      rw [hδ', mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hv k)) (by positivity)
    have hsmall : u (k + 1) ≤ (r + (s - r) / 4) * (M * v k) := by
      have h₁ := mul_le_mul_of_nonneg_left huM hr
      have h₂ := mul_le_mul_of_nonneg_left hk'.le hδ.le
      nlinarith
    have hlarge : (s - 2 * δ) * v k ≤ v (k + 1) := by
      have h := mul_le_mul_of_nonneg_left hk'.le hδ.le
      nlinarith
    apply (div_le_iff₀ hvnext).mpr
    calc
      u (k + 1) ≤ (r + (s - r) / 4) * (M * v k) := hsmall
      _ = q * M * ((s - 2 * δ) * v k) := by dsimp only [q]; field_simp
      _ ≤ q * M * v (k + 1) := mul_le_mul_of_nonneg_left hlarge (mul_nonneg hq hM)
  have hiterate (k : ℕ) : w (P + k) ≤ max (q ^ k * w P) η := by
    induction k with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using le_max_left (w P) η
    | succ k ih =>
      have hmax := max_le_max_right η ih
      rw [max_assoc, max_self] at hmax
      calc
        w (P + (k + 1)) ≤ q * max (w (P + k)) η := hstep (P + k) (Nat.le_add_right P k)
        _ ≤ q * max (q ^ k * w P) η := mul_le_mul_of_nonneg_left hmax hq
        _ ≤ max (q ^ (k + 1) * w P) η := by
          rw [mul_max_of_nonneg _ _ hq, pow_succ]
          have hηq : q * η ≤ η := mul_le_of_le_one_left hη.le hq₁.le
          have heq : q * (q ^ k * w P) = q ^ k * q * w P := by ring
          rw [heq]
          exact max_le_max_left _ hηq
  have hlim : Tendsto (fun k : ℕ => q ^ k * w P) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).mul_const (w P)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨P + K, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = P + j := ⟨k - P, by omega⟩
  change dist (w (P + j)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw _)]
  exact (hiterate j).trans_lt (max_lt (hK j (by omega)) hηε)

/-- In the cone `v < u` of `norm_ratio_dichotomy_of_component_bounds`, the ratio `v / u`
tends to zero. -/
private theorem tendsto_div_of_component_bounds_of_gt {u v : ℕ → ℝ} {r s : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (hr : 0 ≤ r) (hrs : r < s)
    (hpert : ∀ δ > 0, ∀ᶠ n in atTop,
      u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1))
    (hcone' : ∀ᶠ k in atTop, v k < u k) : Tendsto (fun n => v n / u n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η := min ε 1
  have hη : 0 < η := lt_min hε one_pos
  have hη₁ : η ≤ 1 := min_le_right _ _
  let δ := (s - r) * η / 8
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ' : δ = (s - r) / 8 * η := by dsimp only [δ]; ring
  let G := s - (s - r) / 4
  let H := r + 2 * δ
  have hH : 0 < H := by dsimp only [H]; positivity
  have hGH : H < G := by
    dsimp only [G, H]
    rw [hδ']
    nlinarith [mul_le_mul_of_nonneg_left hη₁ (show 0 ≤ (s - r) / 8 by positivity)]
  let q := G / H
  have hq : 1 < q := (one_lt_div hH).mpr hGH
  obtain ⟨P, hP⟩ := eventually_atTop.mp (hcone'.and (hpert δ hδ))
  let w : ℕ → ℝ := fun k => v k / u k
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg (hv k) (hu k)
  have hstep (k : ℕ) (hk : P ≤ k) (hηk : η ≤ w k) : q * w k ≤ w (k + 1) := by
    obtain ⟨hk', hu', hv'⟩ := hP k hk
    have hupos : 0 < u k := (hv k).trans_lt hk'
    have hunext : 0 < u (k + 1) := (hv _).trans_lt (hP _ (by omega)).1
    have hηu : η * u k ≤ v k := (le_div_iff₀ hupos).mp hηk
    have hδu : δ * u k ≤ (s - r) / 8 * v k := by
      rw [hδ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hηu (by positivity)
    have hlarge : G * v k ≤ v (k + 1) := by
      have h := mul_le_mul_of_nonneg_left hk'.le hδ.le
      dsimp only [G]
      nlinarith
    have hsmall : u (k + 1) ≤ H * u k := by
      have h := mul_le_mul_of_nonneg_left hk'.le hδ.le
      dsimp only [H]
      nlinarith
    have hnonneg : 0 ≤ q * w k := mul_nonneg (zero_le_one.trans hq.le) (hw k)
    apply (le_div_iff₀ hunext).mpr
    calc
      q * w k * u (k + 1) ≤ q * w k * (H * u k) :=
        mul_le_mul_of_nonneg_left hsmall hnonneg
      _ = G * v k := by dsimp only [q, w]; field_simp
      _ ≤ v (k + 1) := hlarge
  refine ⟨P, fun k hk => ?_⟩
  change dist (w k) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw _)]
  by_contra! hh
  have hw₀ : η ≤ w k := (min_le_left _ _).trans hh
  have hiterate (j : ℕ) : q ^ j * η ≤ w (k + j) := by
    induction j with
    | zero => simpa only [Nat.add_zero, pow_zero, one_mul] using hw₀
    | succ j ih =>
      have hηj : η ≤ w (k + j) :=
        (le_mul_of_one_le_left hη.le (one_le_pow₀ hq.le)).trans ih
      rw [pow_succ, mul_comm (q ^ j) q, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hq.le)).trans
        (hstep _ (by omega) hηj)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / η) hq
  have hηj : 1 < q ^ j * η := (div_lt_iff₀ hη).mp hj
  have hwj : w (k + j) < 1 :=
    (div_lt_one ((hv _).trans_lt (hP _ (by omega)).1)).mpr (hP _ (by omega)).1
  exact (hηj.trans_le (hiterate j)).not_gt hwj

/-- A solution with a gap in the component growth rates eventually has one component strictly
dominating the other, with the ratio of the smaller component tending to zero. -/
private theorem norm_ratio_dichotomy_of_component_bounds {u v : ℕ → ℝ} {r s : ℝ}
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    (hr : 0 ≤ r) (hrs : r < s) (hnz : ∀ᶠ n in atTop, 0 < u n + v n)
    (hpert : ∀ δ > 0, ∀ᶠ n in atTop,
      u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) :
    ((∀ᶠ n in atTop, u n < v n) ∧ Tendsto (fun n => u n / v n) atTop (𝓝 0)) ∨
      ((∀ᶠ n in atTop, v n < u n) ∧ Tendsto (fun n => v n / u n) atTop (𝓝 0)) := by
  let δ₀ := (s - r) / 8
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnz.and (hpert δ₀ hδ₀))
  have hclosed (n : ℕ) (hn : N ≤ n) (hn' : u n ≤ v n) : u (n + 1) < v (n + 1) := by
    obtain ⟨hpos, h₁, h₂⟩ := hN n hn
    have hv' : 0 < v n := by linarith
    have hgap : r + 2 * δ₀ < s - 2 * δ₀ := by dsimp only [δ₀]; linarith
    have hsmall : u (n + 1) ≤ (r + 2 * δ₀) * v n := by
      calc
        _ ≤ r * v n + δ₀ * (v n + v n) := h₁.trans
          (add_le_add (mul_le_mul_of_nonneg_left hn' hr)
            (mul_le_mul_of_nonneg_left (add_le_add_left hn' _) hδ₀.le))
        _ = _ := by ring
    have hlarge : (s - 2 * δ₀) * v n ≤ v (n + 1) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_left hn' (v n)) hδ₀.le
      linarith
    exact hsmall.trans_lt ((mul_lt_mul_of_pos_right hgap hv').trans_le hlarge)
  by_cases hcone : ∃ n, N ≤ n ∧ u n ≤ v n
  · obtain ⟨n, hn, hun⟩ := hcone
    have hcone' : ∀ᶠ k in atTop, u k < v k := by
      refine eventually_atTop.mpr ⟨n + 1, ?_⟩
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hclosed n hn hun
      | succ k hk ih => exact hclosed k (by omega) ih.le
    exact Or.inl ⟨hcone', tendsto_div_of_component_bounds_of_lt hu hv hr hrs hpert hcone'⟩
  · have hcone' : ∀ᶠ k in atTop, v k < u k := eventually_atTop.mpr
      ⟨N, fun k hk => not_le.mp (fun h => hcone ⟨k, hk, h⟩)⟩
    exact Or.inr ⟨hcone', tendsto_div_of_component_bounds_of_gt hu hv hr hrs hpert hcone'⟩

/-- For distinct characteristic root moduli, the ratio of a solution that does not
vanish eventually tends to one of the two roots. The terms are eventually nonzero. -/
theorem exists_ratio_limit_of_recurrence {𝕜 : Type*} [NormedField 𝕜]
    {x a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜} (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂)))
    (hrec : ∀ᶠ p in atTop, x (p + 2) + a p * x (p + 1) + b p * x p = 0)
    (hne : ∃ᶠ p in atTop, x p ≠ 0) :
    (∀ᶠ p in atTop, x p ≠ 0) ∧
      ∃ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) ∧ Tendsto (fun p => x (p + 1) / x p) atTop (𝓝 ρ) := by
  have hd : ρ₂ - ρ₁ ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hρ; exact lt_irrefl _ hρ
  let y : ℕ → 𝕜 := fun p => x (p + 1) - ρ₂ * x p
  let z : ℕ → 𝕜 := fun p => x (p + 1) - ρ₁ * x p
  have ex0 (p : ℕ) : (ρ₂ - ρ₁) * x p = z p - y p := by simp only [y, z]; ring
  have ex1 (p : ℕ) : (ρ₂ - ρ₁) * x (p + 1) = ρ₂ * z p - ρ₁ * y p := by
    simp only [y, z]
    ring
  have hδ (δ : ℝ) (hδpos : 0 < δ) : ∀ᶠ p in atTop,
      ‖y (p + 1)‖ ≤ ‖ρ₁‖ * ‖y p‖ + δ * (‖y p‖ + ‖z p‖) ∧
      ‖ρ₂‖ * ‖z p‖ - δ * (‖y p‖ + ‖z p‖) ≤ ‖z (p + 1)‖ := by
    filter_upwards [eventually_characteristic_component_bounds hρ ha hb hδpos, hrec]
      with p hbound hstep
    exact hbound _ _ _ hstep
  have hpos : ∀ᶠ p in atTop, 0 < ‖y p‖ + ‖z p‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hrec
    refine eventually_atTop.mpr ⟨N, fun p hp => ?_⟩
    by_contra! hnonpos
    have hy₀ : y p = 0 := norm_eq_zero.mp (le_antisymm
      (by linarith [norm_nonneg (z p)]) (norm_nonneg _))
    have hz₀ : z p = 0 := norm_eq_zero.mp (le_antisymm
      (by linarith [norm_nonneg (y p)]) (norm_nonneg _))
    have hx₀ : x p = 0 := (mul_eq_zero.mp (by simp [ex0, hy₀, hz₀])).resolve_left hd
    have hx₁ : x (p + 1) = 0 := (mul_eq_zero.mp (by simp [ex1, hy₀, hz₀])).resolve_left hd
    have hzero (k : ℕ) : x (p + k) = 0 := by
      induction k using Nat.twoStepInduction with
      | zero => simpa only [Nat.add_zero] using hx₀
      | one => exact hx₁
      | more k hk hk' =>
        have he := hN (p + k) (by omega)
        simp only [← Nat.add_assoc] at hk' ⊢
        rw [hk, hk', mul_zero, mul_zero, add_zero, add_zero] at he
        exact he
    obtain ⟨l, hl, hl'⟩ := frequently_atTop.mp hne p
    exact hl' (by simpa only [Nat.add_sub_of_le hl] using hzero (l - p))
  have hnonzero {p : ℕ} (hp : ‖y p‖ ≠ ‖z p‖) : x p ≠ 0 := by
    intro hx
    apply hp
    simp only [y, z, hx, mul_zero, sub_zero]
  rcases norm_ratio_dichotomy_of_component_bounds (u := fun p => ‖y p‖) (v := fun p => ‖z p‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (norm_nonneg _)
    hρ hpos hδ with
    ⟨hlt, hlim⟩ | ⟨hlt, hlim⟩
  · refine ⟨hlt.mono (fun _ h => hnonzero h.ne), ρ₂, Or.inr rfl, ?_⟩
    have hw : Tendsto (fun p => y p / z p) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_div] using hlim
    have hcont : ContinuousAt (fun w : 𝕜 => (ρ₂ - ρ₁ * w) / (1 - w)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hlim' := hcont.tendsto.comp hw
    simp only [mul_zero, sub_zero, div_one] at hlim'
    apply hlim'.congr'
    filter_upwards [hlt] with p hp
    have hz' : z p ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hp)
    simp only [Function.comp_apply]
    rw [← mul_div_mul_left (x (p + 1)) (x p) hd, ex1 p, ex0 p]
    rw [show ρ₂ - ρ₁ * (y p / z p) = (ρ₂ * z p - ρ₁ * y p) / z p by field_simp,
      show 1 - y p / z p = (z p - y p) / z p by field_simp, div_div_div_cancel_right₀ hz']
  · refine ⟨hlt.mono (fun _ h => hnonzero h.ne.symm), ρ₁, Or.inl rfl, ?_⟩
    have hw : Tendsto (fun p => z p / y p) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_div] using hlim
    have hcont : ContinuousAt (fun w : 𝕜 => (ρ₂ * w - ρ₁) / (w - 1)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hlim' := hcont.tendsto.comp hw
    simp only [mul_zero, zero_sub, neg_div_neg_eq, div_one] at hlim'
    apply hlim'.congr'
    filter_upwards [hlt] with p hp
    have hy' : y p ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hp)
    simp only [Function.comp_apply]
    rw [← mul_div_mul_left (x (p + 1)) (x p) hd, ex1 p, ex0 p]
    rw [show ρ₂ * (z p / y p) - ρ₁ = (ρ₂ * z p - ρ₁ * y p) / y p by field_simp,
      show z p / y p - 1 = (z p - y p) / y p by field_simp, div_div_div_cancel_right₀ hy']

/-- The cone in which the larger-root component dominates is strictly invariant once
the coefficients are sufficiently close to their limits. -/
private theorem eventually_recurrence_dominance_invariant {𝕜 : Type*} [NormedField 𝕜]
    {a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜}
    (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂))) :
    ∀ᶠ p in atTop, ∀ x y z : 𝕜, z + a p * y + b p * x = 0 →
      (x ≠ 0 ∨ y ≠ 0) → ‖y - ρ₂ * x‖ ≤ ‖y - ρ₁ * x‖ →
        ‖z - ρ₂ * y‖ < ‖z - ρ₁ * y‖ := by
  let δ := (‖ρ₂‖ - ‖ρ₁‖) / 8
  have hδ : 0 < δ := div_pos (sub_pos.mpr hρ) (by norm_num)
  filter_upwards [eventually_characteristic_component_bounds hρ ha hb hδ] with p hp
  intro x y z hrec hxy hnorm
  obtain ⟨h₁, h₂⟩ := hp x y z hrec
  let v := ‖y - ρ₁ * x‖
  have hv : 0 < v := by
    by_contra! hv
    have hsmall := norm_eq_zero.mp (le_antisymm (hnorm.trans hv) (norm_nonneg _))
    have hlarge := norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))
    have hx : x = 0 := by
      have he : (ρ₂ - ρ₁) * x = 0 := by linear_combination hlarge - hsmall
      exact (mul_eq_zero.mp he).resolve_left fun e => hρ.ne (congrArg norm (sub_eq_zero.mp e).symm)
    simp [hx, show y = 0 by simpa only [hx, mul_zero, sub_zero] using hsmall] at hxy
  have hgap : ‖ρ₁‖ + 2 * δ < ‖ρ₂‖ - 2 * δ := by dsimp only [δ]; linarith
  have hmul := mul_lt_mul_of_pos_right hgap hv
  have hsmall := mul_le_mul_of_nonneg_left hnorm (norm_nonneg ρ₁)
  have hboth := mul_le_mul_of_nonneg_left hnorm hδ.le
  dsimp only [v] at hmul
  linarith

/-- The invertible state update for a linear recurrence with nonzero last coefficient. -/
private def recurrenceStepLinearEquiv {𝕜 : Type*} [Field 𝕜] (a b : 𝕜) (hb : b ≠ 0) :
    (𝕜 × 𝕜) ≃ₗ[𝕜] (𝕜 × 𝕜) where
  toFun v := (v.2, -(a * v.2) - b * v.1)
  invFun v := (-(v.2 + a * v.1) / b, v.1)
  left_inv v := by
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · rfl
  right_inv v := by
    apply Prod.ext
    · rfl
    · dsimp
      field_simp
      ring
  map_add' v w := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · dsimp
      ring

/-- The state after a given number of recurrence steps as a linear equivalence. -/
private def recurrenceStateLinearEquiv {𝕜 : Type*} [Field 𝕜] (a b : ℕ → 𝕜) (hb : ∀ n, b n ≠ 0) :
    ℕ → (𝕜 × 𝕜) ≃ₗ[𝕜] (𝕜 × 𝕜)
  | 0 => LinearEquiv.refl 𝕜 _
  | n + 1 => (recurrenceStateLinearEquiv a b hb n).trans
      (recurrenceStepLinearEquiv (a n) (b n) (hb n))

/-- A nonzero state admits a scalar multiple of norm one. -/
private theorem exists_smul_norm_eq_one_of_prod_ne_zero {𝕜 : Type*} [NormedField 𝕜]
    {w : 𝕜 × 𝕜} (hw : w ≠ 0) :
    ∃ c : 𝕜, c ≠ 0 ∧ ‖c • w‖ = 1 := by
  rw [← norm_ne_zero_iff] at hw
  by_cases h : ‖w.2‖ ≤ ‖w.1‖
  · have h₁ : ‖w.1‖ ≠ 0 := by simpa only [Prod.norm_def, max_eq_left h] using hw
    exact ⟨w.1⁻¹, inv_ne_zero (norm_ne_zero_iff.mp h₁), by
      rw [norm_smul, norm_inv, Prod.norm_def, max_eq_left h, inv_mul_cancel₀ h₁]⟩
  · have h' := le_of_not_ge h
    have h₂ : ‖w.2‖ ≠ 0 := by simpa only [Prod.norm_def, max_eq_right h'] using hw
    exact ⟨w.2⁻¹, inv_ne_zero (norm_ne_zero_iff.mp h₂), by
      rw [norm_smul, norm_inv, Prod.norm_def, max_eq_right h', inv_mul_cancel₀ h₂]⟩

/-- For a recurrence on a locally compact normed field, there exist solutions in both
dominance regimes. The smaller-root solution is obtained using compactness of the unit sphere. -/
private theorem exists_recurrence_solutions_in_both_cones {𝕜 : Type*}
    [NormedField 𝕜] [ProperSpace 𝕜]
    {a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜} (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂)))
    (hb₀ : ∀ n, b n ≠ 0) :
    ∃ m d : ℕ → 𝕜,
      (∀ p, m (p + 2) + a p * m (p + 1) + b p * m p = 0) ∧
      (∀ p, d (p + 2) + a p * d (p + 1) + b p * d p = 0) ∧
      (∀ n, m n ≠ 0 ∨ m (n + 1) ≠ 0) ∧ (∀ n, d n ≠ 0 ∨ d (n + 1) ≠ 0) ∧
      (∀ᶠ n in atTop, ‖m (n + 1) - ρ₁ * m n‖ ≤ ‖m (n + 1) - ρ₂ * m n‖) ∧
      ∀ᶠ n in atTop, ‖d (n + 1) - ρ₂ * d n‖ < ‖d (n + 1) - ρ₁ * d n‖ := by
  let S (n : ℕ) := recurrenceStateLinearEquiv a b hb₀ n
  let x (w : 𝕜 × 𝕜) (n : ℕ) := (S n w).1
  have hx_succ (w : 𝕜 × 𝕜) (n : ℕ) : x w (n + 1) = (S n w).2 := rfl
  have hrec (w : 𝕜 × 𝕜) (n : ℕ) :
      x w (n + 2) + a n * x w (n + 1) + b n * x w n = 0 := by
    rw [hx_succ w (n + 1), hx_succ w n]
    change (-(a n * (S n w).2) - b n * (S n w).1) +
      a n * (S n w).2 + b n * (S n w).1 = 0
    ring
  have hnonzero {w : 𝕜 × 𝕜} (hw : w ≠ 0) (n : ℕ) :
      x w n ≠ 0 ∨ x w (n + 1) ≠ 0 := by
    by_contra! h
    apply hw
    apply (S n).injective
    rw [map_zero]
    apply Prod.ext h.1
    change (S n w).2 = 0
    rw [← hx_succ]
    exact h.2
  let u (w : 𝕜 × 𝕜) (n : ℕ) := ‖x w (n + 1) - ρ₂ * x w n‖
  let v (w : 𝕜 × 𝕜) (n : ℕ) := ‖x w (n + 1) - ρ₁ * x w n‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_recurrence_dominance_invariant hρ ha hb)
  have hclosed {w : 𝕜 × 𝕜} (hw : w ≠ 0) {n : ℕ} (hn : N ≤ n) (h : u w n ≤ v w n) :
      u w (n + 1) < v w (n + 1) :=
    hN n hn _ _ _ (hrec w n) (hnonzero hw n) h
  have hdom {w : 𝕜 × 𝕜} (hw : w ≠ 0) {n : ℕ} (hn : N ≤ n) (h : u w n ≤ v w n)
      (k : ℕ) (hk : n + 1 ≤ k) : u w k < v w k := by
    induction k, hk using Nat.le_induction with
    | base => exact hclosed hw hn h
    | succ k hk ih => exact hclosed hw (by omega) ih.le
  have hterm_ne (n : ℕ) (r : 𝕜) : (S n).symm (1, r) ≠ 0 := by
    intro e
    have h := congrArg (S n) e
    rw [LinearEquiv.apply_symm_apply, map_zero] at h
    exact one_ne_zero (congrArg Prod.fst h)
  have hterm_x (n : ℕ) (r : 𝕜) :
      x ((S n).symm (1, r)) n = 1 ∧ x ((S n).symm (1, r)) (n + 1) = r := by
    simp [x, hx_succ]
  let w := (S N).symm (1, ρ₂)
  have hw : w ≠ 0 := hterm_ne _ _
  have hw₀ : u w N ≤ v w N := by
    have hw₁ : x w N = 1 := (hterm_x N ρ₂).1
    have hw₂ : x w (N + 1) = ρ₂ := (hterm_x N ρ₂).2
    simp only [u, hw₁, hw₂, mul_one, sub_self, norm_zero]
    exact norm_nonneg _
  have hscalex (c : 𝕜) (s : 𝕜 × 𝕜) (n : ℕ) : x (c • s) n = c * x s n := by
    simp only [x, map_smul, Prod.smul_fst, smul_eq_mul]
  have hscaleu (c : 𝕜) (s : 𝕜 × 𝕜) (n : ℕ) : u (c • s) n = ‖c‖ * u s n := by
    simp only [u, hscalex]
    rw [show c * x s (n + 1) - ρ₂ * (c * x s n) =
      c * (x s (n + 1) - ρ₂ * x s n) by ring, norm_mul]
  have hscalev (c : 𝕜) (s : 𝕜 × 𝕜) (n : ℕ) : v (c • s) n = ‖c‖ * v s n := by
    simp only [v, hscalex]
    rw [show c * x s (n + 1) - ρ₁ * (c * x s n) =
      c * (x s (n + 1) - ρ₁ * x s n) by ring, norm_mul]
  have hS (n : ℕ) : Continuous (S n) := by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      change Continuous (fun w => ((S n w).2, -(a n * (S n w).2) - b n * (S n w).1))
      fun_prop
  let K (n : ℕ) : Set (𝕜 × 𝕜) :=
    Metric.sphere 0 1 ∩ ⋂ k : Set.Icc N (N + n), {s | v s k ≤ u s k}
  have hK_subset (n : ℕ) : K n ⊆ Metric.sphere 0 1 := Set.inter_subset_left
  have hK_closed (n : ℕ) : IsClosed (K n) := by
    apply Metric.isClosed_sphere.inter (isClosed_iInter fun k => ?_)
    have hx (m : ℕ) : Continuous (fun s => x s m) :=
      (hS m).fst
    exact isClosed_le (by dsimp only [v]; fun_prop) (by dsimp only [u]; fun_prop)
  have hK_nonempty (n : ℕ) : (K n).Nonempty := by
    let s := (S (N + n)).symm (1, ρ₁)
    have hs : s ≠ 0 := hterm_ne _ _
    have hv₀ : v s (N + n) = 0 := by
      have hs₁ : x s (N + n) = 1 := (hterm_x _ ρ₁).1
      have hs₂ : x s (N + n + 1) = ρ₁ := (hterm_x _ ρ₁).2
      simp only [v, hs₁, hs₂, mul_one, sub_self, norm_zero]
    obtain ⟨c, _, hc⟩ := exists_smul_norm_eq_one_of_prod_ne_zero hs
    refine ⟨c • s, mem_sphere_zero_iff_norm.mpr hc, Set.mem_iInter.mpr ?_⟩
    intro k
    have hkn := k.property.2
    have hks : v s k ≤ u s k := by
      obtain he | hl := hkn.eq_or_lt
      · change (k : ℕ) = N + n at he
        rw [he, hv₀]
        exact norm_nonneg _
      · by_contra! hh
        have hbad := hdom hs k.property.1 hh.le (N + n) (by omega)
        rw [hv₀] at hbad
        exact hbad.not_ge (norm_nonneg _)
    exact by
      simp only [Set.mem_ofPred_eq, hscaleu, hscalev]
      exact mul_le_mul_of_nonneg_left hks (norm_nonneg c)
  have hK_anti : Antitone K := by
    intro i j hij s hs
    refine ⟨hs.1, Set.mem_iInter.mpr ?_⟩
    intro k
    exact Set.mem_iInter.mp hs.2
      ⟨k, k.property.1, k.property.2.trans (Nat.add_le_add_left hij N)⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (hK_anti.directed_ge) hK_nonempty
    (fun n => (isCompact_sphere 0 1).of_isClosed_subset (hK_closed n) (hK_subset n))
    hK_closed
  have hs_ne : s ≠ 0 := by
    have hs₁ := mem_sphere_zero_iff_norm.mp (Set.mem_iInter.mp hs 0).1
    exact fun e => by simp [e] at hs₁
  refine ⟨x s, x w, hrec s, hrec w, hnonzero hs_ne, hnonzero hw, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hs' := Set.mem_iInter.mp hs (k - N)
    exact Set.mem_iInter.mp hs'.2 ⟨k, hk, by rw [Nat.add_sub_of_le hk]⟩
  · exact eventually_atTop.mpr ⟨N + 1, fun k hk => hdom hw le_rfl hw₀ k hk⟩

/-- Near a ratio limit, its characteristic component has smaller norm than the
component belonging to any distinct comparison ratio. -/
private theorem eventually_norm_characteristic_component_lt_of_tendsto_ratio {𝕜 : Type*}
    [NormedField 𝕜] {x : ℕ → 𝕜} {r s : 𝕜}
    (hrs : r ≠ s)
    (hnz : ∀ᶠ n in atTop, x n ≠ 0)
    (hlim : Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 r)) :
    ∀ᶠ n in atTop, ‖x (n + 1) - r * x n‖ < ‖x (n + 1) - s * x n‖ := by
  have h := (hlim.sub_const r).norm
  have h' := (hlim.sub_const s).norm
  simp only [sub_self, norm_zero] at h
  have hlt := h.eventually_lt h' (norm_pos_iff.mpr (sub_ne_zero.mpr hrs))
  filter_upwards [hnz, hlt] with n hn horder
  have he (v : 𝕜) : x (n + 1) / x n - v = (x (n + 1) - v * x n) / x n := by
    field_simp
  rw [he r, he s, norm_div, norm_div,
    div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hn)] at horder
  exact horder

/-- A fundamental pair for a second-order recurrence over a proper normed field with
distinct limiting root moduli and nonvanishing last coefficients. -/
theorem exists_fundamental_pair_of_recurrence {𝕜 : Type*} [NormedField 𝕜] [ProperSpace 𝕜]
    {a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜} (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂)))
    (hb₀ : ∀ n, b n ≠ 0) :
    ∃ m d : ℕ → 𝕜,
      (∀ p, m (p + 2) + a p * m (p + 1) + b p * m p = 0) ∧
      (∀ p, d (p + 2) + a p * d (p + 1) + b p * d p = 0) ∧
      m 0 * d 1 - m 1 * d 0 ≠ 0 ∧
      (∀ᶠ n in atTop, m n ≠ 0 ∧ d n ≠ 0) ∧
      Tendsto (fun n => m (n + 1) / m n) atTop (𝓝 ρ₁) ∧
      Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 ρ₂) ∧
      Tendsto (fun n => m n / d n) atTop (𝓝 0) := by
  obtain ⟨m, d, hm, hd, hmnz, hdnz, hmcone, hdcone⟩ :=
    exists_recurrence_solutions_in_both_cones hρ ha hb hb₀
  have hfreq {x : ℕ → 𝕜} (hx : ∀ n, x n ≠ 0 ∨ x (n + 1) ≠ 0) :
      ∃ᶠ n in atTop, x n ≠ 0 := by
    rw [frequently_atTop]
    intro n
    exact (hx n).elim (fun hn => ⟨n, le_rfl, hn⟩) (fun hn => ⟨n + 1, Nat.le_succ _, hn⟩)
  obtain ⟨hm₀, ρ, hmρ, hmlim⟩ := exists_ratio_limit_of_recurrence hρ ha hb
    (Eventually.of_forall hm) (hfreq hmnz)
  obtain ⟨hd₀, σ, hdσ, hdlim⟩ := exists_ratio_limit_of_recurrence hρ ha hb
    (Eventually.of_forall hd) (hfreq hdnz)
  have hne : ρ₁ ≠ ρ₂ := fun e => hρ.ne (congrArg norm e)
  have hm' : Tendsto (fun n => m (n + 1) / m n) atTop (𝓝 ρ₁) := by
    rcases hmρ with rfl | rfl
    · exact hmlim
    · have hcomp := eventually_norm_characteristic_component_lt_of_tendsto_ratio hne.symm hm₀ hmlim
      obtain ⟨n, h₁, h₂⟩ := (hmcone.and hcomp).exists
      exact (h₂.not_ge h₁).elim
  have hd' : Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 ρ₂) := by
    rcases hdσ with rfl | rfl
    · have hcomp := eventually_norm_characteristic_component_lt_of_tendsto_ratio hne hd₀ hdlim
      obtain ⟨n, h₁, h₂⟩ := (hdcone.and hcomp).exists
      exact (h₁.not_ge h₂.le).elim
    · exact hdlim
  have hindep : m 0 * d 1 - m 1 * d 0 ≠ 0 := by
    intro hdet
    have hdet' := sub_eq_zero.mp hdet
    obtain ⟨c, hc₀, hc₁⟩ : ∃ c, d 0 = c * m 0 ∧ d 1 = c * m 1 := by
      by_cases hm₀' : m 0 = 0
      · have hm₁' := (hmnz 0).resolve_left (not_not.mpr hm₀')
        rw [hm₀', zero_mul] at hdet'
        have hd₀' := (mul_eq_zero.mp hdet'.symm).resolve_left hm₁'
        exact ⟨d 1 / m 1, by simp [hm₀', hd₀'], (div_mul_cancel₀ _ hm₁').symm⟩
      · refine ⟨d 0 / m 0, (div_mul_cancel₀ _ hm₀').symm, ?_⟩
        field_simp
        linear_combination hdet'
    have hc : c ≠ 0 := by
      intro h
      rw [h, zero_mul] at hc₀ hc₁
      exact (hdnz 0).elim (fun h => h hc₀) (fun h => h hc₁)
    have he (n : ℕ) : d n = c * m n := by
      induction n using Nat.twoStepInduction with
      | zero => exact hc₀
      | one => exact hc₁
      | more n ih ih' =>
        have he' := hd n
        rw [ih, ih'] at he'
        linear_combination he' - c * hm n
    have hd'' : Tendsto (fun n => d (n + 1) / d n) atTop (𝓝 ρ₁) := by
      exact hm'.congr fun n => by rw [he n, he (n + 1), mul_div_mul_left _ _ hc]
    exact hne (tendsto_nhds_unique hd'' hd')
  refine ⟨m, d, hm, hd, hindep, hm₀.and hd₀, hm', hd', ?_⟩
  have hρ₂ : ρ₂ ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hρ)
  have hrel : Tendsto (fun n => ‖m (n + 1) / d (n + 1)‖ / ‖m n / d n‖)
      atTop (𝓝 (‖ρ₁‖ / ‖ρ₂‖)) := by
    have h := (hm'.div hd' hρ₂).norm
    rw [norm_div] at h
    refine h.congr fun n => ?_
    simp only [Pi.div_apply, ← norm_div]
    rw [div_div_div_comm]
  refine (summable_of_ratio_test_tendsto_lt_one ?_ ?_ hrel).tendsto_atTop_zero
  · exact (div_lt_one (norm_pos_iff.mpr hρ₂)).mpr hρ
  · exact (hm₀.and hd₀).mono fun _ h => div_ne_zero h.1 h.2

/-- **Perron's theorem for bounded solutions.** Let `x` solve
`x_{p+2} + a_p x_{p+1} + b_p x_p = 0` for large `p`, where `a_p → -(ρ₁ + ρ₂)` and
`b_p → ρ₁ρ₂`, the characteristic roots satisfy `‖ρ₁‖ < ‖ρ₂‖` and `1 < ‖ρ₂‖`. If `x` is
bounded and not eventually zero, then `x_{p+1}/x_p → ρ₁`. -/
theorem tendsto_succ_div_of_recurrence_of_bounded {𝕜 : Type*} [NormedField 𝕜]
    {x a b : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜} (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hρ₂ : 1 < ‖ρ₂‖)
    (ha : Tendsto a atTop (𝓝 (-(ρ₁ + ρ₂)))) (hb : Tendsto b atTop (𝓝 (ρ₁ * ρ₂)))
    (hrec : ∀ᶠ p in atTop, x (p + 2) + a p * x (p + 1) + b p * x p = 0)
    {C : ℝ} (hbdd : ∀ p, ‖x p‖ ≤ C) (hne : ∃ᶠ p in atTop, x p ≠ 0) :
    Tendsto (fun p => x (p + 1) / x p) atTop (𝓝 ρ₁) := by
  rcases exists_ratio_limit_of_recurrence hρ ha hb hrec hne with ⟨hnz, ρ, rfl | rfl, ht⟩
  · exact ht
  · exfalso
    obtain ⟨r, hr, hr'⟩ := exists_between hρ₂
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hnz.and (ht.norm.eventually_const_lt hr'))
    have hstep (n : ℕ) (hn : N ≤ n) : r * ‖x n‖ ≤ ‖x (n + 1)‖ := by
      obtain ⟨hnz', h⟩ := hN n hn
      rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr hnz')] at h
      exact h.le
    have hgrow (j : ℕ) : r ^ j * ‖x N‖ ≤ ‖x (N + j)‖ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, mul_comm (r ^ j) r, mul_assoc]
        exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hr.le)).trans
          (hstep (N + j) (Nat.le_add_right N j))
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / ‖x N‖) hr
    exact ((div_lt_iff₀ (norm_pos_iff.mpr (hN N le_rfl).1)).mp hj).not_ge
      ((hgrow j).trans (hbdd _))

/-- **Perron's theorem for bounded solutions**, three-term form: if
`γ_p x_p + β_p x_{p+1} + α_p x_{p+2} = 0` for large `p` with `α_p ≠ 0`, `β_p/α_p → -(ρ₁ + ρ₂)`,
`γ_p/α_p → ρ₁ρ₂`, `‖ρ₁‖ < ‖ρ₂‖`, `1 < ‖ρ₂‖`, and `x` is bounded and not eventually zero, then
`x_{p+1}/x_p → ρ₁`. -/
theorem tendsto_succ_div_of_three_term_recurrence_of_bounded {𝕜 : Type*} [NormedField 𝕜]
    {x α β γ : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜} (hρ : ‖ρ₁‖ < ‖ρ₂‖) (hρ₂ : 1 < ‖ρ₂‖)
    (hα : ∀ᶠ p in atTop, α p ≠ 0)
    (hβ : Tendsto (fun p => β p / α p) atTop (𝓝 (-(ρ₁ + ρ₂))))
    (hγ : Tendsto (fun p => γ p / α p) atTop (𝓝 (ρ₁ * ρ₂)))
    (hrec : ∀ᶠ p in atTop, γ p * x p + β p * x (p + 1) + α p * x (p + 2) = 0)
    {C : ℝ} (hbdd : ∀ p, ‖x p‖ ≤ C) (hne : ∃ᶠ p in atTop, x p ≠ 0) :
    Tendsto (fun p => x (p + 1) / x p) atTop (𝓝 ρ₁) := by
  refine tendsto_succ_div_of_recurrence_of_bounded hρ hρ₂ hβ hγ ?_ hbdd hne
  filter_upwards [hα, hrec] with p hp h
  field_simp
  linear_combination h

section NestedFraction

variable {α β γ : ℕ → ℝ}

/-- The solution with `g₀ = 0`, `g₁ = 1` by forward recursion. -/
private noncomputable def threeTermSecondSolution (α β γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | q + 2 => -(γ (q + 1) * threeTermSecondSolution α β γ q +
      β (q + 1) * threeTermSecondSolution α β γ (q + 1)) / α (q + 1)

private theorem threeTermSecondSolution_rec (hα : ∀ q, α q ≠ 0) (q : ℕ) :
    γ (q + 1) * threeTermSecondSolution α β γ q +
      β (q + 1) * threeTermSecondSolution α β γ (q + 1) +
        α (q + 1) * threeTermSecondSolution α β γ (q + 2) = 0 := by
  rw [threeTermSecondSolution]
  have := hα (q + 1)
  field_simp
  ring

/-- The nested finite continued fraction with zero tail equals `-α_j u_{j+1}/u_j` for a
solution `u` with `u_{N+1} = 0` that does not vanish on `(j, N]`. -/
private theorem nestedFraction_eq_of_solution {R : ℕ → ℕ → ℝ} (hR0 : ∀ q, R q 0 = 0)
    (hRs : ∀ q d, R q (d + 1) = α q * γ (q + 1) / (β (q + 1) - R (q + 1) d))
    (hγ : ∀ q, γ (q + 1) ≠ 0) {u : ℕ → ℝ}
    (hu : ∀ q, γ (q + 1) * u q + β (q + 1) * u (q + 1) + α (q + 1) * u (q + 2) = 0)
    {N : ℕ} (huN : u (N + 1) = 0) :
    ∀ d j, j + d = N → (∀ i, j < i → i ≤ N → u i ≠ 0) → R j d = -α j * u (j + 1) / u j := by
  intro d
  induction d with
  | zero =>
    intro j hj _
    rw [hR0, add_zero] at *
    subst hj
    rw [huN]; simp
  | succ d ih =>
    intro j hj hne
    have h1 := ih (j + 1) (by omega) fun i hi hiN => hne i (by omega) hiN
    have hu1 : u (j + 1) ≠ 0 := hne (j + 1) (by omega) (by omega)
    rw [hRs, h1]
    have hden : β (j + 1) - -α (j + 1) * u (j + 1 + 1) / u (j + 1) =
        -γ (j + 1) * u j / u (j + 1) := by
      field_simp
      linear_combination hu j
    rw [hden, div_div_eq_mul_div]
    by_cases huj : u j = 0
    · simp [huj]
    · have := hγ j
      field_simp


/-- Geometric growth of the normalized Casoratian in `tendsto_nestedFraction_of_minimal`: if
`f_{q+1}/f_q → ρ ∈ (0, 1)` and `W_{q+1}/W_q → 1` with `W` nowhere zero, then on a tail
`σ W_q/(f_q f_{q+1})` is positive (for a sign `σ`) and grows at least like `θ^i` with `θ > 1`. -/
private theorem exists_casoratian_growth {f W : ℕ → ℝ} (hW : ∀ q, W q ≠ 0) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hratio : Tendsto (fun q => f (q + 1) / f q) atTop (𝓝 ρ))
    (hWratio : Tendsto (fun q => W (q + 1) / W q) atTop (𝓝 1)) :
    ∃ Q : ℕ, ∃ σ θ : ℝ, 1 < θ ∧ σ * σ = 1 ∧ (∀ q ≥ Q, f q ≠ 0) ∧
      (∀ q ≥ Q, 0 < σ * (W q / (f q * f (q + 1)))) ∧
      ∀ i, θ ^ i * (σ * (W Q / (f Q * f (Q + 1)))) ≤
        σ * (W (Q + i) / (f (Q + i) * f (Q + i + 1))) := by
  -- eventual properties of `f`
  have hfev : ∀ᶠ q in atTop, f q ≠ 0 := by
    have := hratio.eventually (lt_mem_nhds hρ0)
    filter_upwards [this] with q hq h0
    rw [h0, div_zero] at hq; exact lt_irrefl _ hq
  -- `D q = W q/(f q f (q+1))`
  set D : ℕ → ℝ := fun q => W q / (f q * f (q + 1))
  have hDratio : Tendsto (fun q => D (q + 1) / D q) atTop (𝓝 (1 * (ρ⁻¹ * ρ⁻¹))) := by
    have h1 := (hratio.inv₀ hρ0.ne')
    have h2 := (hratio.comp (tendsto_add_atTop_nat 1)).inv₀ hρ0.ne'
    refine (hWratio.mul (h1.mul h2)).congr' ?_
    filter_upwards [hfev, (tendsto_add_atTop_nat 1).eventually hfev,
      (tendsto_add_atTop_nat 2).eventually hfev] with q h0 h1 h2
    simp only [D, Function.comp_apply] at *
    rw [show q + 1 + 1 = q + 2 by ring]
    have := hW q
    have := hW (q + 1)
    field_simp
  have hθ : 1 < 1 * (ρ⁻¹ * ρ⁻¹) := by
    rw [one_mul, ← mul_inv]
    exact one_lt_inv_iff₀.2 ⟨by positivity, by nlinarith⟩
  set θ := (1 + 1 * (ρ⁻¹ * ρ⁻¹)) / 2 with hθdef
  have hθ1 : 1 < θ := by rw [hθdef]; linarith
  have hDev := hDratio.eventually (lt_mem_nhds (show θ < 1 * (ρ⁻¹ * ρ⁻¹) by
    rw [hθdef]; linarith))
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (hfev.and (hDev.and
    ((tendsto_add_atTop_nat 1).eventually hfev)))
  -- sign of `D`
  have hDne : ∀ q ≥ Q, D q ≠ 0 := fun q hq => by
    simp only [D]
    exact div_ne_zero (hW q) (mul_ne_zero (hQ q hq).1 (hQ q hq).2.2)
  set σ : ℝ := if 0 < D Q then 1 else -1
  have hσD : ∀ q ≥ Q, 0 < σ * D q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      have := hDne Q le_rfl
      simp only [σ]; split_ifs with h
      · linarith
      · have : D Q < 0 := lt_of_le_of_ne (not_lt.1 h) this
        linarith
    | succ q hq ih =>
      have hr := (hQ q hq).2.1
      have hd := hDne q hq
      have : D (q + 1) = D (q + 1) / D q * D q := by field_simp
      rw [this, mul_left_comm]
      exact mul_pos (by linarith) ih
  have hσ2 : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hDgrow : ∀ i, θ ^ i * (σ * D Q) ≤ σ * D (Q + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hr := (hQ (Q + i) (by omega)).2.1
      have hd := hDne (Q + i) (by omega)
      have hpos := hσD (Q + i) (by omega)
      rw [show Q + (i + 1) = Q + i + 1 by ring]
      have : σ * D (Q + i + 1) = D (Q + i + 1) / D (Q + i) * (σ * D (Q + i)) := by
        field_simp
      rw [this, pow_succ]
      nlinarith
  exact ⟨Q, σ, θ, hθ1, hσ2, fun q hq => (hQ q hq).1, hσD, hDgrow⟩

/-- Minimality in `tendsto_nestedFraction_of_minimal`: if on a tail `f ≠ 0` and the increments
`D_q = (f_q g_{q+1} - f_{q+1} g_q)/(f_q f_{q+1})` of `g/f` have sign `σ` and grow geometrically,
then `σ g/f` increases strictly, `f_{N+1}/g_{N+1} → 0`, and `g` is eventually nonzero. -/
private theorem minimal_of_casoratian_growth {f g : ℕ → ℝ} {Q : ℕ} {σ θ : ℝ} (hθ1 : 1 < θ)
    (hσ2 : σ * σ = 1) (hfQ : ∀ q ≥ Q, f q ≠ 0)
    (hσD : ∀ q ≥ Q, 0 < σ * ((f q * g (q + 1) - f (q + 1) * g q) / (f q * f (q + 1))))
    (hDgrow : ∀ i, θ ^ i * (σ * ((f Q * g (Q + 1) - f (Q + 1) * g Q) / (f Q * f (Q + 1)))) ≤
      σ * ((f (Q + i) * g (Q + i + 1) - f (Q + i + 1) * g (Q + i)) /
        (f (Q + i) * f (Q + i + 1)))) :
    (∀ j ≥ Q, ∀ N, j ≤ N → σ * (g j / f j) < σ * (g (N + 1) / f (N + 1))) ∧
      Tendsto (fun N => f (N + 1) / g (N + 1)) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, g (N + 1) ≠ 0 := by
  set D : ℕ → ℝ := fun q => (f q * g (q + 1) - f (q + 1) * g q) / (f q * f (q + 1))
  -- `h q = g q / f q` increases (after the sign `σ`) strictly with increments `σ D q`
  set h : ℕ → ℝ := fun q => g q / f q
  have hstep : ∀ q ≥ Q, h (q + 1) = h q + D q := by
    intro q hq
    have h0 := hfQ q hq
    have h1 := hfQ (q + 1) (by omega)
    simp only [h, D]
    field_simp
    ring
  have hmono : ∀ j ≥ Q, ∀ N, j ≤ N → σ * h j < σ * h (N + 1) := by
    intro j hj N hjN
    induction N, hjN using Nat.le_induction with
    | base =>
      rw [hstep j hj, mul_add]; linarith [hσD j hj]
    | succ N hN ih =>
      rw [hstep (N + 1) (by omega), mul_add]; linarith [hσD (N + 1) (by omega)]
  -- `σ D` grows geometrically, so `σ h → ∞`
  have hh : Tendsto (fun N => σ * h (N + 1)) atTop atTop := by
    have hpow : Tendsto (fun i : ℕ => θ ^ i * (σ * D Q) + σ * h Q) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop_atTop_of_one_lt hθ1).atTop_mul_const (hσD Q le_rfl))
    refine tendsto_atTop_mono' atTop ?_ (hpow.comp (tendsto_sub_atTop_nat Q))
    filter_upwards [eventually_ge_atTop Q] with N hN
    simp only [Function.comp_apply]
    have e := hstep N hN
    have := hDgrow (N - Q)
    rw [show Q + (N - Q) = N by omega] at this
    rcases eq_or_lt_of_le hN with hQN | hQN
    · subst hQN; simp at this ⊢; rw [e, mul_add]; linarith
    · have hm := hmono Q le_rfl (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at hm
      rw [e, mul_add]; linarith
  -- `f (N+1)/g (N+1) → 0`
  have hε : Tendsto (fun N => f (N + 1) / g (N + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hh).const_mul σ
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop Q] with N hN
    simp only [Function.comp_apply, h]
    have hσ0 : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hσ2; exact zero_ne_one hσ2
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hσ0, one_mul, inv_div]
  -- `g` is eventually nonzero
  have hgev : ∀ᶠ N in atTop, g (N + 1) ≠ 0 := by
    filter_upwards [hh.eventually_gt_atTop 0] with N hN h0
    simp only [h, h0, zero_div, mul_zero] at hN
    exact lt_irrefl _ hN
  exact ⟨hmono, hε, hgev⟩

/-- The limit step of `tendsto_nestedFraction_of_minimal`: if `f_{N+1}/g_{N+1} → 0`, `g` is
eventually nonzero and `R_p(N - p)` is eventually the backward quotient
`-α_p u^N_{p+1}/u^N_p` with `u^N_j = f_j g_{N+1} - g_j f_{N+1}`, then
`R_p → -α_p f_{p+1}/f_p`. -/
private theorem tendsto_nestedFraction_of_backward {R : ℕ → ℕ → ℝ} {f g : ℕ → ℝ} {p : ℕ}
    (hfp : f p ≠ 0) (hε : Tendsto (fun N => f (N + 1) / g (N + 1)) atTop (𝓝 0))
    (hgev : ∀ᶠ N in atTop, g (N + 1) ≠ 0)
    (hR : ∀ᶠ N in atTop, R p (N - p) = -α p * (f (p + 1) * g (N + 1) - g (p + 1) * f (N + 1)) /
      (f p * g (N + 1) - g p * f (N + 1))) :
    Tendsto (R p) atTop (𝓝 (-α p * f (p + 1) / f p)) := by
  have hlim : Tendsto (fun N => -α p * (f (p + 1) - g (p + 1) * (f (N + 1) / g (N + 1))) /
      (f p - g p * (f (N + 1) / g (N + 1)))) atTop (𝓝 (-α p * f (p + 1) / f p)) := by
    have h1 : Tendsto (fun N => f (p + 1) - g (p + 1) * (f (N + 1) / g (N + 1))) atTop
        (𝓝 (f (p + 1))) := by simpa using tendsto_const_nhds.sub (hε.const_mul (g (p + 1)))
    have h2 : Tendsto (fun N => f p - g p * (f (N + 1) / g (N + 1))) atTop (𝓝 (f p)) := by
      simpa using tendsto_const_nhds.sub (hε.const_mul (g p))
    have := (h1.const_mul (-α p)).div h2 hfp
    exact this
  have hlim' : Tendsto (fun N => R p (N - p)) atTop (𝓝 (-α p * f (p + 1) / f p)) := by
    refine hlim.congr' ?_
    filter_upwards [hR, hgev] with N hN hg0
    rw [hN]
    rw [← mul_div_mul_right _ _ hg0]
    congr 1
    · field_simp
    · field_simp
  have := hlim'.comp (tendsto_add_atTop_nat p)
  refine this.congr fun d => ?_
  simp

/-- **Pincherle's theorem** for a three-term recurrence
`γ_{q+1} f_q + β_{q+1} f_{q+1} + α_{q+1} f_{q+2} = 0` with `α_q ≠ 0`, `γ_{q+1} ≠ 0` and
`γ_{q+1}/α_{q+1} → 1`: if `f₀ ≠ 0` and `f_{q+1}/f_q → ρ ∈ (0, 1)`, then the truncations
`R_p(d) = α_pγ_{p+1}/(β_{p+1} - α_{p+1}γ_{p+2}/(β_{p+2} - ⋯))` (zero tail) converge to
`-α_p f_{p+1}/f_p` whenever `f_p ≠ 0`. The solution `f` is minimal: the second solution with
`g₀ = 0`, `g₁ = 1` satisfies `f_N/g_N → 0`, because the Casoratian has ratio tending to `1`.
-/
theorem tendsto_nestedFraction_of_minimal {R : ℕ → ℕ → ℝ} (hR0 : ∀ q, R q 0 = 0)
    (hRs : ∀ q d, R q (d + 1) = α q * γ (q + 1) / (β (q + 1) - R (q + 1) d))
    (hα : ∀ q, α q ≠ 0) (hγ : ∀ q, γ (q + 1) ≠ 0) {f : ℕ → ℝ}
    (hf : ∀ q, γ (q + 1) * f q + β (q + 1) * f (q + 1) + α (q + 1) * f (q + 2) = 0)
    (hf0 : f 0 ≠ 0) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun q => f (q + 1) / f q) atTop (𝓝 ρ))
    (hγα : Tendsto (fun q => γ (q + 1) / α (q + 1)) atTop (𝓝 1)) {p : ℕ} (hfp : f p ≠ 0) :
    Tendsto (R p) atTop (𝓝 (-α p * f (p + 1) / f p)) := by
  set g := threeTermSecondSolution α β γ
  have hg := threeTermSecondSolution_rec (β := β) (γ := γ) hα
  -- the Casoratian
  set W : ℕ → ℝ := fun q => f q * g (q + 1) - f (q + 1) * g q
  have hWs : ∀ q, W (q + 1) * α (q + 1) = γ (q + 1) * W q := fun q => by
    simp only [W]
    have e1 := hf q
    have e2 := hg q
    rw [show q + 1 + 1 = q + 2 by ring]
    linear_combination (-(g (q + 1))) * e1 + f (q + 1) * e2
  have hW : ∀ q, W q ≠ 0 := by
    intro q
    induction q with
    | zero => simp [W, g, threeTermSecondSolution, hf0]
    | succ q ih =>
      intro h0
      have := hWs q
      rw [h0, zero_mul] at this
      exact mul_ne_zero (hγ q) ih this.symm
  have hWratio : Tendsto (fun q => W (q + 1) / W q) atTop (𝓝 1) := by
    refine hγα.congr fun q => ?_
    rw [div_eq_div_iff (hα (q + 1)) (hW q)]
    linear_combination (hWs q).symm
  obtain ⟨Q, σ, θ, hθ1, hσ2, hfQ, hσD, hDgrow⟩ :=
    exists_casoratian_growth hW hρ0 hρ1 hratio hWratio
  obtain ⟨hmono, hε, hgev⟩ := minimal_of_casoratian_growth hθ1 hσ2 hfQ hσD hDgrow
  -- the backward solutions `u^N`
  set u : ℕ → ℕ → ℝ := fun N j => f j * g (N + 1) - g j * f (N + 1)
  have hu : ∀ N q, γ (q + 1) * u N q + β (q + 1) * u N (q + 1) + α (q + 1) * u N (q + 2) = 0 :=
    fun N q => by simp only [u]; linear_combination g (N + 1) * hf q - f (N + 1) * hg q
  have huN : ∀ N, u N (N + 1) = 0 := fun N => by simp only [u]; ring
  -- `u^N` does not vanish on `(p, N]` for large `N`
  have hfar : ∀ N, ∀ j, Q ≤ j → j ≤ N → u N j ≠ 0 := by
    intro N j hj hjN
    have hfj := hfQ j hj
    have hfN := hfQ (N + 1) (by omega)
    have hm := hmono j hj N hjN
    have e : u N j = f j * f (N + 1) * (g (N + 1) / f (N + 1) - g j / f j) := by
      simp only [u]; field_simp
    rw [e]
    refine mul_ne_zero (mul_ne_zero hfj hfN) (sub_ne_zero.2 fun h0 => ?_)
    rw [h0] at hm; exact lt_irrefl _ hm
  have hnear : ∀ j ∈ Finset.range Q, ∀ᶠ N in atTop, u N j ≠ 0 := by
    intro j _
    by_cases hfj : f j = 0
    · have hgj : g j ≠ 0 := by
        intro h0; apply hW j; simp only [W, hfj, h0]; ring
      filter_upwards [eventually_ge_atTop Q] with N hN
      simp only [u, hfj, zero_mul, zero_sub, neg_ne_zero]
      exact mul_ne_zero hgj (hfQ (N + 1) (by omega))
    · have hlim : Tendsto (fun N => f j - g j * (f (N + 1) / g (N + 1))) atTop (𝓝 (f j)) := by
        simpa using tendsto_const_nhds.sub (hε.const_mul (g j))
      filter_upwards [hlim.eventually_ne hfj, hgev] with N hN hg0
      intro h0
      apply hN
      simp only [u] at h0
      field_simp
      linear_combination h0
  have hall : ∀ᶠ N in atTop, ∀ i, p < i → i ≤ N → u N i ≠ 0 := by
    filter_upwards [(Filter.eventually_all_finset _).2 hnear] with N hN i _ hiN
    by_cases hi : Q ≤ i
    · exact hfar N i hi hiN
    · exact hN i (Finset.mem_range.2 (by omega))
  -- the nested fraction equals `-α_p u_{p+1}/u_p`
  have hR : ∀ᶠ N in atTop, R p (N - p) = -α p * u N (p + 1) / u N p := by
    filter_upwards [hall, eventually_ge_atTop p] with N hN hpN
    exact nestedFraction_eq_of_solution hR0 hRs hγ (hu N) (huN N) (N - p) p (by omega) hN
  exact tendsto_nestedFraction_of_backward hfp hε hgev hR

end NestedFraction
