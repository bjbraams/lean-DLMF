/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Analyticity of the sinc function

Mathlib's identity `sinc = dslope sin 0` and analytic divided-difference API show that the
removable value of sinc at zero preserves real analyticity and smoothness. On any closed
interval strictly before π, sine has a positive linear lower bound and its inverse-square
potential differs from the inverse-square identity potential by a bounded function.
The totalized origin and empty intervals are included. Factoring a cosine difference through
sinc powers also bounds its normalized ratio uniformly away from the first zero.
-/

public noncomputable section
open Set
namespace Real
/-- The real sinc function is analytic, including at its removable value at zero. -/
lemma analyticAt_sinc (x : ℝ) : AnalyticAt ℝ sinc x := by
  simpa only [sinc_eq_dslope] using (Real.analyticAt_sin (x := x)).dslope 0
/-- The real sinc function is smooth to every order. -/
lemma contDiff_sinc {n : WithTop ℕ∞} : ContDiff ℝ n sinc :=
  contDiff_iff_contDiffAt.mpr fun x => (analyticAt_sinc x).contDiffAt
/-- Sine has a positive linear lower bound on any compact interval before its next zero. -/
theorem exists_pos_mul_le_sin {T : ℝ} (hTπ : T < π) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, c * t ≤ sin t := by
  by_cases hT : 0 ≤ T
  · obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT)
      continuous_sinc.continuousOn
    have hpos : 0 < sinc u := sinc_pos (by rw [abs_of_nonneg hu.1]; exact hu.2.trans_lt hTπ)
    refine ⟨sinc u, hpos, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [sin_zero, mul_zero, le_refl]
    have h : sinc u ≤ sinc t := hmin ht
    rw [sinc_of_ne_zero ht0.ne'] at h
    exact (le_div_iff₀ ht0).mp h
  · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
    exact (hT (ht.1.trans ht.2)).elim
/-- The inverse-square sine potential differs from the inverse-square identity potential by
an absolutely bounded function on every closed interval strictly before π. The totalized
value at zero is included. -/
theorem exists_pos_abs_inv_sin_sq_sub_inv_sq_le {T : ℝ} (hTπ : T < π) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |1 / sin t ^ 2 - 1 / t ^ 2| ≤ C := by
  obtain ⟨c, hc, hsin⟩ := exists_pos_mul_le_sin hTπ
  refine ⟨1 / (3 * c ^ 2), by positivity, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
    positivity
  have hst : 0 < sin t := (mul_pos hc ht0).trans_le (hsin t ht)
  have hsinle : sin t ≤ t := sin_le ht.1
  have hdiff : 0 ≤ t - sin t := sub_nonneg.mpr hsinle
  have hdiffle : t - sin t ≤ t ^ 3 / 6 := by linarith [sin_ge_sub_cube ht.1]
  have hsum : 0 ≤ t + sin t := add_nonneg ht.1 hst.le
  have hsumle : t + sin t ≤ 2 * t := by linarith
  have he : 1 / sin t ^ 2 - 1 / t ^ 2 =
      (t - sin t) * (t + sin t) / (t ^ 2 * sin t ^ 2) := by field_simp; ring
  rw [he, abs_of_nonneg (div_nonneg (mul_nonneg hdiff hsum) (by positivity))]
  calc (t - sin t) * (t + sin t) / (t ^ 2 * sin t ^ 2) ≤
      (t ^ 3 / 6) * (2 * t) / (t ^ 2 * (c * t) ^ 2) := by
        have hsq : (c * t) ^ 2 ≤ sin t ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hsin t ht) 2
        exact div_le_div₀ (by positivity)
          (mul_le_mul hdiffle hsumle hsum (by positivity)) (by positivity)
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg t))
    _ = 1 / (3 * c ^ 2) := by field_simp; ring

/-- The real power `sinc(t)^a`, used where sinc is positive. -/
@[expose] def sincPower (a t : ℝ) : ℝ := Real.sinc t ^ a

/-- The defining formula for the real power of sinc. -/
theorem sincPower_def (a t : ℝ) : sincPower a t = Real.sinc t ^ a := rfl

/-- The sinc-power factor in a cosine difference based at `θ`, with displacement `r`. -/
@[expose] def sincPowerRatio (a θ r : ℝ) : ℝ :=
  sincPower a (θ + r / 2) * sincPower a (r / 2) / sincPower a θ

/-- The defining formula for the sinc-power ratio. -/
theorem sincPowerRatio_def (a θ r : ℝ) : sincPowerRatio a θ r =
    sincPower a (θ + r / 2) * sincPower a (r / 2) / sincPower a θ := rfl

/-- A real power of sinc is positive on `(-π, π)`. -/
theorem sincPower_pos (a : ℝ) {t : ℝ} (ht : |t| < π) : 0 < sincPower a t :=
  Real.rpow_pos_of_pos (Real.sinc_pos ht) _

/-- A real power of sinc is continuously differentiable on the symmetric interval
`[-T,T]`, when `T < π`. -/
theorem contDiffOn_sincPower (a : ℝ) {T : ℝ} (hT : T < π) :
    ContDiffOn ℝ 1 (sincPower a) (Icc (-T) T) :=
  Real.contDiff_sinc.contDiffOn.rpow_const_of_ne fun _ ht =>
    (Real.sinc_pos ((abs_le.mpr ht).trans_lt hT)).ne'

/-- The sinc-power ratio is continuous on an interval where its varying arguments stay in
`[-T,T]`, for `T < π`. -/
theorem continuousOn_sincPowerRatio (a θ : ℝ) {l r T : ℝ} (hT : T < π)
    (h₁ : MapsTo (fun t => θ + t / 2) (Icc l r) (Icc (-T) T))
    (h₂ : MapsTo (fun t => t / 2) (Icc l r) (Icc (-T) T)) :
    ContinuousOn (sincPowerRatio a θ) (Icc l r) := by
  have h := (contDiffOn_sincPower a hT).continuousOn
  exact ((h.comp (by fun_prop) h₁).mul (h.comp (by fun_prop) h₂)).div_const _

/-- The sinc-power ratio differs from one by at most a constant times the displacement, uniformly
when all sinc arguments stay in the symmetric interval `[-T,T]` with `0 ≤ T < π`. -/
theorem exists_abs_sincPowerRatio_sub_one_le (a : ℝ) {T : ℝ} (hT : 0 ≤ T) (hTπ : T < π) :
    ∃ B : ℝ, 0 < B ∧ ∀ {θ r : ℝ}, |θ| ≤ T → |θ + r / 2| ≤ T → |r / 2| ≤ T →
      |sincPowerRatio a θ r - 1| ≤ B * |r| := by
  let F := sincPower a
  let S := Icc (-T) T
  have hC := contDiffOn_sincPower a hTπ
  have hz : (0 : ℝ) ∈ S := ⟨by linarith, hT⟩
  obtain ⟨K, hLip⟩ := hC.exists_lipschitzOnWith one_ne_zero (convex_Icc (-T) T) isCompact_Icc
  obtain ⟨l, hl, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ hC.continuousOn
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hz⟩ hC.continuousOn
  have hp (t : ℝ) (ht : t ∈ S) : 0 < F t := sincPower_pos a ((abs_le.mpr ht).trans_lt hTπ)
  let M := (F q + 1) * (K : ℝ)
  have hM : 0 ≤ M := mul_nonneg (by linarith [hp q hq]) K.coe_nonneg
  have hF0 : F 0 = 1 := by simp [F, sincPower]
  refine ⟨M / F l + 1, add_pos_of_nonneg_of_pos (div_nonneg hM (hp l hl).le) one_pos,
    fun {θ r} hθ hA hB => ?_⟩
  let v := θ + r / 2
  let w := r / 2
  have hθ' : θ ∈ S := abs_le.mp hθ
  have hv : v ∈ S := abs_le.mp hA
  have hw : w ∈ S := abs_le.mp hB
  have hdist : v - θ = w := by unfold v w; ring
  have hvL : |F v - F θ| ≤ (K : ℝ) * |w| := by
    simpa only [Real.dist_eq, hdist] using hLip.dist_le_mul v hv θ hθ'
  have hwL : |F w - 1| ≤ (K : ℝ) * |w| := by
    have hh := hLip.dist_le_mul w hw 0 hz
    change dist (F w) (F 0) ≤ _ at hh
    simpa only [Real.dist_eq, hF0, sub_zero] using hh
  have hFv : |F v| ≤ F q := by rw [abs_of_pos (hp v hv)]; exact hmax hv
  have hnum : |F v * F w - F θ| ≤ M * |r| := by
    calc
      _ = |F v * (F w - 1) + (F v - F θ)| := by congr 1; ring
      _ ≤ |F v| * |F w - 1| + |F v - F θ| := by
        simpa only [abs_mul] using abs_add_le (F v * (F w - 1)) (F v - F θ)
      _ ≤ F q * ((K : ℝ) * |w|) + (K : ℝ) * |w| :=
        add_le_add (mul_le_mul hFv hwL (abs_nonneg _) (hp q hq).le) hvL
      _ = M * |w| := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        unfold w
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [abs_nonneg r]) hM
  change |F v * F w / F θ - 1| ≤ _
  rw [div_sub_one (hp θ hθ').ne', abs_div, abs_of_pos (hp θ hθ')]
  calc
    _ ≤ (M * |r|) / F θ := div_le_div_of_nonneg_right hnum (hp θ hθ').le
    _ ≤ (M * |r|) / F l :=
      div_le_div_of_nonneg_left (mul_nonneg hM (abs_nonneg _)) (hp l hl) (hmin hθ')
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- The sinc-power ratio is nonnegative when its three arguments lie in `[-T,T]` with `T < π`. -/
theorem sincPowerRatio_nonneg (a : ℝ) {θ r T : ℝ} (hT : T < π)
    (hθ : |θ| ≤ T) (h₁ : |θ + r / 2| ≤ T) (h₂ : |r / 2| ≤ T) :
    0 ≤ sincPowerRatio a θ r := div_nonneg
      (mul_nonneg (sincPower_pos a (h₁.trans_lt hT)).le (sincPower_pos a (h₂.trans_lt hT)).le)
      (sincPower_pos a (hθ.trans_lt hT)).le

/-- The real power of an absolute cosine difference factors into a quadratic power times the
sinc-power ratio. The two angles lie in `(0,π)` and have nonzero displacement. -/
theorem abs_cos_sub_cos_rpow_eq (a : ℝ) {θ r : ℝ} (hθ : 0 < θ) (hθπ : θ < π)
    (h₁ : -θ < r) (h₂ : r < π - θ) (hr : r ≠ 0) :
    (|Real.cos θ - Real.cos (θ + r)|) ^ a =
      (Real.sin θ / (2 * θ)) ^ a * ((|r| * (2 * θ + r)) ^ a * sincPowerRatio a θ r) := by
  let p := θ + r / 2
  let q := r / 2
  have hp : 0 < p := by unfold p; linarith
  have hpπ : p < π := by unfold p; linarith
  have hq : q ≠ 0 := div_ne_zero hr two_ne_zero
  have hqπ : |q| < π := by rw [abs_lt]; unfold q; constructor <;> linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hsp := Real.sinc_pos (by rwa [abs_of_pos hp])
  have hsq := Real.sinc_pos hqπ
  have hsθ := Real.sinc_pos (by rwa [abs_of_pos hθ])
  have hcos : Real.cos θ - Real.cos (θ + r) = 2 * Real.sin p * Real.sin q := by
    have h₃ : θ = p - q := by unfold p q; ring
    have h₄ : θ + r = p + q := by unfold p q; ring
    calc
      _ = Real.cos (p - q) - Real.cos (p + q) :=
        congrArg₂ Sub.sub (congrArg Real.cos h₃) (congrArg Real.cos h₄)
      _ = _ := by rw [Real.cos_sub p q, Real.cos_add p q]; ring
  have hsinP : Real.sin p = p * Real.sinc p := by
    rw [Real.sinc_of_ne_zero hp.ne']
    field_simp
  have hsinQ : Real.sin q = q * Real.sinc q := by
    rw [Real.sinc_of_ne_zero hq]
    field_simp
  have hθQ : Real.sin θ = θ * Real.sinc θ := by
    rw [Real.sinc_of_ne_zero hθ.ne']
    field_simp
  have he : |Real.cos θ - Real.cos (θ + r)| =
      (Real.sin θ / (2 * θ)) * ((|r| * (2 * θ + r)) *
        (Real.sinc p * Real.sinc q / Real.sinc θ)) := by
    have habsq : |q| = |r| / 2 := by
      unfold q
      rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    rw [hcos, hsinP, hsinQ, hθQ]
    simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hp, abs_of_pos hsp,
      abs_of_pos hsq, habsq]
    field_simp [hθ.ne', hsθ.ne']
    unfold p
    ring
  have hk : 0 ≤ |r| * (2 * θ + r) := mul_nonneg (abs_nonneg _) (by linarith)
  have hsd := div_nonneg (mul_nonneg hsp.le hsq.le) hsθ.le
  rw [he, Real.mul_rpow (by positivity) (mul_nonneg hk hsd), Real.mul_rpow hk hsd,
    Real.div_rpow (mul_nonneg hsp.le hsq.le) hsθ.le, Real.mul_rpow hsp.le hsq.le]
  rfl
end Real
