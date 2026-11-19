/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Quantitative zeros of a sine with a controlled additive error

Olver, *Asymptotics and Special Functions*, Chapter 6, §8, pp. 211–214,
synopsis O-6.10. The independent variable is the phase coordinate. Thus the
same statements apply to a nonlinear Liouville phase and to `u` times that phase.
The endpoint sign change gives the exact arcsine bracket. Inside that bracket, the
normalized sine derivative is at least `sqrt (1 - eta^2)`, giving uniqueness when the
derivative error is smaller than that bound. Mathlib supplies Jordan's inequality and
the intermediate value and monotonicity theorems. Vanishing value and derivative errors
then give one zero in every sufficiently late half-period cell; the nearest-integer
phase identifies every sufficiently large zero, while Jordan's inequality gives the
vanishing phase displacement.
-/

@[expose] public noncomputable section

open Set Filter Asymptotics
open scoped Topology Real

namespace Real

/-- A continuous sine perturbation has a zero within the exact arcsine phase bracket.
The result includes zero error and the resulting singleton bracket.
Olver, Chapter 6, §8, synopsis O-6.10. -/
theorem exists_zero_sin_add_error {ε : ℝ → ℝ} {η δ : ℝ} (n : ℤ)
    (hη : 0 ≤ η) (hη' : η < 1)
    (hε : ContinuousOn ε (Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)))
    (hbound : ∀ t ∈ Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η),
      |ε t| ≤ η) :
    ∃ t ∈ Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η),
      sin (t + δ) + ε t = 0 ∧ |t - (n * π - δ)| ≤ π * η / 2 := by
  let c : ℝ := (-1) ^ n
  let F := fun t => c * (sin (t + δ) + ε t)
  have hcabs : |c| = 1 := abs_neg_one_zpow n
  have hc : c ≠ 0 := by
    intro hc0
    simp only [hc0, abs_zero, zero_ne_one] at hcabs
  have hc2 : c ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hcabs
    simpa only [sq_abs, one_pow] using h
  have ha : 0 ≤ arcsin η := arcsin_nonneg.mpr hη
  have hab : n * π - δ - arcsin η ≤ n * π - δ + arcsin η := by linarith
  have hE (t : ℝ) (ht : t ∈ Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)) :
      |c * ε t| ≤ η := by rw [abs_mul, hcabs, one_mul]; exact hbound t ht
  have hEL := abs_le.mp (hE _ (left_mem_Icc.mpr hab))
  have hER := abs_le.mp (hE _ (right_mem_Icc.mpr hab))
  have hFL : F (n * π - δ - arcsin η) ≤ 0 := by
    have hs : sin (n * π - δ - arcsin η + δ) = -(c * η) := by
      rw [show (n : ℝ) * π - δ - arcsin η + δ = n * π - arcsin η by ring,
        sin_int_mul_pi_sub, sin_arcsin (by linarith) hη'.le]
    have hval : F (n * π - δ - arcsin η) = -η + c * ε (n * π - δ - arcsin η) := by
      dsimp only [F]
      rw [hs]
      calc
        _ = -(c ^ 2) * η + c * ε (n * π - δ - arcsin η) := by ring
        _ = _ := by rw [hc2]; ring
    rw [hval]
    linarith [hEL.2]
  have hFR : 0 ≤ F (n * π - δ + arcsin η) := by
    have hs : sin (n * π - δ + arcsin η + δ) = c * η := by
      rw [show (n : ℝ) * π - δ + arcsin η + δ = arcsin η + n * π by ring,
        sin_add_int_mul_pi, sin_arcsin (by linarith) hη'.le]
    have hval : F (n * π - δ + arcsin η) = η + c * ε (n * π - δ + arcsin η) := by
      dsimp only [F]
      rw [hs]
      calc
        _ = c ^ 2 * η + c * ε (n * π - δ + arcsin η) := by ring
        _ = _ := by rw [hc2]; ring
    rw [hval]
    linarith [hER.1]
  have hFc : ContinuousOn F (Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)) :=
    continuousOn_const.mul
      ((continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.add hε)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hab hFc ⟨hFL, hFR⟩
  refine ⟨t, ht, (mul_eq_zero.mp hFt).resolve_left hc, ?_⟩
  have hdist : |t - (n * π - δ)| ≤ arcsin η :=
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ : 2 * arcsin η / π ≤ η := by
    simpa only [div_mul_eq_mul_div, sin_arcsin (by linarith : -1 ≤ η) hη'.le] using
      mul_le_sin ha (arcsin_le_pi_div_two η)
  have hJ' := (div_le_iff₀ pi_pos).mp hJ
  exact hdist.trans (by nlinarith)

/-- The phase derivative error less than `1/√2` makes the arcsine-bracket zero unique.
Olver, Chapter 6, §8, synopsis O-6.10. -/
theorem existsUnique_zero_sin_add_error {ε : ℝ → ℝ} {η δ : ℝ} (n : ℤ)
    (hη : 0 ≤ η) (hη' : η < 1 / sqrt 2)
    (hε : ContDiffOn ℝ 1 ε (Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)))
    (hbound : ∀ t ∈ Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η),
      |ε t| ≤ η ∧ |derivWithin ε
        (Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)) t| ≤ η) :
    ∃! t : ℝ, t ∈ Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η) ∧
      sin (t + δ) + ε t = 0 := by
  have hη1 : η < 1 := hη'.trans
    ((div_lt_one (sqrt_pos.mpr (by norm_num))).mpr one_lt_sqrt_two)
  obtain ⟨t, ht, ht0, _⟩ := exists_zero_sin_add_error n hη hη1 hε.continuousOn
    (fun t ht => (hbound t ht).1)
  let c : ℝ := (-1) ^ n
  let J := Icc (n * π - δ - arcsin η) (n * π - δ + arcsin η)
  let F := fun t => c * (sin (t + δ) + ε t)
  have hcabs : |c| = 1 := abs_neg_one_zpow n
  have hc2 : c ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hcabs
    simpa only [sq_abs, one_pow] using h
  have hηsq : η ^ 2 < 1 / 2 := by
    have h := (lt_div_iff₀ (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hη'
    have hsq := (sq_lt_sq₀ (mul_nonneg hη (sqrt_nonneg 2)) zero_le_one).mpr h
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow] at hsq
    linarith
  have hsqrt : η < sqrt (1 - η ^ 2) := (lt_sqrt hη).mpr (by linarith)
  have hFc : ContinuousOn F J := continuousOn_const.mul
    ((continuous_sin.comp (continuous_id.add continuous_const)).continuousOn.add hε.continuousOn)
  have hdF (s : ℝ) (hs : s ∈ interior J) : HasDerivWithinAt F
      (c * (cos (s + δ) + derivWithin ε J s)) (interior J) s := by
    have hdε := ((hε.differentiableOn (by norm_num)) s (interior_subset hs)).hasDerivWithinAt
    have hdSin := ((hasDerivAt_id s).add_const δ).sin.hasDerivWithinAt (s := J)
    have h := (hdSin.add hdε).const_mul c
    simpa only [F, J, Pi.add_def, id_eq, mul_one] using h.mono interior_subset
  have hpos (s : ℝ) (hs : s ∈ interior J) :
      0 < c * (cos (s + δ) + derivWithin ε J s) := by
    have hsJ : s ∈ J := interior_subset hs
    have hdist : |s - ((n : ℝ) * π - δ)| ≤ arcsin η :=
      abs_le.mpr ⟨by linarith [hsJ.1], by linarith [hsJ.2]⟩
    have hcos : sqrt (1 - η ^ 2) ≤ cos (s - ((n : ℝ) * π - δ)) := by
      have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        ((arcsin_le_pi_div_two η).trans (by linarith [pi_pos])) hdist
      simpa only [cos_abs, cos_arcsin] using h
    have hphase : c * cos (s + δ) = cos (s - ((n : ℝ) * π - δ)) := by
      rw [show s + δ = (s - ((n : ℝ) * π - δ)) + n * π by ring, cos_add_int_mul_pi]
      calc
        _ = c ^ 2 * cos (s - ((n : ℝ) * π - δ)) := by dsimp only [c]; ring
        _ = _ := by rw [hc2, one_mul]
    have herr : -η ≤ c * derivWithin ε J s := by
      apply (abs_le.mp (show |c * derivWithin ε J s| ≤ η by
        rw [abs_mul, hcabs, one_mul]
        exact (hbound s hsJ).2)).1
    rw [mul_add, hphase]
    linarith
  have hmono : StrictMonoOn F J := strictMonoOn_of_hasDerivWithinAt_pos
    (convex_Icc _ _) hFc hdF hpos
  refine ⟨t, ⟨ht, ht0⟩, fun s hs => hmono.injOn hs.1 ht ?_⟩
  dsimp only [F]
  rw [hs.2, ht0]

/-- A vanishing sine error and its vanishing phase derivative give exactly one zero in
every sufficiently late half-period cell, and retain the phase integer in its asymptotic
location. This specifies all sufficiently large zeros, not an arbitrary subsequence.
Olver, Chapter 6, §8, synopsis O-6.10. -/
theorem exists_sin_error_zero_sequence {ε : ℝ → ℝ} {T δ : ℝ}
    (hε : ContDiffOn ℝ 1 ε (Ici T)) (hlim : Tendsto ε atTop (𝓝 0))
    (hdlim : Tendsto (deriv ε) atTop (𝓝 0)) :
    ∃ (N : ℕ) (z : ℕ → ℝ),
      (∀ n, N ≤ n →
        z n ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2) ∧
        sin (z n + δ) + ε (z n) = 0 ∧
        (∀ t ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2),
          sin (t + δ) + ε t = 0 → t = z n)) ∧
      Tendsto (fun n => z n - ((n : ℝ) * π - δ)) atTop (𝓝 0) ∧
      (∀ t, ((N : ℝ) + 1) * π - δ ≤ t → sin (t + δ) + ε t = 0 →
        ∃ n, N ≤ n ∧ t = z n) := by
  classical
  have hnear {n : ℤ} {t η : ℝ}
      (ht : |t - ((n : ℝ) * π - δ)| ≤ π / 2) (he : |ε t| ≤ η)
      (hz : sin (t + δ) + ε t = 0) :
      |t - ((n : ℝ) * π - δ)| ≤ arcsin η ∧
        |t - ((n : ℝ) * π - δ)| ≤ π * |ε t| / 2 := by
    have hsin : |sin (t - ((n : ℝ) * π - δ))| = |ε t| := by
      have hs : sin (t + δ) = (-1 : ℝ) ^ n * sin (t - ((n : ℝ) * π - δ)) := by
        rw [show t + δ = (t - ((n : ℝ) * π - δ)) + n * π by ring,
          sin_add_int_mul_pi]
      have habs := congrArg abs (show sin (t + δ) = -ε t by linarith)
      simpa only [hs, abs_mul, abs_neg_one_zpow, one_mul, abs_neg] using habs
    have hsinb : |sin (t - ((n : ℝ) * π - δ))| ≤ η := hsin.trans_le he
    have harg : t - ((n : ℝ) * π - δ) ∈ Icc (-(π / 2)) (π / 2) := abs_le.mp ht
    have hl := monotone_arcsin (abs_le.mp hsinb).1
    have hu := monotone_arcsin (abs_le.mp hsinb).2
    rw [arcsin_neg, arcsin_sin' harg] at hl
    rw [arcsin_sin' harg] at hu
    have hJ := mul_abs_le_abs_sin ht
    rw [hsin] at hJ
    have hJ' : 2 * |t - ((n : ℝ) * π - δ)| / π ≤ |ε t| := by
      simpa only [div_mul_eq_mul_div] using hJ
    have hJ'' := (div_le_iff₀ pi_pos).mp hJ'
    exact ⟨abs_le.mpr ⟨hl, hu⟩, by nlinarith⟩
  have hsmall : ∀ᶠ x : ℝ in atTop, |ε x| ≤ (1 / 4 : ℝ) ∧ |deriv ε x| ≤ (1 / 4 : ℝ) := by
    filter_upwards [(hlim.abs).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 4)),
      (hdlim.abs).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 4))] with x hx hd
    exact ⟨hx.le, hd.le⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp hsmall
  obtain ⟨N, hN⟩ := exists_nat_gt ((max T R + δ + π / 2) / π)
  have hleft (n : ℕ) (hn : N ≤ n) : max T R < (n : ℝ) * π - δ - π / 2 := by
    have hN' := (div_lt_iff₀ pi_pos).mp hN
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [pi_pos]
  have hquarter : (1 / 4 : ℝ) < 1 / sqrt 2 := by
    rw [lt_div_iff₀ (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg (2 : ℝ)]
  have harc : 0 < arcsin (1 / 4 : ℝ) := arcsin_pos.mpr (by norm_num)
  have harc' : arcsin (1 / 4 : ℝ) < π / 2 := arcsin_lt_pi_div_two.mpr (by norm_num)
  have hlocal (n : ℕ) (hn : N ≤ n) : ∃! t : ℝ,
      t ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2) ∧
        sin (t + δ) + ε t = 0 := by
    let J := Icc ((n : ℝ) * π - δ - arcsin (1 / 4 : ℝ))
      ((n : ℝ) * π - δ + arcsin (1 / 4 : ℝ))
    have hJ (t : ℝ) (ht : t ∈ J) : max T R < t := by
      have h := hleft n hn
      linarith [ht.1]
    have hC1 : ContDiffOn ℝ 1 ε J := hε.mono (fun t ht => (le_max_left T R).trans (hJ t ht).le)
    have hJlt : (n : ℝ) * π - δ - arcsin (1 / 4 : ℝ) <
        (n : ℝ) * π - δ + arcsin (1 / 4 : ℝ) := by linarith
    have hB (t : ℝ) (ht : t ∈ J) : |ε t| ≤ (1 / 4 : ℝ) ∧
        |derivWithin ε J t| ≤ (1 / 4 : ℝ) := by
      have htR : R ≤ t := (le_max_right T R).trans (hJ t ht).le
      have htT : T < t := (le_max_left T R).trans_lt (hJ t ht)
      have hd := ((hε.differentiableOn (by norm_num)) t htT.le).differentiableAt
        (Ici_mem_nhds htT)
      rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hJlt t ht)]
      exact hR t htR
    have he := existsUnique_zero_sin_add_error (ε := ε) (δ := δ) (n : ℤ) (by norm_num) hquarter
    simp only [Int.cast_natCast] at he
    obtain ⟨t, ht, huniq⟩ := he hC1 hB
    have htcell : t ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2) :=
      ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    refine ⟨t, ⟨htcell, ht.2⟩, fun s hs => ?_⟩
    have hsR : R ≤ s := (le_max_right T R).trans (hleft n hn).le |>.trans
      (by linarith [hs.1.1])
    have hsphase : |s - ((n : ℝ) * π - δ)| ≤ π / 2 :=
      abs_le.mpr ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hnear' := hnear (n := (n : ℤ)) (η := (1 / 4 : ℝ))
      (by simpa only [Int.cast_natCast] using hsphase)
      (hR s hsR).1 hs.2
    simp only [Int.cast_natCast] at hnear'
    exact huniq s ⟨abs_le.mp hnear'.1 |>.imp (by intro h; linarith) (by intro h; linarith), hs.2⟩
  let z := fun n : ℕ => if hn : N ≤ n then (hlocal n hn).choose else 0
  have hz (n : ℕ) (hn : N ≤ n) :
      z n ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2) ∧
      sin (z n + δ) + ε (z n) = 0 ∧
      ∀ t ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2),
        sin (t + δ) + ε t = 0 → t = z n := by
    dsimp only [z]
    rw [dite_eq_left hn]
    exact ⟨(hlocal n hn).choose_spec.1.1, (hlocal n hn).choose_spec.1.2,
      fun t ht hzero => (hlocal n hn).choose_spec.2 t ⟨ht, hzero⟩⟩
  have hzinf : Tendsto z atTop atTop := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ) * π - δ - π / 2) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-δ - π / 2)
        ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
          |>.atTop_mul_const pi_pos)
      simpa only [sub_eq_add_neg, add_assoc] using h
    refine tendsto_atTop_mono' atTop ?_ hbase
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hz n hn).1.1.le
  have herror : ∀ᶠ n : ℕ in atTop,
      |z n - ((n : ℝ) * π - δ)| ≤ π * |ε (z n)| / 2 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcell := (hz n hn).1
    have hphase : |z n - ((n : ℝ) * π - δ)| ≤ π / 2 :=
      abs_le.mpr ⟨by linarith [hcell.1], by linarith [hcell.2]⟩
    have h := hnear (n := (n : ℤ)) (η := |ε (z n)|)
      (by simpa only [Int.cast_natCast] using hphase) le_rfl (hz n hn).2.1
    simpa only [Int.cast_natCast] using h.2
  have hεz : Tendsto (fun n => |ε (z n)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using hlim.abs.comp hzinf
  have hzero : Tendsto (fun n => z n - ((n : ℝ) * π - δ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using herror)
    simpa only [mul_zero, zero_div] using (hεz.const_mul π).div_const 2
  refine ⟨N, z, hz, hzero, fun t ht htzero => ?_⟩
  let x := (t + δ) / π
  let n := ⌊x + 1 / 2⌋₊
  have hxlower : (N : ℝ) + 1 ≤ x := by
    apply (le_div_iff₀ pi_pos).mpr
    linarith
  have hxpos : 0 ≤ x + 1 / 2 := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  have hn : N ≤ n := Nat.le_floor (by linarith [hxlower])
  have hnl : (n : ℝ) ≤ x + 1 / 2 := Nat.floor_le hxpos
  have hnu : x + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxdef : x * π = t + δ := div_mul_cancel₀ _ pi_pos.ne'
  have hphase : |t - ((n : ℝ) * π - δ)| ≤ π / 2 := by
    have hl := mul_le_mul_of_nonneg_right hnl pi_pos.le
    have hu := mul_lt_mul_of_pos_right hnu pi_pos
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have htR : R ≤ t := by
    have h := hleft N le_rfl
    have hR' := le_max_right T R
    nlinarith [pi_pos]
  have hnear' := hnear (n := (n : ℤ)) (η := (1 / 4 : ℝ))
    (by simpa only [Int.cast_natCast] using hphase) (hR t htR).1 htzero
  simp only [Int.cast_natCast] at hnear'
  have hcell : t ∈ Ioo ((n : ℝ) * π - δ - π / 2) ((n : ℝ) * π - δ + π / 2) := by
    exact ⟨by linarith [(abs_le.mp hnear'.1).1], by linarith [(abs_le.mp hnear'.1).2]⟩
  exact ⟨n, hn, (hz n hn).2.2 t hcell htzero⟩

end Real
