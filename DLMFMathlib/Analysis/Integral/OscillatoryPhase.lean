/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMFMathlib.Analysis.Asymptotics.StationaryPhase
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oscillatory integrals with simple real phases

A real phase with nonnegative and strictly increasing derivative on the positive half-line gives
a strictly positive improper sine integral, when that integral converges. The proof pairs
successive sine half-periods by composing the phase shift with the inverse phase.

We also give a first-derivative bound for the complex exponential integral and a
uniform bounds for cubic, quartic and quintic phases with real lower-order terms.
-/

public section

open Filter Set
open scoped Real Topology Interval ComplexConjugate

noncomputable section

namespace Real

namespace SinePhasePairing

variable {q q' : ℝ → ℝ}

/-- A phase with continuous derivative `q'`, `q 0 = 0`, `q' 0 ≥ 0` and `q'` strictly
increasing on `[0, ∞)` is nonnegative, strictly increasing on `[0, ∞)` and tends to `∞`. -/
private theorem phase_properties (hq : ∀ u, HasDerivAt q (q' u) u) (hq₀ : q 0 = 0)
    (hq'₀ : 0 ≤ q' 0) (hm : StrictMonoOn q' (Ici 0)) :
    (∀ {u : ℝ}, 0 < u → 0 < q' u) ∧ StrictMonoOn q (Ici 0) ∧ (∀ {u : ℝ}, 0 ≤ u → 0 ≤ q u) ∧
      Tendsto q atTop atTop := by
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun u => (hq u).continuousAt
  have hqpos {u : ℝ} (hu : 0 < u) : 0 < q' u :=
    hq'₀.trans_lt (hm (a := (0 : ℝ)) (by simp) hu.le hu)
  have hqmono : StrictMonoOn q (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hqc.continuousOn
    intro u hu
    rw [interior_Ici] at hu
    rw [(hq u).deriv]
    exact hqpos hu
  refine ⟨hqpos, hqmono, fun {u} hu => ?_, ?_⟩
  · rw [← hq₀]
    exact hqmono.monotoneOn (a := (0 : ℝ)) (by simp) hu hu
  have hb (u : ℝ) (hu : 1 ≤ u) : q' 1 * (u - 1) ≤ q u - q 1 := by
    refine (convex_Ici 1).mul_sub_le_image_sub_of_le_deriv hqc.continuousOn
      (fun t _ => (hq t).differentiableAt.differentiableWithinAt) ?_ 1 (le_refl 1) u hu hu
    intro t ht
    rw [interior_Ici] at ht
    rw [(hq t).deriv]
    have ht' : 1 ≤ t := le_of_lt (by exact ht)
    exact hm.monotoneOn (by norm_num) (zero_le_one.trans ht') ht'
  have ht := tendsto_atTop_add_const_right atTop (q 1) (((tendsto_atTop_add_const_right atTop
    (-1 : ℝ) tendsto_id)).const_mul_atTop (hqpos one_pos))
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  dsimp only [Function.comp_apply, id_eq]
  nlinarith [hb u hu]

/-- A continuous phase with `q 0 = 0`, strictly increasing on `[0, ∞)` and tending to `∞`,
has a continuous nonnegative right inverse `w` on `[0, ∞)`. -/
private theorem exists_continuous_rightInverse (hqc : Continuous q) (hq₀ : q 0 = 0)
    (hqmono : StrictMonoOn q (Ici 0)) (hqn : ∀ {u : ℝ}, 0 ≤ u → 0 ≤ q u)
    (hqt : Tendsto q atTop atTop) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ s, 0 ≤ w s) ∧ ∀ {s : ℝ}, 0 ≤ s → q (w s) = s := by
  let Q : Ici (0 : ℝ) → Ici (0 : ℝ) := fun u => ⟨q u, hqn u.property⟩
  have hQ : StrictMono Q := fun u w huw => hqmono u.property w.property huw
  have hQs : Function.Surjective Q := by
    intro s
    obtain ⟨u, hu⟩ := (eventually_atTop.mp (Filter.Eventually.and
      (eventually_ge_atTop (0 : ℝ)) (hqt.eventually (eventually_ge_atTop (s : ℝ)))))
    have h₀ := (hu u le_rfl).1
    have hs : (s : ℝ) ∈ Icc (q 0) (q u) := ⟨by rw [hq₀]; exact s.property, (hu u le_rfl).2⟩
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc h₀ hqc.continuousOn hs
    exact ⟨⟨t, ht.1⟩, Subtype.ext h⟩
  let e := StrictMono.orderIsoOfSurjective Q hQ hQs
  let clamp (s : ℝ) : Ici (0 : ℝ) := ⟨max s 0, by exact le_max_right s 0⟩
  have hclamp : Continuous clamp :=
    (continuous_id.max continuous_const).subtype_mk (fun s => le_max_right s 0)
  refine ⟨fun s => e.symm (clamp s), continuous_subtype_val.comp
    (e.symm.continuous.comp hclamp), fun s => (e.symm (clamp s)).property, fun {s} hs => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply (clamp s))
  -- `e` is `Q` as an order isomorphism; the coercion of `Q` is `q`.
  change q (e.symm (clamp s)) = max s 0 at h
  rwa [max_eq_left hs] at h

/-- Pairing of half-periods. Let `ψ` be the phase shift by `π` (`q (ψ u) = q u + π`) with
derivative `d < 1` on `[0, ∞)`. If `q l = 2 π n`, then the sine integral over the full
period `[l, ψ (ψ l)]` equals `∫_l^{ψ l} sin q · (1 - d) > 0`. -/
private theorem integral_sin_comp_pos_of_shift {ψ d : ℝ → ℝ} (hqc : Continuous q)
    (hqmono : StrictMonoOn q (Ici 0)) (hψc : Continuous ψ)
    (hψp : ∀ {u : ℝ}, 0 ≤ u → 0 < ψ u) (hqψ : ∀ {u : ℝ}, 0 ≤ u → q (ψ u) = q u + π)
    (hψgt : ∀ {u : ℝ}, 0 ≤ u → u < ψ u) (hψd : ∀ {u : ℝ}, 0 ≤ u → HasDerivAt ψ (d u) u)
    (hdlt : ∀ {u : ℝ}, 0 ≤ u → d u < 1) (hdc : ContinuousOn d (Ici 0))
    {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (hqL : q l = (n : ℝ) * (2 * π)) :
    0 < ∫ t : ℝ in l..ψ (ψ l), sin (q t) := by
  set m := ψ l
  set u := ψ m
  have hlm : l < m := hψgt hl
  have hm' : 0 ≤ m := (hψp hl).le
  have hqM : q m = (n : ℝ) * (2 * π) + π := (hqψ hl).trans (congrArg (· + π) hqL)
  have hc : ContinuousOn d (Icc l m) := hdc.mono fun _ h => hl.trans h.1
  have hsub : (∫ t : ℝ in l..m, sin (q (ψ t)) * d t) = ∫ t : ℝ in m..u, sin (q t) := by
    apply intervalIntegral.integral_comp_mul_deriv (f := ψ) (f' := d) (g := fun t => sin (q t))
    · rw [uIcc_of_le hlm.le]
      exact fun t ht => hψd (hl.trans ht.1)
    · rwa [uIcc_of_le hlm.le]
    · exact continuous_sin.comp hqc
  have hpair : (∫ t : ℝ in l..m, sin (q t) * (1 - d t)) = ∫ t : ℝ in l..u, sin (q t) := by
    have hI₀ : IntervalIntegrable (fun t => sin (q t)) MeasureTheory.volume l m :=
      (continuous_sin.comp hqc).intervalIntegrable _ _
    have hI₁ : IntervalIntegrable (fun t => sin (q (ψ t)) * d t) MeasureTheory.volume l m :=
      ((continuous_sin.comp (hqc.comp hψc)).continuousOn.mul
        (by rwa [uIcc_of_le hlm.le])).intervalIntegrable
    have hI₂ : IntervalIntegrable (fun t => sin (q t)) MeasureTheory.volume m u :=
      (continuous_sin.comp hqc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₂, ← hsub,
      ← intervalIntegral.integral_add hI₀ hI₁]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [uIcc_of_le hlm.le] at ht
    rw [hqψ (hl.trans ht.1), Real.sin_add_pi]
    ring
  have hsin {t : ℝ} (ht : t ∈ Icc l m) : 0 ≤ sin (q t) := by
    rw [← Real.sin_periodic.sub_nat_mul_eq (x := q t) n]
    apply sin_nonneg_of_nonneg_of_le_pi
    · have ht' := hqmono.monotoneOn hl (hl.trans ht.1) ht.1
      rw [hqL] at ht'
      linarith
    · have ht' := hqmono.monotoneOn (hl.trans ht.1) hm' ht.2
      rw [hqM] at ht'
      linarith
  have hspos {t : ℝ} (ht : t ∈ Ioo l m) : 0 < sin (q t) := by
    rw [← Real.sin_periodic.sub_nat_mul_eq (x := q t) n]
    apply sin_pos_of_pos_of_lt_pi
    · have ht' := hqmono hl (hl.trans ht.1.le) ht.1
      rw [hqL] at ht'
      linarith
    · have ht' := hqmono (hl.trans ht.1.le) hm' ht.2
      rw [hqM] at ht'
      linarith
  have hpos : 0 < ∫ t : ℝ in l..m, sin (q t) * (1 - d t) := by
    refine intervalIntegral.integral_pos hlm
      ((continuous_sin.comp hqc).continuousOn.mul (continuousOn_const.sub hc)) ?_ ?_
    · intro t ht
      exact mul_nonneg (hsin ⟨ht.1.le, ht.2⟩) (sub_nonneg.mpr (hdlt (hl.trans ht.1.le)).le)
    · have ht : (l + m) / 2 ∈ Ioo l m := ⟨by linarith, by linarith⟩
      exact ⟨_, ⟨ht.1.le, ht.2.le⟩, mul_pos (hspos ht) (sub_pos.mpr (hdlt (hl.trans ht.1.le)))⟩
  rwa [hpair] at hpos

/-- If the integrals of a continuous `g` over successive blocks `[a n, a (n + 1)]` are
positive, the integrals `∫_0^{a (n + 1)} g` increase from `∫_0^{a 1} g`. -/
private theorem integral_le_integral_of_block_pos {g : ℝ → ℝ} (hg : Continuous g)
    {a : ℕ → ℝ} (hblock : ∀ n, 0 < ∫ t : ℝ in a n..a (n + 1), g t) (n : ℕ) :
    (∫ t : ℝ in 0..a 1, g t) ≤ ∫ t : ℝ in 0..a (n + 1), g t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hg.intervalIntegrable 0 (a (n + 1))) (hg.intervalIntegrable (a (n + 1)) (a (n + 2)))
    rw [← h]
    linarith [hblock (n + 1)]

end SinePhasePairing

open SinePhasePairing in
/-- A phase starting at zero with a nonnegative and strictly increasing derivative on the positive
half-line has a strictly positive improper sine integral, when that integral converges. -/
theorem pos_of_tendsto_intervalIntegral_sin_comp_of_strictMonoOn_deriv
    {q q' : ℝ → ℝ} (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : Continuous q')
    (hq₀ : q 0 = 0) (hq'₀ : 0 ≤ q' 0) (hm : StrictMonoOn q' (Ici 0)) {v : ℝ}
    (hlim : Tendsto (fun u : ℝ => ∫ t : ℝ in 0..u, sin (q t)) atTop (𝓝 v)) : 0 < v := by
  have hπ := Real.pi_pos
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun u => (hq u).continuousAt
  obtain ⟨hqpos, hqmono, hqn, hqt⟩ := phase_properties hq hq₀ hq'₀ hm
  obtain ⟨w, hwc, hwn, hqw⟩ := exists_continuous_rightInverse hqc hq₀ hqmono hqn hqt
  have hw₀ : w 0 = 0 :=
    hqmono.injOn (hwn 0) (show (0 : ℝ) ∈ Ici 0 by simp) ((hqw le_rfl).trans hq₀.symm)
  have hwp {s : ℝ} (hs : 0 < s) : 0 < w s := (hwn s).lt_of_ne' fun h => by
    have he := hqw hs.le
    rw [h, hq₀] at he
    exact hs.ne' he.symm
  let ψ (u : ℝ) : ℝ := w (q u + π)
  let d (u : ℝ) : ℝ := q' u / q' (ψ u)
  have hψc : Continuous ψ := hwc.comp (hqc.add continuous_const)
  have hψp {u : ℝ} (hu : 0 ≤ u) : 0 < ψ u := hwp (add_pos_of_nonneg_of_pos (hqn hu) hπ)
  have hqψ {u : ℝ} (hu : 0 ≤ u) : q (ψ u) = q u + π :=
    hqw (add_nonneg (hqn hu) hπ.le)
  have hψgt {u : ℝ} (hu : 0 ≤ u) : u < ψ u := by
    by_contra! h
    have hq := hqmono.monotoneOn (hψp hu).le hu h
    rw [hqψ hu] at hq
    linarith
  have hdlt {u : ℝ} (hu : 0 ≤ u) : d u < 1 :=
    (div_lt_one (hqpos (hψp hu))).mpr (hm hu (hψp hu).le (hψgt hu))
  have hdc : ContinuousOn d (Ici 0) := hq'.continuousOn.div
    ((hq'.comp hψc).continuousOn) fun u hu => (hqpos (hψp hu)).ne'
  have hψd {u : ℝ} (hu : 0 ≤ u) : HasDerivAt ψ (d u) u := by
    have hv : 0 < q u + π := add_pos_of_nonneg_of_pos (hqn hu) hπ
    have hi := HasDerivAt.of_local_left_inverse (f := q) (g := w) (a := q u + π)
      hwc.continuousAt (hq (ψ u)) (hqpos (hψp hu)).ne'
      ((eventually_gt_nhds hv).mono fun _ ht => hqw ht.le)
    dsimp only [d]
    rw [div_eq_mul_inv, mul_comm]
    exact hi.comp u ((hq u).add_const π)
  let a (n : ℕ) := w ((n : ℝ) * (2 * π))
  have han (n : ℕ) : 0 ≤ a n := hwn _
  have hqa (n : ℕ) : q (a n) = (n : ℝ) * (2 * π) := hqw (by positivity)
  have ha₀ : a 0 = 0 := by simpa [a] using hw₀
  have hblock (n : ℕ) : 0 < ∫ t : ℝ in a n..a (n + 1), sin (q t) := by
    have hm' : 0 ≤ ψ (a n) := (hψp (han n)).le
    have hqU : q (ψ (ψ (a n))) = q (a (n + 1)) := by
      rw [hqψ hm', hqψ (han n), hqa, hqa]
      push_cast
      ring
    rw [← hqmono.injOn (hψp hm').le (han (n + 1)) hqU]
    exact integral_sin_comp_pos_of_shift hqc hqmono hψc hψp hqψ hψgt hψd hdlt hdc (han n) n
      (hqa n)
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity : 0 < 2 * π)
    filter_upwards [ht.eventually (eventually_ge_atTop (q (max b 0)))] with n hn
    have hmono : max b 0 ≤ a n := by
      by_contra! h
      have hp := hqmono (han n) (le_max_right b 0) h
      rw [hqa] at hp
      exact (not_lt_of_ge hn) hp
    exact (le_max_left _ _).trans hmono
  have hT := hlim.comp (ha.comp (tendsto_add_atTop_nat 1))
  have hpos := hblock 0
  rw [ha₀] at hpos
  exact hpos.trans_le (ge_of_tendsto hT (Eventually.of_forall
    (integral_le_integral_of_block_pos (continuous_sin.comp hqc) hblock)))

end Real

namespace Complex

/-- The first-derivative bound on a finite interval with positive, nondecreasing phase
velocity. -/
theorem norm_intervalIntegral_exp_mul_I_le_of_deriv_pos {a b : ℝ} (hab : a ≤ b)
    {f f' f'' : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t) (hcont : ContinuousOn f'' (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < f' t) (hconv : ∀ t ∈ Icc a b, 0 ≤ f'' t) :
    ‖∫ t in a..b, exp (f t * I)‖ ≤ 2 / f' a := by
  have hf'c : ContinuousOn f' (Icc a b) := fun t ht => (hf' t ht).continuousAt.continuousWithinAt
  have hψ (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun t => (f' t)⁻¹)
      (-(f'' t / f' t ^ 2)) t := by
    -- restate the function as `f'⁻¹` to apply `HasDerivAt.inv`
    change HasDerivAt (f'⁻¹) (-(f'' t / f' t ^ 2)) t
    rw [← neg_div]
    exact (hf' t ht).inv (hpos t ht).ne'
  have hψc : ContinuousOn (fun t => -(f'' t / f' t ^ 2)) (Icc a b) :=
    (hcont.div (hf'c.pow 2) fun t ht => pow_ne_zero _ (hpos t ht).ne').neg
  have h := StationaryPhase.norm_integral_le hab hf hψ hf'c hψc
    (fun t ht => neg_nonpos.mpr (div_nonneg (hconv t ht) (sq_nonneg _)))
    (inv_nonneg.mpr (hpos b (right_mem_Icc.mpr hab)).le)
  have he : (∫ t in a..b, ((((f' t)⁻¹) * f' t : ℝ) : ℂ) * exp (f t * I)) =
      ∫ t in a..b, exp (f t * I) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    rw [inv_mul_cancel₀ (hpos t ht).ne', ofReal_one, one_mul]
  rw [he, ← div_eq_mul_inv] at h
  exact h

private theorem norm_intervalIntegral_exp_cubic_pos_le (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ t in (0 : ℝ)..L, exp (((t ^ 3 + x * t : ℝ) : ℂ) * I)‖ ≤ 5 := by
  let p (t : ℝ) := t ^ 3 + x * t
  let d (t : ℝ) := 3 * t ^ 2 + x
  let dd (t : ℝ) := 6 * t
  have hp (t : ℝ) : HasDerivAt p (d t) t := by
    have h := ((hasDerivAt_id t).pow 3).add ((hasDerivAt_id t).const_mul x)
    convert h using 1
    · rfl
    · norm_num [d]
  have hd (t : ℝ) : HasDerivAt d (dd t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul 3).add_const x
    convert h using 1
    · rfl
    · norm_num [dd]; ring
  have hpc : Continuous p := by unfold p; fun_prop
  have hddc : Continuous dd := by unfold dd; fun_prop
  let a₀ := max ((-1 - x) / 3) 0
  let b₀ := max ((1 - x) / 3) 0
  let a := min L (Real.sqrt a₀)
  let b := min L (Real.sqrt b₀)
  have ha₀ : 0 ≤ a₀ := le_max_right _ _
  have hb₀ : 0 ≤ b₀ := le_max_right _ _
  have ha : 0 ≤ a := le_min hL (Real.sqrt_nonneg _)
  have hb : 0 ≤ b := le_min hL (Real.sqrt_nonneg _)
  have hab : a ≤ b := min_le_min le_rfl (Real.sqrt_le_sqrt (max_le_max (by linarith) le_rfl))
  have hbL : b ≤ L := min_le_left _ _
  have hlength : b - a ≤ 1 := by
    have hβ : b₀ ≤ a₀ + 2 / 3 := by
      refine max_le ?_ (by linarith)
      have h := le_max_left ((-1 - x) / 3) 0
      linarith
    have hsq : Real.sqrt b₀ ≤ Real.sqrt a₀ + 1 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith [Real.sq_sqrt ha₀, Real.sqrt_nonneg a₀]
    by_cases h : L ≤ Real.sqrt a₀
    · change b - min L (Real.sqrt a₀) ≤ 1
      rw [min_eq_left h]
      linarith
    · change min L (Real.sqrt b₀) - min L (Real.sqrt a₀) ≤ 1
      rw [min_eq_right (not_le.mp h).le]
      linarith [min_le_right L (Real.sqrt b₀)]
  have hleft : ‖∫ t in (0 : ℝ)..a, exp (p t * I)‖ ≤ 2 := by
    rcases eq_or_lt_of_le ha with ha' | ha'
    · rw [← ha', intervalIntegral.integral_same, norm_zero]
      norm_num
    have hapos : 0 < Real.sqrt a₀ := ha'.trans_le (min_le_right _ _)
    have hx : (-1 - x) / 3 = a₀ := by
      have hh := Real.sqrt_pos.mp hapos
      dsimp only [a₀] at hh ⊢
      rw [max_eq_left (by by_contra! h; simp [max_eq_right h.le] at hh : 0 ≤ (-1 - x) / 3)]
    have hsign (t : ℝ) (ht : t ∈ Icc 0 a) : d t ≤ -1 := by
      have hs := pow_le_pow_left₀ ht.1 (ht.2.trans (min_le_right _ _)) 2
      rw [Real.sq_sqrt ha₀, ← hx] at hs
      dsimp only [d]
      linarith
    have hsym : (∫ t in -a..0, exp (p (-t) * I)) = ∫ t in 0..a, exp (p t * I) := by
      rw [intervalIntegral.integral_comp_neg (f := fun t => exp (p t * I)), neg_zero, neg_neg]
    rw [← hsym]
    have hpneg (t : ℝ) : HasDerivAt (fun t => p (-t)) (-d (-t)) t := by
      -- restate as a composition to apply `HasDerivAt.comp`
      change HasDerivAt (p ∘ Neg.neg) (-d (-t)) t
      rw [← mul_neg_one]
      exact (hp (-t)).comp t (hasDerivAt_id t).neg
    have hdneg (t : ℝ) : HasDerivAt (fun t => -d (-t)) (dd (-t)) t := by
      -- restate as a negated composition to apply `HasDerivAt.comp`
      change HasDerivAt (-(d ∘ Neg.neg)) (dd (-t)) t
      convert ((hd (-t)).comp t (hasDerivAt_id t).neg).neg using 1
      ring
    have hbound := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos (a := -a) (b := 0)
      (neg_nonpos.mpr ha) (fun t _ => hpneg t) (fun t _ => hdneg t)
      (hddc.comp continuous_neg).continuousOn
      (fun t ht => by have h := hsign (-t) ⟨neg_nonneg.mpr ht.2, by linarith [ht.1]⟩; linarith)
      (fun t ht => by dsimp [dd]; linarith [ht.2])
    refine hbound.trans ?_
    rw [neg_neg]
    exact (div_le_iff₀ (by linarith [hsign a ⟨ha, le_rfl⟩])).mpr
      (by linarith [hsign a ⟨ha, le_rfl⟩])
  have hright : ‖∫ t in b..L, exp (p t * I)‖ ≤ 2 := by
    rcases eq_or_lt_of_le hbL with hb' | hb'
    · rw [hb', intervalIntegral.integral_same, norm_zero]
      norm_num
    have hb'': b = Real.sqrt b₀ := by
      apply min_eq_right
      by_contra! h
      rw [show b = L from min_eq_left h.le] at hb'
      exact lt_irrefl _ hb'
    have hsign (t : ℝ) (ht : t ∈ Icc b L) : 1 ≤ d t := by
      have hs := pow_le_pow_left₀ hb ht.1 2
      rw [hb'', Real.sq_sqrt hb₀] at hs
      have hh := le_max_left ((1 - x) / 3) 0
      dsimp only [d]
      linarith
    have hbound := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos hbL (fun t _ => hp t)
        (fun t _ => hd t) hddc.continuousOn (fun t ht => zero_lt_one.trans_le (hsign t ht))
        (fun t ht => by dsimp [dd]; linarith [hb.trans ht.1])
    refine hbound.trans ?_
    exact (div_le_iff₀ (zero_lt_one.trans_le (hsign b ⟨le_rfl, hbL⟩))).mpr
      (by linarith [hsign b ⟨le_rfl, hbL⟩])
  have hmid : ‖∫ t in a..b, exp (p t * I)‖ ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t => exp (p t * I)) (C := 1) (fun t _ => (norm_exp_ofReal_mul_I _).le)
    rw [abs_of_nonneg (sub_nonneg.mpr hab), one_mul] at h
    exact h.trans hlength
  have hce : Continuous (fun t : ℝ => exp (p t * I)) :=
    ((continuous_ofReal.comp hpc).mul continuous_const).cexp
  have hsplit : (∫ t in (0 : ℝ)..L, exp (p t * I)) =
      (∫ t in (0 : ℝ)..a, exp (p t * I)) + (∫ t in a..b, exp (p t * I)) +
        (∫ t in b..L, exp (p t * I)) := by
    symm
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hce.intervalIntegrable (0 : ℝ) a) (hce.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals (hce.intervalIntegrable (0 : ℝ) b)
        (hce.intervalIntegrable b L)]
  -- fold the local phase `p`
  change ‖∫ t in (0 : ℝ)..L, exp (p t * I)‖ ≤ 5
  rw [hsplit]
  exact (norm_add_le _ _).trans
    ((add_le_add ((norm_add_le _ _).trans (add_le_add hleft hmid)) hright).trans_eq (by norm_num))

/-- The cubic oscillatory integral over a symmetric interval is bounded uniformly in its real
linear coefficient and interval length. -/
theorem norm_intervalIntegral_exp_cubic_le (x : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ t in -L..L, exp (((t ^ 3 + x * t : ℝ) : ℂ) * I)‖ ≤ 10 := by
  let f (t : ℝ) := exp (((t ^ 3 + x * t : ℝ) : ℂ) * I)
  have hf : Continuous f := by unfold f; fun_prop
  have he (t : ℝ) : f (-t) = conj (f t) := by
    simp only [f, ← exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast
    congr 1
    ring
  have hsym : (∫ t in -L..0, f t) = conj (∫ t in 0..L, f t) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (f := f), neg_zero]
    simp_rw [he]
    exact intervalIntegral.intervalIntegral_conj
  -- fold the local integrand `f`
  change ‖∫ t in -L..L, f t‖ ≤ 10
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) 0)
    (hf.intervalIntegrable 0 L), hsym]
  refine (norm_add_le _ _).trans ?_
  rw [norm_conj]
  linarith [norm_intervalIntegral_exp_cubic_pos_le x hL]

/-- For an odd real phase, the two halves of its symmetric-interval exponential integral
are conjugate, so its norm is at most twice the norm of the positive-half integral. -/
theorem norm_intervalIntegral_exp_mul_I_neg_le {p : ℝ → ℝ} (hp : Continuous p)
    (hodd : Function.Odd p) (L : ℝ) :
    ‖∫ t in -L..L, exp ((p t : ℂ) * I)‖ ≤ 2 * ‖∫ t in (0 : ℝ)..L, exp ((p t : ℂ) * I)‖ := by
  let f (t : ℝ) := exp ((p t : ℂ) * I)
  have hc : Continuous f := ((continuous_ofReal.comp hp).mul continuous_const).cexp
  have he (t : ℝ) : f (-t) = conj (f t) := by
    simp only [f, hodd t, ← exp_conj, ofReal_neg, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg]
  have hsym : (∫ t in -L..(0 : ℝ), f t) = conj (∫ t in 0..L, f t) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (f := f), neg_zero]
    simp_rw [he]
    exact intervalIntegral.intervalIntegral_conj
  -- fold the local integrand `f`
  change ‖∫ t in -L..L, f t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
    (hc.intervalIntegrable 0 L), hsym]
  exact (norm_add_le _ _).trans_eq (by rw [norm_conj, two_mul])

private def quinticPhase (a b t : ℝ) : ℝ := 2 * t ^ 5 + a * t ^ 3 + b * t

private def quinticPhaseDerivative (a b t : ℝ) : ℝ := 10 * t ^ 4 + 3 * a * t ^ 2 + b

private def quinticPhaseSecondDerivative (a t : ℝ) : ℝ := 40 * t ^ 3 + 6 * a * t

private theorem hasDerivAt_quinticPhase (a b t : ℝ) :
    HasDerivAt (quinticPhase a b) (quinticPhaseDerivative a b t) t := by
  have h := ((((hasDerivAt_id t).pow 5).const_mul 2).add
    (((hasDerivAt_id t).pow 3).const_mul a)).add ((hasDerivAt_id t).const_mul b)
  convert h using 1
  · rfl
  · norm_num [quinticPhaseDerivative]; ring

private theorem hasDerivAt_quinticPhaseDerivative (a b t : ℝ) :
    HasDerivAt (quinticPhaseDerivative a b) (quinticPhaseSecondDerivative a t) t := by
  have h := ((((hasDerivAt_id t).pow 4).const_mul 10).add
    (((hasDerivAt_id t).pow 2).const_mul (3 * a))).add_const b
  convert h using 1
  · rfl
  · norm_num [quinticPhaseSecondDerivative]; ring

private theorem odd_quinticPhase (a b : ℝ) : Function.Odd (quinticPhase a b) := by
  intro t
  unfold quinticPhase
  ring

private theorem continuous_quinticPhase (a b : ℝ) : Continuous (quinticPhase a b) := by
  unfold quinticPhase
  fun_prop

private theorem continuous_quinticPhaseSecondDerivative (a : ℝ) :
    Continuous (quinticPhaseSecondDerivative a) := by
  unfold quinticPhaseSecondDerivative
  fun_prop

/-- If the cubic coefficient is nonnegative and the linear coefficient is positive, the
symmetric-interval quintic exponential integral is bounded by the reciprocal linear
coefficient times four. -/
theorem norm_intervalIntegral_exp_quintic_le_of_nonneg (a b : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 < b) :
    ‖∫ t in -L..L, exp (((2 * t ^ 5 + a * t ^ 3 + b * t : ℝ) : ℂ) * I)‖ ≤ 4 / b := by
  have hbound := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos hL
    (fun t _ => hasDerivAt_quinticPhase a b t) (fun t _ => hasDerivAt_quinticPhaseDerivative a b t)
    (continuous_quinticPhaseSecondDerivative a).continuousOn
    (fun t _ => by unfold quinticPhaseDerivative; positivity)
    (fun t ht => by have := ht.1; unfold quinticPhaseSecondDerivative; positivity)
  have hsym := norm_intervalIntegral_exp_mul_I_neg_le (continuous_quinticPhase a b)
    (odd_quinticPhase a b) L
  norm_num [quinticPhaseDerivative] at hbound
  exact hsym.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring))

/-- A symmetric-interval quintic exponential integral is uniformly bounded in the length of
the interval. The bound is locally uniform in the linear and cubic coefficients. -/
theorem norm_intervalIntegral_exp_quintic_le (a b K : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hK : 1 + 3 * |a| + |b| ≤ K) :
    ‖∫ t in -L..L, exp (((2 * t ^ 5 + a * t ^ 3 + b * t : ℝ) : ℂ) * I)‖ ≤ 2 * K + 4 := by
  let f (t : ℝ) := exp ((quinticPhase a b t : ℂ) * I)
  have hf : Continuous f := ((continuous_ofReal.comp (continuous_quinticPhase a b)).mul
    continuous_const).cexp
  have h₁ : 1 ≤ K := by linarith [abs_nonneg a, abs_nonneg b]
  have hpos : ∀ t ∈ Icc K L, 1 ≤ quinticPhaseDerivative a b t := by
    intro t ht
    have ht₁ := h₁.trans ht.1
    have ht₀ := zero_lt_one.le.trans ht₁
    have hta : -t ≤ 3 * a := by linarith [neg_abs_le a, abs_nonneg b, ht.1]
    have htb : -t ≤ b := by linarith [neg_abs_le b, abs_nonneg a, ht.1]
    have hmul := mul_le_mul_of_nonneg_right hta (sq_nonneg t)
    have ht₂ : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
    have ht₃ : t ^ 2 ≤ t ^ 3 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
    have ht₄ : t ^ 3 ≤ t ^ 4 := by nlinarith [mul_nonneg (pow_nonneg ht₀ 3) (sub_nonneg.mpr ht₁)]
    unfold quinticPhaseDerivative
    linarith
  have hsecond : ∀ t ∈ Icc K L, 0 ≤ quinticPhaseSecondDerivative a t := by
    intro t ht
    have ht₁ := h₁.trans ht.1
    have ht₀ := zero_lt_one.le.trans ht₁
    have hta : -2 * t ≤ 6 * a := by linarith [neg_abs_le a, abs_nonneg b, ht.1]
    have hmul := mul_le_mul_of_nonneg_right hta ht₀
    have ht₃ : t ^ 2 ≤ t ^ 3 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
    unfold quinticPhaseSecondDerivative
    linarith [sq_nonneg t]
  have hcentral {U : ℝ} (hU : 0 ≤ U) : ‖∫ t in (0 : ℝ)..U, f t‖ ≤ U := by
    simpa [abs_of_nonneg hU] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := U) (C := 1)
        (f := f) (fun t _ => (norm_exp_ofReal_mul_I (quinticPhase a b t)).le)
  have hhalf : ‖∫ t in (0 : ℝ)..L, f t‖ ≤ K + 2 := by
    rcases le_or_gt L K with hLK | hLK
    · linarith [(hcentral hL).trans hLK]
    · have htail := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos hLK.le
        (fun t _ => hasDerivAt_quinticPhase a b t)
        (fun t _ => hasDerivAt_quinticPhaseDerivative a b t)
        (continuous_quinticPhaseSecondDerivative a).continuousOn
        (fun t ht => zero_lt_one.trans_le (hpos t ht)) hsecond
      -- fold the local integrand `f`
      change ‖∫ t in K..L, f t‖ ≤ _ at htail
      have hkder := hpos K ⟨le_rfl, hLK.le⟩
      have htail' : ‖∫ t in K..L, f t‖ ≤ 2 := htail.trans
        ((div_le_iff₀ (zero_lt_one.trans_le hkder)).mpr (by linarith))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 K)
        (hf.intervalIntegrable K L)]
      exact (norm_add_le _ _).trans (add_le_add (hcentral (zero_le_one.trans h₁)) htail')
  have hsym := norm_intervalIntegral_exp_mul_I_neg_le (continuous_quinticPhase a b)
    (odd_quinticPhase a b) L
  exact hsym.trans ((mul_le_mul_of_nonneg_left hhalf (by norm_num)).trans_eq (by ring))

/-- If the phase velocity on a tail is nondecreasing and bounded below by `r > 0`,
the integral on the positive half-line up to a finite cutoff is bounded by the initial
interval length plus `2 / r`. -/
theorem norm_intervalIntegral_exp_mul_I_le_add_of_deriv_pos_tail
    {K L r : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hr : 0 < r)
    {f f' f'' : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t ∈ Icc K L, HasDerivAt f (f' t) t)
    (hdd : ∀ t ∈ Icc K L, HasDerivAt f' (f'' t) t)
    (hcont : ContinuousOn f'' (Icc K L)) (hpos : ∀ t ∈ Icc K L, r ≤ f' t)
    (hconv : ∀ t ∈ Icc K L, 0 ≤ f'' t) :
    ‖∫ t in (0 : ℝ)..L, exp ((f t : ℂ) * I)‖ ≤ K + 2 / r := by
  let g (t : ℝ) := exp ((f t : ℂ) * I)
  have hg : Continuous g := ((continuous_ofReal.comp hf).mul continuous_const).cexp
  have hnorm {B : ℝ} (hB : 0 ≤ B) : ‖∫ t in (0 : ℝ)..B, g t‖ ≤ B := by
    simpa [abs_of_nonneg hB] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := B) (C := 1)
        (f := g) (fun t _ => (norm_exp_ofReal_mul_I (f t)).le)
  rcases le_or_gt L K with hLK | hLK
  · have hq : 0 ≤ 2 / r := by positivity
    linarith [(hnorm hL).trans hLK]
  · have hb := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos hLK.le hd hdd hcont
      (fun t ht => hr.trans_le (hpos t ht)) hconv
    have htail : ‖∫ t in K..L, g t‖ ≤ 2 / r := hb.trans
      (div_le_div_of_nonneg_left (by norm_num) hr (hpos K ⟨le_rfl, hLK.le⟩))
    -- fold the local integrand `g`
    change ‖∫ t in (0 : ℝ)..L, g t‖ ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 K)
      (hg.intervalIntegrable K L)]
    exact (norm_add_le _ _).trans (add_le_add (hnorm hK) htail)

private def quarticPhase (c a b t : ℝ) : ℝ := c * t ^ 4 + a * t ^ 2 + b * t

private def quarticPhaseDerivative (c a b t : ℝ) : ℝ := 4 * c * t ^ 3 + 2 * a * t + b

private def quarticPhaseSecondDerivative (c a t : ℝ) : ℝ := 12 * c * t ^ 2 + 2 * a

private theorem hasDerivAt_quarticPhase (c a b t : ℝ) :
    HasDerivAt (quarticPhase c a b) (quarticPhaseDerivative c a b t) t := by
  have h := ((((hasDerivAt_id t).pow 4).const_mul c).add
    (((hasDerivAt_id t).pow 2).const_mul a)).add ((hasDerivAt_id t).const_mul b)
  convert h using 1
  · rfl
  · norm_num [quarticPhaseDerivative]; ring

private theorem hasDerivAt_quarticPhaseDerivative (c a b t : ℝ) :
    HasDerivAt (quarticPhaseDerivative c a b) (quarticPhaseSecondDerivative c a t) t := by
  have h := ((((hasDerivAt_id t).pow 3).const_mul (4 * c)).add
    ((hasDerivAt_id t).const_mul (2 * a))).add_const b
  convert h using 1
  · rfl
  · norm_num [quarticPhaseSecondDerivative]; ring

private theorem continuous_quarticPhase (c a b : ℝ) : Continuous (quarticPhase c a b) := by
  unfold quarticPhase
  fun_prop

private theorem continuous_quarticPhaseSecondDerivative (c a : ℝ) :
    Continuous (quarticPhaseSecondDerivative c a) := by
  unfold quarticPhaseSecondDerivative
  fun_prop

private theorem norm_symmetric_quartic_le {c a b L B : ℝ}
    (hpos : ∀ d ∈ ({b, -b} : Set ℝ), ‖∫ t in (0 : ℝ)..L,
      exp ((quarticPhase c a d t : ℂ) * I)‖ ≤ B) :
    ‖∫ t in -L..L, exp ((quarticPhase c a b t : ℂ) * I)‖ ≤ 2 * B := by
  let g (d t : ℝ) := exp ((quarticPhase c a d t : ℂ) * I)
  have hg (d : ℝ) : Continuous (g d) :=
    ((continuous_ofReal.comp (continuous_quarticPhase c a d)).mul continuous_const).cexp
  have he (t : ℝ) : g b (-t) = g (-b) t := by
    have hp : quarticPhase c a b (-t) = quarticPhase c a (-b) t := by
      unfold quarticPhase
      ring
    simp only [g, hp]
  have hsym : (∫ t in -L..(0 : ℝ), g b t) = ∫ t in 0..L, g (-b) t := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (f := g b), neg_zero]
    simp_rw [he]
  -- fold the local integrand `g`
  change ‖∫ t in -L..L, g b t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hg b).intervalIntegrable (-L) 0)
    ((hg b).intervalIntegrable 0 L)]
  refine (norm_add_le _ _).trans ?_
  rw [hsym, two_mul]
  exact add_le_add (hpos (-b) (by simp)) (hpos b (by simp))

/-- The monic quartic oscillatory integral is bounded independently of the cutoff, with a bound
that is locally uniform in the quadratic and linear coefficients. -/
theorem norm_intervalIntegral_exp_quartic_le (a b K : ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hK : 1 + 2 * |a| + |b| ≤ K) :
    ‖∫ t in -L..L, exp (((t ^ 4 + a * t ^ 2 + b * t : ℝ) : ℂ) * I)‖ ≤ 2 * K + 4 := by
  have h₁ : 1 ≤ K := by linarith [abs_nonneg a, abs_nonneg b]
  have hs : ‖∫ t in -L..L, exp ((quarticPhase 1 a b t : ℂ) * I)‖ ≤ 2 * (K + 2) := by
    apply norm_symmetric_quartic_le
    intro d hd
    have hdabs : |d| = |b| := by
      rcases hd with hd | hd
      · rw [hd]
      · rw [show d = -b from hd, abs_neg]
    have hpos (t : ℝ) (ht : t ∈ Icc K L) : 1 ≤ quarticPhaseDerivative 1 a d t := by
      have ht₁ := h₁.trans ht.1
      have ht₀ := zero_le_one.trans ht₁
      have ha : -t ≤ 2 * a := by linarith [neg_abs_le a, abs_nonneg b, ht.1]
      have hd' : -t ≤ d := by linarith [neg_abs_le d, hdabs, abs_nonneg a, ht.1]
      have hmul := mul_le_mul_of_nonneg_right ha ht₀
      have ht₂ : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
      have ht₃ : t ^ 2 ≤ t ^ 3 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht₁)]
      unfold quarticPhaseDerivative
      linarith
    have hconv (t : ℝ) (ht : t ∈ Icc K L) : 0 ≤ quarticPhaseSecondDerivative 1 a t := by
      have ht₁ := h₁.trans ht.1
      have ht₀ := zero_le_one.trans ht₁
      have ha : -t ≤ 2 * a := by linarith [neg_abs_le a, abs_nonneg b, ht.1]
      have ht₂ : t ≤ t ^ 2 := by nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
      unfold quarticPhaseSecondDerivative
      linarith
    simpa using norm_intervalIntegral_exp_mul_I_le_add_of_deriv_pos_tail
      (zero_le_one.trans h₁) hL zero_lt_one (continuous_quarticPhase 1 a d)
      (fun t _ => hasDerivAt_quarticPhase 1 a d t)
      (fun t _ => hasDerivAt_quarticPhaseDerivative 1 a d t)
      (continuous_quarticPhaseSecondDerivative 1 a).continuousOn hpos hconv
  simpa only [quarticPhase, one_mul, mul_add, show (2 : ℝ) * 2 = 4 by norm_num] using hs

/-- A quartic phase with nonnegative quartic coefficient and positive quadratic coefficient
has uniformly small exponential integral once two tails start beyond a cutoff where the
quadratic contribution dominates its linear term. -/
theorem norm_intervalIntegral_exp_quartic_le_of_tail
    {c a b K L r : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 0 ≤ L) (hr : 0 < r)
    (hbound : r + |b| ≤ 2 * a * K) :
    ‖∫ t in -L..L, exp (((c * t ^ 4 + a * t ^ 2 + b * t : ℝ) : ℂ) * I)‖ ≤ 2 * (K + 2 / r) := by
  apply norm_symmetric_quartic_le
  intro d hd
  have hdabs : |d| = |b| := by
    rcases hd with hd | hd
    · rw [hd]
    · rw [show d = -b from hd, abs_neg]
  refine norm_intervalIntegral_exp_mul_I_le_add_of_deriv_pos_tail hK hL hr
    (continuous_quarticPhase c a d)
    (fun t _ => hasDerivAt_quarticPhase c a d t)
    (fun t _ => hasDerivAt_quarticPhaseDerivative c a d t)
    (continuous_quarticPhaseSecondDerivative c a).continuousOn ?_ ?_
  · intro t ht
    have ht₀ := hK.trans ht.1
    have hmul := mul_le_mul_of_nonneg_left ht.1 (show 0 ≤ 2 * a by positivity)
    have hcubic : 0 ≤ 4 * c * t ^ 3 := by positivity
    have hd' := neg_abs_le d
    unfold quarticPhaseDerivative
    linarith
  · intro t _
    unfold quarticPhaseSecondDerivative
    positivity

end Complex
