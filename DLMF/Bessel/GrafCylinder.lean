/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.Bessel.Basic.LogarithmicCalculus
import DLMF.Bessel.Basic.RegularizedSeries
import DLMFMathlib.Analysis.Complex.PowerSeriesOperations
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Graf's addition theorem for logarithmic cylinder functions

The addition kernel for the logarithmic lifts of J, Y and the two Hankel functions
has a Taylor expansion in two shifts of norm less than one. Grouping by the
difference of the Taylor indices gives the integer-order Bessel factors in Graf's
addition theorem (DLMF 10.23.7).
-/

noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology NNReal ENNReal

namespace DLMF.Bessel.Graf

/-- The angular exponential associated with the two logarithmic shifts. -/
private def phase (μ p q : ℂ) : ℂ := exp (μ / 2 * (log (1 + p) - log (1 + q)))

/-- The lifted cylinder argument after the two shifts. -/
private def argument (w p q : ℂ) : ℂ := w + (log (1 + p) + log (1 + q)) / 2

/-- The normalized cylinder kernel in the two shift variables. -/
private def product (C : ℂ → ℂ → ℂ) (μ w p q : ℂ) : ℂ :=
  phase μ p q * C μ (argument w p q)

/-- The ordinary cylinder families with the same order recurrences. -/
private def families : Set (ℂ → ℂ → ℂ) :=
  {besselJOnLog, besselYOnLog, hankelH1OnLog, hankelH2OnLog}

/-- The principal logarithm is analytic at `1 + p` for `‖p‖ < 1`. -/
private lemma one_add_mem_slitPlane_of_norm_lt_one {p : ℂ} (hp : ‖p‖ < 1) :
    1 + p ∈ slitPlane := by
  left
  rw [Complex.add_re, Complex.one_re]
  linarith only [hp, abs_le.mp (Complex.abs_re_le_norm p) |>.1]

/-- The shifted argument is nonzero inside the unit disc. -/
private lemma one_add_ne_zero_of_norm_lt_one {p : ℂ} (hp : ‖p‖ < 1) : 1 + p ≠ 0 :=
  slitPlane_ne_zero (one_add_mem_slitPlane_of_norm_lt_one hp)

/-- The derivative of the logarithmic shift. -/
private lemma hasDerivAt_log_one_add {p : ℂ} (hp : ‖p‖ < 1) :
    HasDerivAt (fun z : ℂ => log (1 + z)) (1 + p)⁻¹ p := by
  simpa only [id_eq, one_div] using ((hasDerivAt_id p).const_add 1).clog
    (one_add_mem_slitPlane_of_norm_lt_one hp)

/-- The elementary prefactors accompanying the downward order shift. -/
private lemma mul_phase_exp_argument_div_left {μ w p q : ℂ} (hp : ‖p‖ < 1) :
    phase μ p q * exp (argument w p q) / (1 + p) = exp w * phase (μ - 1) p q := by
  have h : (1 + p)⁻¹ = exp (-log (1 + p)) := by
    rw [exp_neg, exp_log (one_add_ne_zero_of_norm_lt_one hp)]
  rw [div_eq_mul_inv, h, phase, phase, argument, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The elementary prefactors accompanying the upward order shift. -/
private lemma mul_phase_exp_argument_div_right {μ w p q : ℂ} (hq : ‖q‖ < 1) :
    phase μ p q * exp (argument w p q) / (1 + q) = exp w * phase (μ + 1) p q := by
  have h : (1 + q)⁻¹ = exp (-log (1 + q)) := by
    rw [exp_neg, exp_log (one_add_ne_zero_of_norm_lt_one hq)]
  rw [div_eq_mul_inv, h, phase, phase, argument, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  ring

/-- The lowering recurrence for the logarithmic derivative. -/
private lemma cylinder_logarithmic_derivative_left {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ v : ℂ) :
    μ * C μ v + exp v / 2 * (C (μ - 1) v - C (μ + 1) v) = exp v * C (μ - 1) v := by
  have h := (cylinderOnLog_recurrences μ v C hC).1
  rw [exp_neg] at h
  field_simp [exp_ne_zero v] at h ⊢
  linear_combination -h

/-- The raising recurrence for the logarithmic derivative. -/
private lemma cylinder_logarithmic_derivative_right {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ v : ℂ) :
    -(μ * C μ v) + exp v / 2 * (C (μ - 1) v - C (μ + 1) v) = -exp v * C (μ + 1) v := by
  have h := (cylinderOnLog_recurrences μ v C hC).1
  rw [exp_neg] at h
  field_simp [exp_ne_zero v] at h ⊢
  linear_combination h

/-- Differentiation in the first shift lowers the cylinder order. -/
private lemma hasDerivAt_product_left {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {p q : ℂ} (hp : ‖p‖ < 1) :
    HasDerivAt (fun x => product C μ w x q) (exp w / 2 * product C (μ - 1) w p q) p := by
  have hlog := hasDerivAt_log_one_add hp
  have harg := ((hlog.add_const (log (1 + q))).div_const 2).const_add w
  have hphase := (((hlog.sub_const (log (1 + q))).const_mul (μ / 2)).cexp)
  have hc := (cylinderOnLog_recurrences μ (argument w p q) C hC).2.comp p harg
  refine (hphase.mul hc).congr_deriv ?_
  have hleft := cylinder_logarithmic_derivative_left hC μ (argument w p q)
  have hphase' := mul_phase_exp_argument_div_left (μ := μ) (w := w) (q := q) hp
  calc
    _ = phase μ p q / (1 + p) / 2 *
        (μ * C μ (argument w p q) + exp (argument w p q) / 2 *
          (C (μ - 1) (argument w p q) - C (μ + 1) (argument w p q))) := by
      change phase μ p q * (μ / 2 * (1 + p)⁻¹) * C μ (argument w p q) +
        phase μ p q * ((exp (argument w p q) / 2 *
          (C (μ - 1) (argument w p q) - C (μ + 1) (argument w p q))) * ((1 + p)⁻¹ / 2)) = _
      ring
    _ = _ := by
      rw [hleft, product]
      linear_combination C (μ - 1) (argument w p q) / 2 * hphase'

/-- Differentiation in the second shift raises the cylinder order. -/
private lemma hasDerivAt_product_right {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {p q : ℂ} (hq : ‖q‖ < 1) :
    HasDerivAt (product C μ w p) (-(exp w / 2) * product C (μ + 1) w p q) q := by
  have hlog := hasDerivAt_log_one_add hq
  have harg := ((hlog.const_add (log (1 + p))).div_const 2).const_add w
  have hphase := (((hlog.const_sub (log (1 + p))).const_mul (μ / 2)).cexp)
  have hc := (cylinderOnLog_recurrences μ (argument w p q) C hC).2.comp q harg
  refine (hphase.mul hc).congr_deriv ?_
  have hright := cylinder_logarithmic_derivative_right hC μ (argument w p q)
  have hphase' := mul_phase_exp_argument_div_right (μ := μ) (w := w) (p := p) hq
  calc
    _ = phase μ p q / (1 + q) / 2 *
        (-(μ * C μ (argument w p q)) + exp (argument w p q) / 2 *
          (C (μ - 1) (argument w p q) - C (μ + 1) (argument w p q))) := by
      change phase μ p q * (μ / 2 * (-(1 + q)⁻¹)) * C μ (argument w p q) +
        phase μ p q * ((exp (argument w p q) / 2 *
          (C (μ - 1) (argument w p q) - C (μ + 1) (argument w p q))) * ((1 + q)⁻¹ / 2)) = _
      ring
    _ = _ := by
      rw [hright, product]
      linear_combination -(C (μ + 1) (argument w p q) / 2) * hphase'

/-- The normalized kernel at zero shifts is the original cylinder function. -/
private lemma product_zero_zero (C : ℂ → ℂ → ℂ) (μ w : ℂ) :
    product C μ w 0 0 = C μ w := by simp [product, phase, argument]

/-- Repeated differentiation in the first shift lowers the order repeatedly. -/
private lemma iteratedDeriv_product_left {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {p q : ℂ} (hp : ‖p‖ < 1) (m : ℕ) :
    iteratedDeriv m (fun x => product C μ w x q) p =
      (exp w / 2) ^ m * product C (μ - m) w p q := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv m (fun x => product C μ w x q) =ᶠ[𝓝 p]
          (fun x => (exp w / 2) ^ m * product C (μ - m) w x q) := by
        filter_upwards [isOpen_lt continuous_norm continuous_const |>.eventually_mem hp]
          with x hx
        exact ih (p := x) hx
      rw [he.deriv_eq]
      have hd := ((hasDerivAt_product_left hC (μ - m) w (q := q) hp).const_mul
        ((exp w / 2) ^ m)).deriv
      rw [hd, Nat.cast_succ, show μ - ((m : ℂ) + 1) = μ - m - 1 by ring, pow_succ]
      ring

/-- Repeated differentiation in the second shift raises the order repeatedly. -/
private lemma iteratedDeriv_product_right {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {p q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    iteratedDeriv n (product C μ w p) q =
      (-(exp w / 2)) ^ n * product C (μ + n) w p q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv n (product C μ w p) =ᶠ[𝓝 q]
          (fun x => (-(exp w / 2)) ^ n * product C (μ + n) w p x) := by
        filter_upwards [isOpen_lt continuous_norm continuous_const |>.eventually_mem hq]
          with x hx
        exact ih (q := x) hx
      rw [he.deriv_eq]
      have hd := ((hasDerivAt_product_right hC (μ + n) w (p := p) hq).const_mul
        ((-(exp w / 2)) ^ n)).deriv
      rw [hd, Nat.cast_succ, ← add_assoc, pow_succ]
      ring

/-- The shifted cylinder kernel is continuous on the open bidisc. -/
private lemma continuousOn_product {C : ℂ → ℂ → ℂ} (hC : C ∈ families) (μ w : ℂ) :
    ContinuousOn (fun pq : ℂ × ℂ => product C μ w pq.1 pq.2)
      (Metric.ball 0 1 ×ˢ Metric.ball 0 1) := by
  intro pq hpq
  have hp : ‖pq.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hpq.1
  have hq : ‖pq.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hpq.2
  have hp' : ContinuousAt (fun x : ℂ × ℂ => 1 + x.1) pq :=
    continuousAt_const.add continuousAt_fst
  have hq' : ContinuousAt (fun x : ℂ × ℂ => 1 + x.2) pq :=
    continuousAt_const.add continuousAt_snd
  have hlp : ContinuousAt log (1 + pq.1) :=
    (Complex.hasDerivAt_log (one_add_mem_slitPlane_of_norm_lt_one hp)).continuousAt
  have hlq : ContinuousAt log (1 + pq.2) :=
    (Complex.hasDerivAt_log (one_add_mem_slitPlane_of_norm_lt_one hq)).continuousAt
  have ha : ContinuousAt (fun x : ℂ × ℂ => log (1 + x.1)) pq :=
    ContinuousAt.comp' (f := fun x : ℂ × ℂ => 1 + x.1) (x := pq) hlp hp'
  have hb : ContinuousAt (fun x : ℂ × ℂ => log (1 + x.2)) pq :=
    ContinuousAt.comp' (f := fun x : ℂ × ℂ => 1 + x.2) (x := pq) hlq hq'
  have harg : ContinuousAt (fun x : ℂ × ℂ => argument w x.1 x.2) pq :=
    ((ha.add hb).div_const 2).const_add w
  have hph : ContinuousAt (fun x : ℂ × ℂ => phase μ x.1 x.2) pq :=
    ((ha.sub hb).const_mul (μ / 2)).cexp
  have hF : ContinuousAt (C μ) (argument w pq.1 pq.2) :=
    (cylinderOnLog_recurrences μ (argument w pq.1 pq.2) C hC).2.continuousAt
  have hc : ContinuousAt (fun x : ℂ × ℂ => C μ (argument w x.1 x.2)) pq :=
    ContinuousAt.comp (x := pq) hF harg
  exact (hph.mul hc).continuousWithinAt

/-- The coefficient of a pair of Taylor indices obtained from the two order shifts. -/
private def coefficient (C : ℂ → ℂ → ℂ) (μ w : ℂ) (m n : ℕ) : ℂ :=
  ((exp w / 2) ^ m / (m.factorial : ℂ)) * ((-(exp w / 2)) ^ n / (n.factorial : ℂ)) *
    C (μ - m + n) w

/-- Cauchy estimates on a smaller closed bidisc bound the Taylor coefficients. -/
private lemma exists_coefficient_bound {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m n : ℕ, ‖coefficient C μ w m n‖ ≤ B / r ^ m / r ^ n := by
  let S := Metric.closedBall (0 : ℂ) r
  have hS : S ⊆ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr₁
  have hCompact : IsCompact (S ×ˢ S) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont := (continuousOn_product hC μ w).mono (Set.prod_mono hS hS)
  obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  have hx : (0 : ℂ) ∈ S := Metric.mem_closedBall_self hr.le
  have hn {p : ℂ} (hp : p ∈ S) : ‖p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hS hp
  have hd {p : ℂ} (hp : p ∈ Metric.sphere 0 r) : p ∈ S := Metric.sphere_subset_closedBall hp
  have ha (m : ℕ) (q : ℂ) (hq : q ∈ S) :
      ‖(exp w / 2) ^ m / (m.factorial : ℂ) * product C (μ - m) w 0 q‖ ≤ max B 0 / r ^ m := by
    have hc : DifferentiableOn ℂ (fun x => product C μ w x q) S := fun p hp =>
      (hasDerivAt_product_left hC μ w (q := q) (hn hp)).differentiableAt.differentiableWithinAt
    have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr
      ((hc.mono Metric.closure_ball_subset_closedBall).diffContOnCl)
      (fun p hp => (hB (p, q) ⟨hd hp, hq⟩).trans (le_max_left B 0))
    rw [iteratedDeriv_product_left hC μ w (q := q) (hn hx)] at ht
    have hm : 0 < (m.factorial : ℝ) := by positivity
    rw [div_mul_eq_mul_div, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
    exact ht.trans_eq (by ring)
  intro m n
  let c := (exp w / 2) ^ m / (m.factorial : ℂ)
  have hf : DifferentiableOn ℂ (fun q => c * product C (μ - m) w 0 q) S := fun q hq =>
    let h := (hasDerivAt_product_right hC (μ - m) w (p := 0) (hn hq)).const_mul c
    h.differentiableAt.differentiableWithinAt
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ((hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl) (fun q hq => ha m q (hd hq))
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_product_right hC (μ - m) w (p := 0) (hn hx), product_zero_zero] at ht
  have hnfac : 0 < (n.factorial : ℝ) := by positivity
  have he : coefficient C μ w m n =
      (c * ((-(exp w / 2)) ^ n * C (μ - m + n) w)) / (n.factorial : ℂ) := by
    unfold coefficient c
    ring
  rw [he, norm_div, Complex.norm_natCast, div_le_iff₀ hnfac]
  exact ht.trans_eq (by ring)

/-- The absolutely convergent two-variable Taylor expansion of the normalized kernel. -/
private lemma hasSum_product {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w : ℂ) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    HasSum (fun mn : ℕ × ℕ => coefficient C μ w mn.1 mn.2 * (p ^ mn.1 * q ^ mn.2))
      (product C μ w p q) := by
  obtain ⟨r, hr, hr₁⟩ := exists_between (max_lt hp hq)
  have hr0 : 0 < r := (norm_nonneg p).trans_lt ((le_max_left _ _).trans_lt hr)
  let R : ℝ≥0 := ⟨r, hr0.le⟩
  have hR : 0 < R := hr0
  have hpR : ‖p‖ < (R : ℝ) := (le_max_left _ _).trans_lt hr
  have hqR : ‖q‖ < (R : ℝ) := (le_max_right _ _).trans_lt hr
  have hS {x : ℂ} (hx : x ∈ Metric.closedBall 0 R) : ‖x‖ < 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hr' : (R : ℝ) = r := rfl
    rw [hr'] at hx
    exact hx.trans_lt hr₁
  obtain ⟨B, _hB, hV⟩ := exists_coefficient_bound hC μ w hr0 hr₁
  have hpB := summable_geometric_of_lt_one (div_nonneg (norm_nonneg p) hr0.le)
    ((div_lt_one hr0).2 hpR)
  have hqB := summable_geometric_of_lt_one (div_nonneg (norm_nonneg q) hr0.le)
    ((div_lt_one hr0).2 hqR)
  let f (mn : ℕ × ℕ) := coefficient C μ w mn.1 mn.2 * (p ^ mn.1 * q ^ mn.2)
  have hf : Summable f := by
    have h := (hpB.mul_of_nonneg hqB (fun _ => by positivity) (fun _ => by positivity)).mul_left B
    refine Summable.of_norm_bounded h fun mn => ?_
    unfold f
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    refine (mul_le_mul_of_nonneg_right (hV mn.1 mn.2) (by positivity)).trans_eq ?_
    rw [div_pow, div_pow]
    ring
  have hrow (m : ℕ) : HasSum (fun n => f (m, n))
      ((exp w / 2) ^ m / (m.factorial : ℂ) * p ^ m * product C (μ - m) w 0 q) := by
    have hD : DifferentiableOn ℂ (product C (μ - m) w 0) (Metric.closedBall 0 R) := fun x hx =>
      let h := hasDerivAt_product_right hC (μ - m) w (p := 0) (hS hx)
      h.differentiableAt.differentiableWithinAt
    have hTaylor := hD.hasSum_taylor_of_closedBall hR hqR
    simp only [zero_add] at hTaylor
    have h := hTaylor.mul_left
      ((exp w / 2) ^ m / (m.factorial : ℂ) * p ^ m)
    refine h.congr_fun fun n => ?_
    rw [iteratedDeriv_product_right hC (μ - m) w (p := 0) (q := 0) (by simp), product_zero_zero]
    unfold f coefficient
    ring
  have hcol : HasSum (fun m : ℕ =>
      (exp w / 2) ^ m / (m.factorial : ℂ) * p ^ m * product C (μ - m) w 0 q)
      (product C μ w p q) := by
    have hD : DifferentiableOn ℂ (fun x => product C μ w x q) (Metric.closedBall 0 R) := fun x hx =>
      (hasDerivAt_product_left hC μ w (q := q) (hS hx)).differentiableAt.differentiableWithinAt
    have hTaylor := hD.hasSum_taylor_of_closedBall hR hpR
    simp only [zero_add] at hTaylor
    refine hTaylor.congr_fun fun m => ?_
    rw [iteratedDeriv_product_left hC μ w (q := q) (by simp) m]
    ring
  have h := (hf.hasSum.prod_fiberwise hrow).unique hcol
  exact h ▸ hf.hasSum

/-- The entire factorial series for the integer-order Bessel factor. -/
private lemma hasSum_besselJ_nat (m : ℕ) (v : ℂ) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (v / 2) ^ (2 * n + m) /
      ((n.factorial : ℂ) * ((n + m).factorial : ℂ))) (besselJ (m : ℂ) v) := by
  rw [besselJ_eq_regularized, Complex.cpow_natCast]
  have h := (hasSum_regularized0F1 ((m : ℂ) + 1) (-(v ^ 2 / 4))).mul_left ((v / 2) ^ m)
  refine h.congr_fun fun n => ?_
  have hΓ : Gamma ((m : ℂ) + 1 + n) = ((n + m).factorial : ℂ) := by
    rw [show (m : ℂ) + 1 + n = ((n + m : ℕ) : ℂ) + 1 by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial (n + m)
  have hpow : (-(v ^ 2 / 4)) ^ n = (-1 : ℂ) ^ n * (v / 2) ^ (2 * n) := by
    rw [show -(v ^ 2 / 4) = -(v / 2) ^ 2 by ring, neg_pow, ← pow_mul]
  rw [regularizedHGFunCoeff_empty, hΓ, hpow, pow_add]
  ring

/-- The difference of the Taylor indices and their minimum parameterize each pair. -/
private def differenceIndices : (ℤ × ℕ) ≃ (ℕ × ℕ) where
  toFun kn := (kn.2 + (-kn.1).toNat, kn.2 + kn.1.toNat)
  invFun mn := ((mn.2 : ℤ) - mn.1, min mn.1 mn.2)
  left_inv := by
    rintro ⟨k, j⟩
    change (((j + k.toNat : ℕ) : ℤ) - (j + (-k).toNat : ℕ),
      min (j + (-k).toNat) (j + k.toNat)) = (k, j)
    congr 1 <;> omega
  right_inv := by
    rintro ⟨m, n⟩
    change (min m n + (-((n : ℤ) - m)).toNat, min m n + ((n : ℤ) - m).toNat) = (m, n)
    congr 1 <;> omega

/-- The first Graf shift at the real angular parameter. -/
private def leftShift (w v : ℂ) (t : ℝ) : ℂ := v / exp w * exp (2 * I * t)

/-- The second Graf shift at the real angular parameter. -/
private def rightShift (w v : ℂ) (t : ℝ) : ℂ := v / exp w * exp (-(2 * I * t))

/-- The two-variable Taylor term at the Graf shifts. -/
private def shiftedTerm (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (mn : ℕ × ℕ) : ℂ :=
  coefficient C μ w mn.1 mn.2 * (leftShift w v t ^ mn.1 * rightShift w v t ^ mn.2)

/-- The first angular factor preserves the shift norm. -/
private lemma norm_leftShift (w v : ℂ) (t : ℝ) : ‖leftShift w v t‖ = ‖v / exp w‖ := by
  rw [leftShift, norm_mul]
  have he : ‖exp (2 * I * t)‖ = 1 := by
    rw [show 2 * I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [he, mul_one]

/-- The second angular factor preserves the shift norm. -/
private lemma norm_rightShift (w v : ℂ) (t : ℝ) : ‖rightShift w v t‖ = ‖v / exp w‖ := by
  rw [rightShift, norm_mul]
  have he : ‖exp (-(2 * I * t))‖ = 1 := by
    rw [show -(2 * I * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  rw [he, mul_one]

/-- Grouping the angular phase of a Taylor term by the index difference. -/
private lemma shiftedTerm_eq (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (m n : ℕ) :
    shiftedTerm C μ w v t (m, n) =
      C (μ - m + n) w *
        ((-1 : ℂ) ^ n * (v / 2) ^ (m + n) / ((m.factorial : ℂ) * (n.factorial : ℂ))) *
        exp (-(2 * I * ((n : ℂ) - m) * t)) := by
  have hp : exp w / 2 * leftShift w v t = v / 2 * exp (2 * I * t) := by
    unfold leftShift
    field_simp [exp_ne_zero w]
  have hq : -(exp w / 2) * rightShift w v t = -(v / 2) * exp (-(2 * I * t)) := by
    unfold rightShift
    field_simp [exp_ne_zero w]
  have he : exp (2 * I * (t : ℂ)) ^ m * exp (-(2 * I * (t : ℂ))) ^ n =
      exp (-(2 * I * ((n : ℂ) - m) * t)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  calc
    _ = C (μ - m + n) w *
        (((exp w / 2 * leftShift w v t) ^ m * (-(exp w / 2) * rightShift w v t) ^ n) /
          ((m.factorial : ℂ) * (n.factorial : ℂ))) := by
      unfold shiftedTerm coefficient
      simp only [mul_pow, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [hp, hq, mul_pow, mul_pow, neg_pow, pow_add, ← he]
      ring

/-- The Laurent mode of the Graf expansion with integer-order Bessel factor. -/
private def grafTerm (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * C (μ + k) w * besselJ (k : ℂ) v * exp (-(2 * I * k * t))

/-- Summing the fiber of a nonnegative difference gives its Graf mode. -/
private lemma hasSum_shiftedTerm_fiber_nonneg (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (k : ℕ) :
    HasSum (fun n => shiftedTerm C μ w v t (differenceIndices (k, n))) (grafTerm C μ w v t k) := by
  have hg := hasSum_besselJ_nat k v
  have h := (hg.mul_left ((-1 : ℂ) ^ k * C (μ + k) w)).mul_right
    (exp (-(2 * I * (k : ℂ) * t)))
  unfold grafTerm
  rw [Int.cast_natCast, zpow_natCast]
  refine h.congr_fun fun n => ?_
  have hd : differenceIndices ((k : ℤ), n) = (n, n + k) := by
    change (n + (-(k : ℤ)).toNat, n + (k : ℤ).toNat) = (n, n + k)
    rw [Int.toNat_of_nonpos (by omega), add_zero, Int.toNat_natCast]
  rw [hd, shiftedTerm_eq, Nat.cast_add, pow_add,
    show (μ - n + ((n : ℂ) + k)) = μ + k by ring,
    show (n : ℂ) + k - n = k by ring,
    show n + (n + k) = 2 * n + k by omega]
  ring

/-- Negative differences use the parity of integer-order Bessel J. -/
private lemma hasSum_shiftedTerm_fiber_nonpos (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (k : ℕ) :
    HasSum (fun n => shiftedTerm C μ w v t (differenceIndices (-(k : ℤ), n)))
      (grafTerm C μ w v t (-(k : ℤ))) := by
  have hg := hasSum_besselJ_nat k v
  have h := (hg.mul_left (C (μ - k) w)).mul_right (exp (-(2 * I * (-(k : ℂ)) * t)))
  unfold grafTerm
  have hJ : besselJ (-(k : ℂ)) v = (-1 : ℂ) ^ (k : ℤ) * besselJ (k : ℂ) v := by
    simpa only [Int.cast_neg, Int.cast_natCast] using Complex.besselJ_neg_int (k : ℤ) v
  rw [Int.cast_neg, Int.cast_natCast, hJ, zpow_neg, ← sub_eq_add_neg]
  have ht : (-1 : ℂ) ^ (k : ℤ) ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have he : ((-1 : ℂ) ^ (k : ℤ))⁻¹ * C (μ - k) w *
      ((-1 : ℂ) ^ (k : ℤ) * besselJ (k : ℂ) v) = C (μ - k) w * besselJ (k : ℂ) v := by
    field_simp [ht]
  rw [he]
  refine h.congr_fun fun n => ?_
  have hd : differenceIndices (-(k : ℤ), n) = (n + k, n) := by
    change (n + (-(-(k : ℤ))).toNat, n + (-(k : ℤ)).toNat) = (n + k, n)
    rw [neg_neg, Int.toNat_natCast, Int.toNat_of_nonpos (by omega), add_zero]
  rw [hd, shiftedTerm_eq, Nat.cast_add,
    show (μ - ((n : ℂ) + k) + n) = μ - k by ring,
    show (n : ℂ) - (n + k) = -k by ring,
    show n + k + n = 2 * n + k by omega]
  ring

/-- Each fiber of the index difference sums to its Graf mode. -/
private lemma hasSum_shiftedTerm_fiber (C : ℂ → ℂ → ℂ) (μ w v : ℂ) (t : ℝ) (k : ℤ) :
    HasSum (fun n => shiftedTerm C μ w v t (differenceIndices (k, n))) (grafTerm C μ w v t k) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    exact hasSum_shiftedTerm_fiber_nonneg C μ w v t k
  · obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = -(l : ℤ) := ⟨(-k).toNat, by omega⟩
    exact hasSum_shiftedTerm_fiber_nonpos C μ w v t l

/-- Graf's addition theorem on the logarithmic argument plane, with shifts
`v / exp w * exp (±2 i t)`. -/
private lemma hasSum_grafTerm {C : ℂ → ℂ → ℂ} (hC : C ∈ families)
    (μ w v : ℂ) (t : ℝ) (hv : ‖v / exp w‖ < 1) :
    HasSum (grafTerm C μ w v t) (product C μ w (leftShift w v t) (rightShift w v t)) := by
  have hp : ‖leftShift w v t‖ < 1 := norm_leftShift w v t ▸ hv
  have hq : ‖rightShift w v t‖ < 1 := norm_rightShift w v t ▸ hv
  have h : HasSum (shiftedTerm C μ w v t) (product C μ w (leftShift w v t) (rightShift w v t)) :=
    hasSum_product hC μ w hp hq
  have h' := (differenceIndices.hasSum_iff).2 h
  exact h'.prod_fiberwise (hasSum_shiftedTerm_fiber C μ w v t)

end DLMF.Bessel.Graf
