/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.AngerWeber.IntegralAndSeries
public import DLMF.Airy.Scorer.ShiftedMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import DLMFMathlib.Analysis.Analytic.RealSaddleMap
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order

/-!
# The uniform Anger–Scorer cubic transition

Olver, *Asymptotics and Special Functions*, Chapter 9, §§12–13,
pp. 352–360, synopsis O-9.14. The canonical associated Anger function is
used directly. The even centered Scorer moments retain the positive error majorant.

The exact increasing cubic coordinate has an analytic inverse germ at every saddle,
including the coalesced endpoint. Mathlib's Taylor factorization and analytic inverse
function theorem give the endpoint germ; `Real.exists_analytic_saddle_map` matches
nondegenerate saddles. The inverse Jacobian therefore has its convergent Taylor series.
-/

public noncomputable section
open Set Complex Filter
open scoped Topology
namespace DLMF.Struve.ScorerTransition

/-- The original hyperbolic phase. Olver, Chapter 9, §12, pp. 352–354. -/
@[expose]
def phase (a t : ℝ) : ℝ := (Real.cosh a)⁻¹ * Real.sinh t - t

/-- The nonnegative cubic saddle parameter, for a≥0. Olver §12. -/
@[expose]
def zeta (a : ℝ) : ℝ := (3 / 2 * (a - Real.tanh a)) ^ (2 / 3 : ℝ)

/-- The increasing inverse on the two sides of the cubic saddle.
Olver, Chapter 9, §12, pp. 352–354. -/
@[expose]
def inverse (a w : ℝ) : ℝ :=
  if w ≤ Real.sqrt (zeta a) then
    Function.invFunOn (phase a) (Icc 0 a) (w ^ 3 / 3 - zeta a * w)
  else Function.invFunOn (phase a) (Ici a) (w ^ 3 / 3 - zeta a * w)

/-- The coefficients are the actual inverse-Jacobian derivatives. Right
endpoint derivatives cover the cubic coalescence a=0. Olver §12. -/
@[expose]
def coefficient (s : ℕ) (a : ℝ) : ℝ :=
  iteratedDerivWithin s (derivWithin (inverse a) (Ici 0))
    (Ici 0) (Real.sqrt (zeta a)) / s.factorial

/-- The defining original phase. -/
theorem phase_def (a t : ℝ) : phase a t = (Real.cosh a)⁻¹ * Real.sinh t - t := rfl

/-- The defining cubic saddle parameter. -/
theorem zeta_def (a : ℝ) : zeta a = (3 / 2 * (a - Real.tanh a)) ^ (2 / 3 : ℝ) := rfl

/-- The defining branches of the cubic inverse. -/
theorem inverse_def (a w : ℝ) : inverse a w =
    if w ≤ Real.sqrt (zeta a) then
      Function.invFunOn (phase a) (Icc 0 a) (w ^ 3 / 3 - zeta a * w)
    else Function.invFunOn (phase a) (Ici a) (w ^ 3 / 3 - zeta a * w) := rfl

/-- The defining reversion coefficient. -/
theorem coefficient_def (s : ℕ) (a : ℝ) : coefficient s a =
    iteratedDerivWithin s (derivWithin (inverse a) (Ici 0))
      (Ici 0) (Real.sqrt (zeta a)) / s.factorial := rfl

/-- The exact increasing cubic coordinate, through the coalesced case a=0.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem inverse_spec {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ zeta a ∧ StrictMonoOn (inverse a) (Ici 0) ∧ inverse a 0 = 0 ∧
      inverse a (Real.sqrt (zeta a)) = a ∧
      ∀ w ≥ 0, phase a (inverse a w) = w ^ 3 / 3 - zeta a * w := by
  have hc : 0 < Real.cosh a := Real.cosh_pos a
  have hphase : phase a = fun t => (Real.cosh a)⁻¹ * Real.sinh t - t :=
    funext (phase_def a)
  have hD (t : ℝ) : HasDerivAt (phase a) ((Real.cosh a)⁻¹ * Real.cosh t - 1) t := by
    rw [hphase]
    simpa only [Pi.sub_def, id_eq] using
      ((Real.hasDerivAt_sinh t).const_mul (Real.cosh a)⁻¹).sub (hasDerivAt_id t)
  have hcont : Continuous (phase a) := by rw [hphase]; fun_prop
  have hanti : StrictAntiOn (phase a) (Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hD t).deriv]
    have hcos : Real.cosh t < Real.cosh a := Real.cosh_lt_cosh.mpr
      (by simpa only [abs_of_pos ht.1, abs_of_nonneg ha] using ht.2)
    have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr hc)
    rw [inv_mul_cancel₀ hc.ne'] at hm
    linarith
  have hmono : StrictMonoOn (phase a) (Ici a) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici a) hcont.continuousOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hD t).deriv]
    have hcos : Real.cosh a < Real.cosh t := Real.cosh_lt_cosh.mpr
      (by simpa only [abs_of_nonneg ha, abs_of_pos (ha.trans_lt ht), mem_Ioi] using ht)
    have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr hc)
    rw [inv_mul_cancel₀ hc.ne'] at hm
    linarith
  have hp0 : phase a 0 = 0 := by simp [phase_def]
  have hpa : phase a a = -(a - Real.tanh a) := by
    simp only [phase_def, Real.tanh_eq_sinh_div_cosh]
    ring
  have hgap : 0 ≤ a - Real.tanh a := by
    have hle := hanti.antitoneOn ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
    rw [hp0, hpa] at hle
    linarith
  have hz : 0 ≤ zeta a := by dsimp only [zeta]; positivity
  let r := Real.sqrt (zeta a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = zeta a := Real.sq_sqrt hz
  have hr3 : r ^ 3 = 3 / 2 * (a - Real.tanh a) := by
    dsimp only [r, zeta]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  let q : ℝ → ℝ := fun w => w ^ 3 / 3 - zeta a * w
  have hq0 : q 0 = 0 := by simp only [q, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_div, mul_zero, sub_zero]
  have hqr : q r = phase a a := by
    dsimp only [q]
    rw [← hr2, hpa]
    nlinarith [hr3]
  have hqcont : Continuous q := by dsimp only [q]; fun_prop
  have hqD (w : ℝ) : HasDerivAt q (w ^ 2 - zeta a) w := by
    convert (((hasDerivAt_id w).pow 3).div_const 3).sub
      ((hasDerivAt_id w).const_mul (zeta a)) using 1
    · funext t
      dsimp only [q, Pi.sub_apply, Pi.pow_apply, id_eq]
    · dsimp only [id_eq]
      ring
  have hqanti : StrictAntiOn q (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r) hqcont.continuousOn
    intro w hw
    rw [interior_Icc] at hw
    rw [(hqD w).deriv]
    nlinarith [sq_lt_sq₀ hw.1.le hr |>.mpr hw.2]
  have hqmono : StrictMonoOn q (Ici r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici r) hqcont.continuousOn
    intro w hw
    rw [interior_Ici] at hw
    rw [(hqD w).deriv]
    nlinarith [sq_lt_sq₀ hr (hr.trans_lt hw).le |>.mpr hw]
  have htop : Tendsto (phase a) atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun t : ℝ => t) _ tendsto_id
    have h := (Real.tendsto_mul_exp_add_div_pow_atTop ((Real.cosh a)⁻¹ / 2)
      (-(Real.cosh a)⁻¹ / 2) 1 (by positivity)).eventually (eventually_ge_atTop (2 : ℝ))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    simp only [pow_one] at ht
    have hratio := (le_div_iff₀ ht0).mp ht
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [phase_def]
    rw [Real.sinh_eq]
    have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hc.le)
    nlinarith [hratio, hm]
  have hleft (w : ℝ) (hw : w ∈ Icc 0 r) :
      ∃ t ∈ Icc 0 a, phase a t = q w := by
    have himg := hcont.continuousOn.image_Icc_of_antitoneOn ha hanti.antitoneOn
    have hmem : q w ∈ Icc (phase a a) (phase a 0) := by
      rw [← hqr, hp0, ← hq0]
      exact ⟨hqanti.antitoneOn hw ⟨hr, le_rfl⟩ hw.2,
        hqanti.antitoneOn ⟨le_rfl, hr⟩ hw hw.1⟩
    rw [← himg] at hmem
    exact hmem
  have hright (w : ℝ) (hw : r ≤ w) :
      ∃ t ∈ Ici a, phase a t = q w := by
    have himg := hcont.continuousOn.image_Ici_of_monotoneOn hmono.monotoneOn htop
    have hmem : q w ∈ Ici (phase a a) := by
      rw [← hqr]
      exact hqmono.monotoneOn (self_mem_Ici) hw hw
    rw [← himg] at hmem
    exact hmem
  have hleft_mem (w : ℝ) (hw : w ∈ Icc 0 r) : inverse a w ∈ Icc 0 a := by
    rw [inverse_def, ite_eq_left hw.2]
    exact Function.invFunOn_mem (hleft w hw)
  have hright_mem (w : ℝ) (hw : r < w) : inverse a w ∈ Ici a := by
    rw [inverse_def, ite_eq_right (not_le.mpr hw)]
    exact Function.invFunOn_mem (hright w hw.le)
  have hvalue (w : ℝ) (hw : 0 ≤ w) : phase a (inverse a w) = q w := by
    by_cases hwr : w ≤ r
    · rw [inverse_def, ite_eq_left hwr]
      exact Function.invFunOn_eq (hleft w ⟨hw, hwr⟩)
    · rw [inverse_def, ite_eq_right hwr]
      exact Function.invFunOn_eq (hright w (le_of_not_ge hwr))
  have hzero : inverse a 0 = 0 := by
    apply hanti.injOn (hleft_mem 0 ⟨le_rfl, hr⟩) ⟨le_rfl, ha⟩
    rw [hvalue 0 le_rfl, hq0, hp0]
  have hsaddle : inverse a r = a := by
    apply hanti.injOn (hleft_mem r ⟨hr, le_rfl⟩) ⟨ha, le_rfl⟩
    rw [hvalue r hr, hqr]
  refine ⟨hz, ?_, hzero, hsaddle, hvalue⟩
  intro u hu v hv huv
  by_cases hvr : v ≤ r
  · have hur : u ≤ r := huv.le.trans hvr
    apply (hanti.lt_iff_gt (hleft_mem v ⟨hv, hvr⟩) (hleft_mem u ⟨hu, hur⟩)).mp
    rw [hvalue v hv, hvalue u hu]
    exact hqanti ⟨hu, hur⟩ ⟨hv, hvr⟩ huv
  · have hrv : r < v := lt_of_not_ge hvr
    by_cases hur : u ≤ r
    · have hle : inverse a u ≤ a := (hleft_mem u ⟨hu, hur⟩).2
      have hlt : a < inverse a v := by
        apply (hmono.lt_iff_lt self_mem_Ici (hright_mem v hrv)).mp
        rw [← hqr, hvalue v hv]
        exact hqmono self_mem_Ici hrv.le hrv
      exact hle.trans_lt hlt
    · have hru : r < u := lt_of_not_ge hur
      apply (hmono.lt_iff_lt (hright_mem u hru) (hright_mem v hrv)).mp
      rw [hvalue u hu, hvalue v hv]
      exact hqmono hru.le hrv.le huv


/-- The coalesced hyperbolic saddle has a real analytic cubic inverse germ. -/
theorem exists_analytic_cubic_inverse_zero :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ w in 𝓝 0, phase 0 (g w) = w ^ 3 / 3 := by
  let F : ℝ → ℝ := fun t => Real.sinh t - t
  have hF : AnalyticAt ℝ F 0 := by dsimp only [F]; fun_prop
  have hd : deriv F = fun t => Real.cosh t - 1 := by
    funext t
    exact ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv
  have hd2 : deriv (deriv F) = Real.sinh := by
    rw [hd]
    funext t
    exact ((Real.hasDerivAt_cosh t).sub_const 1).deriv
  have hd3 : deriv (deriv (deriv F)) = Real.cosh := by
    rw [hd2]
    funext t
    exact (Real.hasDerivAt_sinh t).deriv
  have h0 : F 0 = 0 := by simp [F]
  have h1 : iteratedDeriv 1 F 0 = 0 := by rw [iteratedDeriv_one, hd]; simp
  have h2 : iteratedDeriv 2 F 0 = 0 := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hd2]
    exact Real.sinh_zero
  have h3 : iteratedDeriv 3 F 0 = 1 := by
    rw [show 3 = 2 + 1 by rfl, iteratedDeriv_succ',
      show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hd3]
    exact Real.cosh_zero
  obtain ⟨R, hR, he⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 4
  let H : ℝ → ℝ := fun t => 1 / 6 + t * R t
  have hH : AnalyticAt ℝ H 0 := by dsimp only [H]; fun_prop
  have hH0 : H 0 = 1 / 6 := by simp only [H, zero_mul, add_zero]
  have hfactor : ∀ᶠ t in 𝓝 0, F t = t ^ 3 * H t := by
    filter_upwards [he] with t ht
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      h0, h1, h2, h3, smul_eq_mul, mul_zero, add_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one] at ht
    dsimp only [H]
    linear_combination ht
  let U : ℝ → ℝ := fun t => t * Real.exp (Real.log (3 * H t) / 3)
  have hHpos : 0 < 3 * H 0 := by rw [hH0]; norm_num
  have hV : AnalyticAt ℝ (fun t => Real.exp (Real.log (3 * H t) / 3)) 0 := by
    have hlog : AnalyticAt ℝ (fun t => Real.log (3 * H t) / 3) 0 :=
      ((analyticAt_const.mul hH).log hHpos).div_const
    exact hlog.rexp'
  have hU : AnalyticAt ℝ U 0 := analyticAt_id.mul hV
  have hU0 : U 0 = 0 := by simp only [U, zero_mul]
  have hUd : HasDerivAt U (Real.exp (Real.log (3 * H 0) / 3)) 0 := by
    simpa only [U, Pi.mul_def, id_eq, zero_mul, one_mul, add_zero] using
      ((hasDerivAt_id (0 : ℝ)).mul hV.differentiableAt.hasDerivAt)
  have hdU : deriv U 0 ≠ 0 := by rw [hUd.deriv]; exact (Real.exp_pos _).ne'
  let g := hU.hasStrictDerivAt.localInverse U (deriv U 0) 0 hdU
  have hg : AnalyticAt ℝ g 0 := by simpa only [hU0] using hU.analyticAt_localInverse hdU
  have hg0 : g 0 = 0 := by
    have hleft := hU.hasStrictDerivAt.eventually_left_inverse hdU
    simpa only [hU0] using hleft.self_of_nhds
  have hright : ∀ᶠ w in 𝓝 (0 : ℝ), U (g w) = w := by
    simpa only [hU0] using hU.hasStrictDerivAt.eventually_right_inverse hdU
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg0] using hg.continuousAt.tendsto
  have hpos : ∀ᶠ t in 𝓝 0, 0 < 3 * H t :=
    (continuousAt_const.mul hH.continuousAt).eventually (lt_mem_nhds hHpos)
  refine ⟨g, hg, hg0, ?_⟩
  filter_upwards [hgt.eventually hfactor, hgt.eventually hpos, hright] with w hw hp hu
  have hcube : U (g w) ^ 3 = 3 * F (g w) := by
    dsimp only [U]
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show (3 : ℝ) * (Real.log (3 * H (g w)) / 3) =
      Real.log (3 * H (g w)) by ring, Real.exp_log hp, hw]
    ring
  rw [hu] at hcube
  rw [phase_def]
  simp only [Real.cosh_zero, inv_one, one_mul]
  dsimp only [F] at hcube
  linarith


/-- The inverse cubic coordinate has an analytic germ at the saddle, with a
right germ at the coalesced endpoint. -/
theorem exists_analytic_inverse_germ {a : ℝ} (ha : 0 ≤ a) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g (Real.sqrt (zeta a)) ∧
      inverse a =ᶠ[𝓝[Ici 0] (Real.sqrt (zeta a))] g := by
  obtain ⟨hz, hmi, hi0, hir, hiv⟩ := inverse_spec ha
  let r := Real.sqrt (zeta a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = zeta a := Real.sq_sqrt hz
  rcases eq_or_lt_of_le ha with rfl | ha0
  · have hz0 : zeta 0 = 0 := by simp [zeta_def, Real.tanh_eq_sinh_div_cosh]
    have hr0 : r = 0 := by dsimp only [r]; rw [hz0, Real.sqrt_zero]
    rw [show Real.sqrt (zeta 0) = 0 from hr0]
    obtain ⟨g, hg, _, he⟩ := exists_analytic_cubic_inverse_zero
    refine ⟨g, hg, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
    apply Real.sinh_sub_id_strictMono.injective
    have hv := hiv w hw0
    simp only [phase_def, Real.cosh_zero, inv_one, one_mul] at hw hv
    rw [hz0, zero_mul, sub_zero] at hv
    exact hv.trans hw.symm
  · have hc : 0 < Real.cosh a := Real.cosh_pos a
    have hphase : phase a = fun t => (Real.cosh a)⁻¹ * Real.sinh t - t :=
      funext (phase_def a)
    have hD (t : ℝ) : HasDerivAt (phase a) ((Real.cosh a)⁻¹ * Real.cosh t - 1) t := by
      rw [hphase]
      simpa only [Pi.sub_def, id_eq] using
        ((Real.hasDerivAt_sinh t).const_mul (Real.cosh a)⁻¹).sub (hasDerivAt_id t)
    have hcont : Continuous (phase a) := by rw [hphase]; fun_prop
    have hanti : StrictAntiOn (phase a) (Icc 0 a) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 a) hcont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(hD t).deriv]
      have hcos : Real.cosh t < Real.cosh a := Real.cosh_lt_cosh.mpr
        (by simpa only [abs_of_pos ht.1, abs_of_nonneg ha] using ht.2)
      have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr hc)
      rw [inv_mul_cancel₀ hc.ne'] at hm
      linarith
    have hmono : StrictMonoOn (phase a) (Ici a) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici a) hcont.continuousOn
      intro t ht
      rw [interior_Ici] at ht
      rw [(hD t).deriv]
      have hcos : Real.cosh a < Real.cosh t := Real.cosh_lt_cosh.mpr
        (by simpa only [abs_of_nonneg ha, abs_of_pos (ha.trans_lt ht), mem_Ioi] using ht)
      have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr hc)
      rw [inv_mul_cancel₀ hc.ne'] at hm
      linarith
    let q : ℝ → ℝ := fun w => w ^ 3 / 3 - zeta a * w
    have hqD (w : ℝ) : HasDerivAt q (w ^ 2 - zeta a) w := by
      convert (((hasDerivAt_id w).pow 3).div_const 3).sub
        ((hasDerivAt_id w).const_mul (zeta a)) using 1
      · funext t
        dsimp only [q, Pi.sub_apply, Pi.pow_apply, id_eq]
      · dsimp only [id_eq]
        ring
    have hq : AnalyticAt ℝ q r := by dsimp only [q]; fun_prop
    have hp : AnalyticAt ℝ (phase a) a := by rw [hphase]; fun_prop
    have hpd : deriv (phase a) a = 0 := by
      rw [(hD a).deriv, inv_mul_cancel₀ hc.ne', sub_self]
    have hqd : deriv q r = 0 := by rw [(hqD r).deriv, hr2, sub_self]
    have hpc : iteratedDeriv 2 (phase a) a = (Real.cosh a)⁻¹ * Real.sinh a := by
      have hd : deriv (phase a) = fun t => (Real.cosh a)⁻¹ * Real.cosh t - 1 :=
        funext fun t => (hD t).deriv
      rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hd]
      exact ((Real.hasDerivAt_cosh a).const_mul (Real.cosh a)⁻¹ |>.sub_const 1).deriv
    have hqc : iteratedDeriv 2 q r = 2 * r := by
      have hd : deriv q = fun w => w ^ 2 - zeta a := funext fun w => (hqD w).deriv
      rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hd]
      have he : HasDerivAt (fun w : ℝ => w ^ 2 - zeta a) (2 * r) r := by
        convert (((hasDerivAt_id r).pow 2).sub_const (zeta a)) using 1 <;> norm_num
      exact he.deriv
    have hrpos : 0 < r := by
      apply hr.lt_of_ne'
      intro he
      have hir' : inverse a r = a := hir
      rw [he, hi0] at hir'
      exact ha0.ne hir'
    have hpcpos : 0 < iteratedDeriv 2 (phase a) a := by
      rw [hpc]
      exact mul_pos (inv_pos.mpr hc) (Real.sinh_pos_iff.mpr ha0)
    let d := Real.sqrt (2 * r / iteratedDeriv 2 (phase a) a)
    have hdpos : 0 < d := Real.sqrt_pos.mpr (div_pos (by positivity) hpcpos)
    have hsecond : iteratedDeriv 2 (phase a) a * d ^ 2 = iteratedDeriv 2 q r := by
      rw [Real.sq_sqrt (div_pos (by positivity) hpcpos).le, hqc]
      field_simp
    obtain ⟨g, hg, hg0, hgd, he⟩ := Real.exists_analytic_saddle_map hp hq hpd hqd
      hpcpos.ne' hdpos.ne' hsecond
    have hqr : q r = phase a a := by
      have hi : phase a (inverse a r) = q r := hiv r hr
      have hri : inverse a r = a := hir
      rw [hri] at hi
      exact hi.symm
    have hsign : ∀ᶠ w in 𝓝 r, SignType.sign (g w - a) = SignType.sign (w - r) := by
      apply eventually_nhdsWithin_sign_eq_of_deriv_pos
      · rw [(hgd.sub_const a).deriv]
        exact hdpos
      · rw [hg0, sub_self]
    have hgrpos : 0 < g r := by rw [hg0]; exact ha0
    have hgpos : ∀ᶠ w in 𝓝 r, 0 < g w :=
      hg.continuousAt.eventually (lt_mem_nhds hgrpos)
    refine ⟨g, hg, ?_⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      hsign.filter_mono nhdsWithin_le_nhds, hgpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hsw hgw hw0
    have heq : phase a (inverse a w) = phase a (g w) := by
      rw [hiv w hw0]
      dsimp only [q] at hw hqr
      linarith [hw, hqr]
    have hipos : 0 ≤ inverse a w := by
      calc
        0 = inverse a 0 := hi0.symm
        _ ≤ inverse a w := hmi.monotoneOn self_mem_Ici hw0 hw0
    by_cases hwr : w ≤ r
    · have hiupper : inverse a w ≤ a := by
        calc
          inverse a w ≤ inverse a r := hmi.monotoneOn hw0 hr hwr
          _ = a := hir
      have hgupper : g w ≤ a := by
        apply sub_nonpos.mp
        apply sign_nonpos_iff.mp
        rw [hsw]
        exact sign_nonpos_iff.mpr (sub_nonpos.mpr hwr)
      exact hanti.injOn ⟨hipos, hiupper⟩ ⟨hgw.le, hgupper⟩ heq
    · have hrl : r ≤ w := (lt_of_not_ge hwr).le
      have hilower : a ≤ inverse a w := by
        calc
          a = inverse a r := hir.symm
          _ ≤ inverse a w := hmi.monotoneOn hr hw0 hrl
      have hglower : a ≤ g w := by
        apply sub_nonneg.mp
        apply sign_nonneg_iff.mp
        rw [hsw]
        exact sign_nonneg_iff.mpr (sub_nonneg.mpr hrl)
      exact hmono.injOn hilower hglower heq


/-- The inverse Jacobian is given by its convergent local Taylor series.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem hasSum_inverse_jacobian {a : ℝ} (ha : 0 ≤ a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ≥ 0, |w - Real.sqrt (zeta a)| < ε →
      HasSum (fun s : ℕ => coefficient s a * (w - Real.sqrt (zeta a)) ^ s)
        (derivWithin (inverse a) (Ici 0) w) := by
  obtain ⟨g, hg, heq⟩ := exists_analytic_inverse_germ ha
  let r := Real.sqrt (zeta a)
  have hr : r ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
  have hder : derivWithin (inverse a) (Ici 0) =ᶠ[𝓝[Ici 0] r] deriv g := by
    filter_upwards [heq.derivWithin,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hgw hw0
    exact hw.trans (hgw.differentiableAt.derivWithin (uniqueDiffOn_Ici 0 w hw0))
  have hder0 : derivWithin (inverse a) (Ici 0) r = deriv g r :=
    hder.eq_of_nhdsWithin hr
  have hcoeff (n : ℕ) : coefficient n a = iteratedDeriv n (deriv g) r / n.factorial := by
    rw [coefficient_def, hder.iteratedDerivWithin_eq hder0,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hg.deriv.contDiffAt hr]
  have hseries : ∀ᶠ w in 𝓝 r, HasSum (fun n : ℕ =>
      coefficient n a * (w - r) ^ n) (deriv g w) := by
    filter_upwards [hg.deriv.hasFPowerSeriesAt.eventually_hasSum_sub] with w hw
    simpa only [hcoeff, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hw
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
    (hseries.and (eventually_nhdsWithin_iff.mp hder))
  refine ⟨ε, hε, ?_⟩
  intro w hw hdist
  have ht := he (by simpa only [Real.dist_eq] using hdist)
  rw [ht.2 hw]
  exact ht.1


/-- Each reversion coefficient is continuous at coalescence.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem continuousOn_coefficient (s : ℕ) : ContinuousOn (coefficient s) (Ici 0) := by
  sorry

/-- The even-N centered Scorer expansion is uniform on the entire nonnegative
a-axis and for every positive nu. Olver, Chapter 9, §§12–13, pp. 352–360. -/
theorem exists_uniform_remainder_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 ≤ a → ∀ ν : ℝ, 0 < ν →
      ‖angerA (-(ν : ℂ)) ((ν / Real.cosh a : ℝ) : ℂ) -
        ((∑ s ∈ Finset.range N, coefficient s a * ν ^ (-((s : ℝ) + 1) / 3) *
          DLMF.Airy.ShiftedScorerMoment.value s (ν ^ (2 / 3 : ℝ) * zeta a) : ℝ) : ℂ)‖ ≤
        C * (1 + zeta a) ^ (((N : ℝ) + 1) / 4) * ν ^ (-((N : ℝ) + 1) / 3) *
          DLMF.Airy.ShiftedScorerMoment.value N (ν ^ (2 / 3 : ℝ) * zeta a) := by
  sorry

end DLMF.Struve.ScorerTransition
