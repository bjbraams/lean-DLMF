/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.AngerWeber.IntegralAndSeries
public import DLMF.Airy.Scorer.ShiftedMoments
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import DLMFMathlib.Analysis.Analytic.RealSaddleMap
import DLMFMathlib.Analysis.Analytic.PartialDerivatives
import DLMFMathlib.Analysis.Complex.AnalyticCubicCoordinates
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.JointImplicitFunction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The uniform Anger–Scorer cubic transition

Olver, *Asymptotics and Special Functions*, Chapter 9, §§12–13,
pp. 352–360. The canonical associated Anger function is
used directly. The even centered Scorer moments retain the positive error majorant.

The exact increasing cubic coordinate has an analytic inverse germ at every saddle,
including the coalesced endpoint. Mathlib's Taylor factorization and analytic inverse
function theorem give the endpoint germ; `Real.exists_analytic_saddle_map` matches
nondegenerate saddles. The inverse Jacobian therefore has its convergent Taylor series.
Jointly analytic quadratic coordinates away from zero and cubic coordinates at zero
give continuity of the reversion coefficients.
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

/-- Derivative of the real hyperbolic phase. -/
private theorem hasDerivAt_phase (a t : ℝ) :
    HasDerivAt (phase a) ((Real.cosh a)⁻¹ * Real.cosh t - 1) t := by
  rw [funext (phase_def a)]
  simpa only [Pi.sub_def, id_eq] using
    ((Real.hasDerivAt_sinh t).const_mul (Real.cosh a)⁻¹).sub (hasDerivAt_id t)

/-- The phase decreases strictly from zero to the saddle. -/
private theorem strictAntiOn_phase {a : ℝ} (ha : 0 ≤ a) : StrictAntiOn (phase a) (Icc 0 a) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 a)
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phase a t).continuousAt).continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_phase a t).deriv]
  have hcos : Real.cosh t < Real.cosh a := Real.cosh_lt_cosh.mpr
    (by simpa only [abs_of_pos ht.1, abs_of_nonneg ha] using ht.2)
  have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr (Real.cosh_pos a))
  rw [inv_mul_cancel₀ (Real.cosh_pos a).ne'] at hm
  linarith

/-- The phase increases strictly to the right of the saddle. -/
private theorem strictMonoOn_phase {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn (phase a) (Ici a) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici a)
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phase a t).continuousAt).continuousOn
    fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_phase a t).deriv]
  have hcos : Real.cosh a < Real.cosh t := Real.cosh_lt_cosh.mpr
    (by simpa only [abs_of_nonneg ha, abs_of_pos (ha.trans_lt ht), mem_Ioi] using ht)
  have hm := mul_lt_mul_of_pos_left hcos (inv_pos.mpr (Real.cosh_pos a))
  rw [inv_mul_cancel₀ (Real.cosh_pos a).ne'] at hm
  linarith

/-- The exact increasing cubic coordinate, through the coalesced case a=0.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem inverse_spec {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ zeta a ∧ StrictMonoOn (inverse a) (Ici 0) ∧ inverse a 0 = 0 ∧
      inverse a (Real.sqrt (zeta a)) = a ∧
      ∀ w ≥ 0, phase a (inverse a w) = w ^ 3 / 3 - zeta a * w := by
  have hc : 0 < Real.cosh a := Real.cosh_pos a
  have hcont : Continuous (phase a) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_phase a t).continuousAt
  have hanti := strictAntiOn_phase ha
  have hmono := strictMonoOn_phase ha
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
    have hanti := strictAntiOn_phase ha0.le
    have hmono := strictMonoOn_phase ha0.le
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
      rw [(hasDerivAt_phase a a).deriv, inv_mul_cancel₀ hc.ne', sub_self]
    have hqd : deriv q r = 0 := by rw [(hqD r).deriv, hr2, sub_self]
    have hpc : iteratedDeriv 2 (phase a) a = (Real.cosh a)⁻¹ * Real.sinh a := by
      have hd : deriv (phase a) = fun t => (Real.cosh a)⁻¹ * Real.cosh t - 1 :=
        funext fun t => (hasDerivAt_phase a t).deriv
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


/-! ### Parameter dependence at the saddle -/

/-- An analytic representative of the inverse computes each coefficient by differentiation. -/
private theorem coefficient_eq_of_eventuallyEq_analytic {a : ℝ} {g : ℝ → ℝ}
    (hg : AnalyticAt ℝ g (Real.sqrt (zeta a)))
    (heq : inverse a =ᶠ[𝓝[Ici 0] (Real.sqrt (zeta a))] g) (n : ℕ) :
    coefficient n a = iteratedDeriv (n + 1) g (Real.sqrt (zeta a)) / n.factorial := by
  let r := Real.sqrt (zeta a)
  have hr : r ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
  have hder : derivWithin (inverse a) (Ici 0) =ᶠ[𝓝[Ici 0] r] deriv g := by
    filter_upwards [heq.derivWithin,
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hgw hw0
    exact hw.trans (hgw.differentiableAt.derivWithin (uniqueDiffOn_Ici 0 w hw0))
  have hder0 : derivWithin (inverse a) (Ici 0) r = deriv g r := hder.eq_of_nhdsWithin hr
  rw [coefficient_def, hder.iteratedDerivWithin_eq hder0,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hg.deriv.contDiffAt hr,
    iteratedDeriv_succ']

/-- The phase equation and the side of the saddle uniquely determine the inverse coordinate. -/
private theorem inverse_eq_of_phase_eq {a t w : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (hphase : phase a t = w ^ 3 / 3 - zeta a * w)
    (hside : SignType.sign (t - a) = SignType.sign (w - Real.sqrt (zeta a))) :
    inverse a w = t := by
  obtain ⟨-, hm, h0, hr, hp⟩ := inverse_spec ha
  have hir : 0 ≤ inverse a w := h0 ▸ hm.monotoneOn self_mem_Ici hw hw
  have he := (hp w hw).trans hphase.symm
  by_cases hwr : w ≤ Real.sqrt (zeta a)
  · have hip := (hm.monotoneOn hw (Real.sqrt_nonneg _) hwr).trans_eq hr
    have htp : t ≤ a := by
      apply sub_nonpos.mp
      rw [← sign_nonpos_iff, hside, sign_nonpos_iff]
      exact sub_nonpos.mpr hwr
    exact (strictAntiOn_phase ha).injOn ⟨hir, hip⟩ ⟨ht, htp⟩ he
  · have hip := hr.symm.trans_le (hm.monotoneOn (Real.sqrt_nonneg _) hw (le_of_not_ge hwr))
    have htp : a ≤ t := by
      apply sub_nonneg.mp
      rw [← sign_nonneg_iff, hside, sign_nonneg_iff]
      exact sub_nonneg.mpr (le_of_not_ge hwr)
    exact (strictMonoOn_phase ha).injOn hip htp he


/-- Analytic factorizations of the hyperbolic functions near zero. -/
private theorem exists_sinh_cosh_factors :
    ∃ H E : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ E 0 ∧ H 0 = 1 / 2 ∧
      (∀ᶠ u in 𝓝 0, Real.cosh u - 1 = u ^ 2 * H u) ∧
      ∀ᶠ u in 𝓝 0, Real.sinh u - u = u ^ 3 * E u := by
  let f : ℝ → ℝ := fun u => Real.cosh u - 1
  let g : ℝ → ℝ := fun u => Real.sinh u - u
  have hf : AnalyticAt ℝ f 0 := by dsimp only [f]; fun_prop
  have hg : AnalyticAt ℝ g 0 := by dsimp only [g]; fun_prop
  have hf₀ : f 0 = 0 := by simp [f]
  have hg₀ : g 0 = 0 := by simp [g]
  have hf' : deriv f = Real.sinh := funext fun u => (Real.hasDerivAt_cosh u).sub_const 1 |>.deriv
  have hg' : deriv g = f := funext fun u => ((Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)).deriv
  have hf₁ : iteratedDeriv 1 f 0 = 0 := by rw [iteratedDeriv_one, hf']; simp
  have hg₁ : iteratedDeriv 1 g 0 = 0 := by rwa [iteratedDeriv_one, hg']
  have hf₂ : iteratedDeriv 2 f 0 = 1 := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hf',
      (Real.hasDerivAt_sinh 0).deriv, Real.cosh_zero]
  have hg₂ : iteratedDeriv 2 g 0 = 0 := by
    rw [show 2 = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hg', hf', Real.sinh_zero]
  obtain ⟨R, hR, hRf⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 3
  obtain ⟨E, hE, hEg⟩ := hg.exists_eventuallyEq_sum_add_pow_mul 3
  let H : ℝ → ℝ := fun u => 1 / 2 + u * R u
  refine ⟨H, E, by dsimp [H]; fun_prop, hE, by simp [H], ?_, ?_⟩
  · filter_upwards [hRf] with u hu
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hf₀, hf₁, hf₂, smul_eq_mul, mul_zero, add_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_mul, Nat.cast_one] at hu
    dsimp only [H]
    norm_num at hu
    linear_combination hu
  · filter_upwards [hEg] with u hu
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hg₀, hg₁, hg₂, smul_eq_mul, mul_zero, add_zero] using hu

/-- The hyperbolic tangent lies below the identity on the positive ray. -/
private theorem tanh_lt_of_pos {a : ℝ} (ha : 0 < a) : Real.tanh a < a := by
  have h := strictAntiOn_phase ha.le ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha
  simp only [phase_def, Real.sinh_zero, mul_zero, sub_zero, Real.tanh_eq_sinh_div_cosh] at h ⊢
  rw [inv_mul_eq_div] at h
  linarith

/-- The saddle radius is analytic at positive parameters. -/
private theorem analyticAt_saddleRadius {a : ℝ} (ha : 0 < a) :
    AnalyticAt ℝ (fun x => Real.sqrt (zeta x)) a := by
  let D : ℝ → ℝ := fun x => 3 / 2 * (x - Real.tanh x)
  have ht : AnalyticAt ℝ Real.tanh a := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact
      ((by fun_prop : AnalyticAt ℝ Real.sinh a).div (by fun_prop : AnalyticAt ℝ Real.cosh a)
        (Real.cosh_pos a).ne')
  have hD : AnalyticAt ℝ D a := by dsimp [D]; fun_prop
  have hpos : 0 < D a := mul_pos (by norm_num) (sub_pos.mpr (tanh_lt_of_pos ha))
  refine (((hD.log hpos).div_const (c := (3 : ℝ))).rexp').congr ?_
  filter_upwards [hD.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
  rw [Real.sqrt_eq_rpow, zeta_def, ← Real.rpow_mul hx.le,
    show (2 / 3 : ℝ) * (1 / 2) = 1 / 3 by norm_num, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- Cubic relation between the saddle radius and the critical phase value. -/
private theorem saddleRadius_cube {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (zeta a) ^ 3 = 3 / 2 * (a - Real.tanh a) := by
  have hgap : 0 ≤ a - Real.tanh a := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp [Real.tanh_eq_sinh_div_cosh]
    · exact sub_nonneg.mpr (tanh_lt_of_pos ha').le
  dsimp only [zeta]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Existence of a jointly analytic centered inverse near a positive saddle. -/
private theorem exists_centered_inverse_near_positive {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ G : ℝ × ℝ → ℝ, AnalyticAt ℝ G (a₀, 0) ∧
      ∀ᶠ a in 𝓝 a₀, inverse a =ᶠ[𝓝[Ici 0] (Real.sqrt (zeta a))]
        fun w => G (a, w - Real.sqrt (zeta a)) := by
  obtain ⟨H, E, hH, hE, hH₀, hcosh, hsinh⟩ := exists_sinh_cosh_factors
  let A : ℝ × ℝ → ℝ := fun p => Real.tanh p.1 * H p.2 + p.2 * E p.2
  let U : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp (Real.log (A p) / 2)
  let r : ℝ → ℝ := fun a => Real.sqrt (zeta a)
  let B : ℝ × ℝ → ℝ := fun p => r p.1 + p.2 / 3
  let V : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp (Real.log (B p) / 2)
  have hta : AnalyticAt ℝ Real.tanh a₀ := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact
      ((by fun_prop : AnalyticAt ℝ Real.sinh a₀).div (by fun_prop : AnalyticAt ℝ Real.cosh a₀)
        (Real.cosh_pos a₀).ne')
  have hA : AnalyticAt ℝ A (a₀, 0) := ((hta.comp_of_eq analyticAt_fst rfl).mul
    (hH.comp_of_eq analyticAt_snd rfl)).add
    (analyticAt_snd.mul (hE.comp_of_eq analyticAt_snd rfl))
  have hApos : 0 < A (a₀, 0) := by
    simp only [A, hH₀, zero_mul, add_zero, Real.tanh_eq_sinh_div_cosh]
    exact mul_pos (div_pos (Real.sinh_pos_iff.mpr ha₀) (Real.cosh_pos a₀)) (by norm_num)
  have hr : AnalyticAt ℝ r a₀ := analyticAt_saddleRadius ha₀
  have hB : AnalyticAt ℝ B (a₀, 0) :=
    (hr.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.div_const (c := 3))
  have hr₀ : 0 < r a₀ := by
    have hgap := sub_pos.mpr (tanh_lt_of_pos ha₀)
    exact Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hBpos : 0 < B (a₀, 0) := by simpa [B] using hr₀
  have hexA : AnalyticAt ℝ (fun p => Real.exp (Real.log (A p) / 2)) (a₀, 0) :=
    analyticAt_rexp.comp_of_eq (((analyticAt_log hApos).comp hA).div_const) rfl
  have hexB : AnalyticAt ℝ (fun p => Real.exp (Real.log (B p) / 2)) (a₀, 0) :=
    analyticAt_rexp.comp_of_eq (((analyticAt_log hBpos).comp hB).div_const) rfl
  have hU : AnalyticAt ℝ U (a₀, 0) := analyticAt_snd.mul hexA
  have hV : AnalyticAt ℝ V (a₀, 0) := analyticAt_snd.mul hexB
  have hU₀ : U (a₀, 0) = 0 := by simp [U]
  have hV₀ : V (a₀, 0) = 0 := by simp [V]
  have hUd : HasDerivAt (fun x : ℝ => U (a₀, x)) (Real.exp (Real.log (A (a₀, 0)) / 2)) 0 := by
    have hA' : AnalyticAt ℝ (fun x : ℝ => A (a₀, x)) 0 :=
      hA.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hR := ((hA'.log hApos).div_const (c := (2 : ℝ))).rexp'.differentiableAt.hasDerivAt
    simpa only [U, Pi.mul_def, id_eq, zero_mul, one_mul, add_zero] using
      (hasDerivAt_id (0 : ℝ)).mul hR
  let hdu := hU.hasStrictFDerivAt
  have huinv := hU.isInvertible_fderiv_inr_of_deriv_ne_zero (by
    rw [hUd.deriv]
    exact (Real.exp_pos _).ne')
  let u := hdu.jointImplicitFunctionOfProdDomain huinv
  have hu : AnalyticAt ℝ u (a₀, 0) := by
    simpa [u, hdu, hU₀] using hdu.analyticAt_jointImplicitFunctionOfProdDomain huinv hU
  have hu₀ : u (a₀, 0) = 0 := by
    simpa [u, hdu, hU₀] using hdu.jointImplicitFunctionOfProdDomain_apply_self huinv
  have hUu : ∀ᶠ p in 𝓝 (a₀, 0), U (p.1, u p) = p.2 := by
    simpa [u, hdu, hU₀] using hdu.eventually_apply_jointImplicitFunctionOfProdDomain huinv
  let W : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, V p)
  have hW : AnalyticAt ℝ W (a₀, 0) := analyticAt_fst.prod hV
  have hW₀ : W (a₀, 0) = (a₀, 0) := Prod.ext rfl hV₀
  let X : ℝ × ℝ → ℝ := fun p => u (W p)
  have hX : AnalyticAt ℝ X (a₀, 0) := hu.comp_of_eq hW hW₀
  have hX₀ : X (a₀, 0) = 0 := by simp [X, hW₀, hu₀]
  let G : ℝ × ℝ → ℝ := fun p => p.1 + X p
  have hG : AnalyticAt ℝ G (a₀, 0) := analyticAt_fst.add hX
  have hG₀ : G (a₀, 0) = a₀ := by simp [G, hX₀]
  have hsign {p : ℝ × ℝ} (h : U (p.1, X p) = V p) :
      SignType.sign (G p - p.1) = SignType.sign p.2 := by
    have he := congrArg SignType.sign h
    simpa [U, V, G, sign_mul, sign_pos (Real.exp_pos _)] using he
  have hWlim : Tendsto W (𝓝 (a₀, 0)) (𝓝 (a₀, 0)) := by
    simpa only [hW₀] using hW.continuousAt.tendsto
  have hQ : ∀ᶠ p : ℝ × ℝ in 𝓝 (a₀, 0),
      0 < p.1 ∧ 0 < G p ∧ SignType.sign (G p - p.1) = SignType.sign p.2 ∧
        phase p.1 (G p) = (r p.1 + p.2) ^ 3 / 3 - zeta p.1 * (r p.1 + p.2) := by
    have hXlim : Tendsto X (𝓝 (a₀, 0)) (𝓝 0) := by
      simpa only [hX₀] using hX.continuousAt.tendsto
    have hXa : Tendsto (fun p : ℝ × ℝ => (p.1, X p)) (𝓝 (a₀, 0)) (𝓝 (a₀, 0)) := by
      simpa only [hX₀] using (continuousAt_fst.prodMk hX.continuousAt).tendsto
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ha₀),
      hG.continuousAt.eventually (hG₀ ▸ lt_mem_nhds ha₀),
      hWlim.eventually hUu, hXlim.eventually hcosh, hXlim.eventually hsinh,
      hXa.eventually (hA.continuousAt.eventually (lt_mem_nhds hApos)),
      hB.continuousAt.eventually (lt_mem_nhds hBpos)] with p hpa hpg hUV hcos hsin ha hb
    have hUV' : U (p.1, X p) = V p := hUV
    refine ⟨hpa, hpg, hsign hUV', ?_⟩
    have hp : phase p.1 (G p) - phase p.1 p.1 = (X p) ^ 2 * A (p.1, X p) := by
      dsimp only [G, A, phase]
      rw [Real.sinh_add, Real.tanh_eq_sinh_div_cosh]
      have hn := (Real.cosh_pos p.1).ne'
      field_simp
      linear_combination Real.sinh p.1 * hcos + Real.cosh p.1 * hsin
    have huSq : U (p.1, X p) ^ 2 = (X p) ^ 2 * A (p.1, X p) := by
      dsimp only [U]
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) = 2 by rfl]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (Real.log (A (p.1, X p)) / 2) = _ by ring, Real.exp_log ha]
    have hvSq : V p ^ 2 = p.2 ^ 2 * B p := by
      dsimp only [V]
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * (Real.log (B p) / 2) = _ by ring, Real.exp_log hb]
    have hUVSq := congrArg (fun x : ℝ => x ^ 2) hUV'
    rw [huSq, hvSq] at hUVSq
    obtain ⟨hz, -, -, hir, hphase⟩ := inverse_spec hpa.le
    have hrr : r p.1 ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
    have hrq := hphase _ hrr
    rw [hir] at hrq
    have hrSq : r p.1 ^ 2 = zeta p.1 := Real.sq_sqrt hz
    dsimp only [B] at hUVSq
    linear_combination hp + hrq + hUVSq - p.2 * hrSq
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hQ
  refine ⟨G, hG, ?_⟩
  filter_upwards [Metric.ball_mem_nhds a₀ hε] with a ha
  have hshift : Tendsto (fun w : ℝ => w - r a) (𝓝 (r a)) (𝓝 0) := by
    have hs : ContinuousAt (fun w : ℝ => w - r a) (r a) := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hs.tendsto
  have hnear := hshift.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw₀
  have hb : dist (a, w - r a) (a₀, 0) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp ha, Metric.mem_ball.mp hw⟩
  obtain ⟨ha', hg', hsg, hp'⟩ := hball hb
  simp only [add_sub_cancel] at hp'
  exact inverse_eq_of_phase_eq ha'.le hg'.le hw₀ hp' hsg

/-- Each transition coefficient is continuous at positive parameters. -/
private theorem continuousAt_coefficient_of_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (n : ℕ) :
    ContinuousAt (coefficient n) a₀ := by
  obtain ⟨G, hG, hGe⟩ := exists_centered_inverse_near_positive ha₀
  let H : ℝ → ℝ := fun a => iteratedDeriv (n + 1) (fun v => G (a, v)) 0 / n.factorial
  have hpair : AnalyticAt ℝ (fun a : ℝ => (a, (0 : ℝ))) a₀ := analyticAt_id.prod analyticAt_const
  have hH : ContinuousAt H a₀ := by
    have hg := AnalyticAt.iteratedDeriv_second (T := fun a v => G (a, v)) hG (n + 1)
    exact ((hg.comp_of_eq hpair rfl).div_const (c := (n.factorial : ℝ))).continuousAt
  refine hH.congr ?_
  filter_upwards [hGe, hpair.continuousAt.tendsto.eventually hG.eventually_analyticAt] with a he hg
  let r := Real.sqrt (zeta a)
  have hshift : AnalyticAt ℝ (fun w : ℝ => (a, w - r)) r :=
    analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
  have hga : AnalyticAt ℝ (fun w : ℝ => G (a, w - r)) r :=
    hg.comp_of_eq hshift (by simp)
  rw [coefficient_eq_of_eventuallyEq_analytic hga he]
  -- unfold `r` and expose the composition with `w ↦ w - r` for the rewrite below
  change H a = iteratedDeriv (n + 1) (fun w => (fun v => G (a, v)) (w - r)) r / _
  have hh := congrFun (iteratedDeriv_comp_sub_const (f := fun v => G (a, v))
    (n := n + 1) (s := r)) r
  rw [sub_self] at hh
  rw [hh]



/-- Complex extension of the hyperbolic phase. -/
private def complexPhase (a t : ℂ) : ℂ := (Complex.cosh a)⁻¹ * Complex.sinh t - t

/-- The complex phase restricts to the real phase. -/
private theorem complexPhase_ofReal (a t : ℝ) :
    complexPhase (a : ℂ) (t : ℂ) = (phase a t : ℂ) := by
  simp [complexPhase, phase_def]

/-- The complex phase is odd in the integration variable. -/
private theorem complexPhase_neg (a t : ℂ) : complexPhase a (-t) = -complexPhase a t := by
  simp only [complexPhase, Complex.sinh_neg]
  ring

/-- Derivative of the complex phase. -/
private theorem hasDerivAt_complexPhase (a t : ℂ) :
    HasDerivAt (complexPhase a) ((Complex.cosh a)⁻¹ * Complex.cosh t - 1) t := by
  rw [show complexPhase a = fun t => (Complex.cosh a)⁻¹ * Complex.sinh t - t from rfl]
  simpa only [Pi.sub_def, id_eq] using
    ((Complex.hasDerivAt_sinh t).const_mul (Complex.cosh a)⁻¹).sub (hasDerivAt_id t)

/-- Existence of a normalized analytic inverse giving the cubic normal form near the origin. -/
private theorem exists_normalized_complex_inverse :
    ∃ T : ℂ → ℂ → ℂ, ∃ Z C : ℂ → ℂ,
      AnalyticAt ℂ (fun p : ℂ × ℂ => T p.1 p.2) (0, 0) ∧ T 0 0 = 0 ∧
      0 < (deriv (T 0) 0).re ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), complexPhase p.1 (T p.1 p.2) =
        p.2 ^ 3 / 3 - Z p.1 * p.2 + C p.1 := by
  have hp : AnalyticAt ℂ (fun p : ℂ × ℂ => complexPhase p.1 p.2) (0, 0) := by
    have hc : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.cosh p.1) (0, 0) :=
      Complex.analyticAt_cosh.comp_of_eq analyticAt_fst rfl
    have hs : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.sinh p.2) (0, 0) :=
      Complex.analyticAt_sinh.comp_of_eq analyticAt_snd rfl
    exact ((hc.inv (by simp)).mul hs).sub analyticAt_snd
  have hf : deriv (complexPhase 0) = fun t => Complex.cosh t - 1 :=
    funext fun t => by simpa using (hasDerivAt_complexPhase 0 t).deriv
  have hs : deriv (deriv (complexPhase 0)) = Complex.sinh := by
    rw [hf]
    exact funext fun t => ((Complex.hasDerivAt_cosh t).sub_const 1).deriv
  have hfirst : deriv (complexPhase 0) 0 = 0 := by simp [hf]
  have hsecond : iteratedDeriv 2 (complexPhase 0) 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hs]
    exact Complex.sinh_zero
  have hthird : iteratedDeriv 3 (complexPhase 0) 0 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, show (2 : ℕ) = 1 + 1 by rfl,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hs,
      (Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero]
  obtain ⟨ε, hε, S, ζ, C, hS, -, -, hS₀, -, -, hscale, hEq⟩ :=
    Complex.exists_analytic_cubic_saddle_coordinates hp hfirst hsecond
      (by rw [hthird]; exact one_ne_zero)
  rw [hthird, one_mul] at hscale
  let d : ℂ := deriv (S 0) 0
  have hd : d ≠ 0 := fun h => by simp [d, h] at hscale
  let ρ : ℝ := Real.exp (Real.log 2 / 3)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₃ : ρ ^ 3 = 2 := by
    dsimp only [ρ]
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, show (3 : ℝ) * (Real.log 2 / 3) = _ by ring,
      Real.exp_log (by norm_num)]
  let η : ℂ := (ρ : ℂ) / d
  have hη : η ^ 3 = 1 := by
    dsimp only [η]
    rw [div_pow, ← Complex.ofReal_pow, hρ₃, show d ^ 3 = 2 from hscale]
    norm_num
  let T (a w : ℂ) := S a (η * w)
  let M : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, η * p.2)
  have hM : AnalyticAt ℂ M (0, 0) := analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
  have hM₀ : M (0, 0) = (0, 0) := by simp [M]
  have hball : (0 : ℂ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hSa := hS (0, 0) ⟨hball, hball⟩
  have hTa : AnalyticAt ℂ (fun p : ℂ × ℂ => T p.1 p.2) (0, 0) := hSa.comp_of_eq hM hM₀
  have hT₀ : T 0 0 = 0 := by simp [T, hS₀]
  have hSd : HasDerivAt (S 0) d 0 :=
    (hSa.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt.hasDerivAt
  have hTd : deriv (T 0) 0 = (ρ : ℂ) := by
    have hηd : HasDerivAt (fun w : ℂ => η * w) η 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul η |>.congr_deriv (by simp)
    have hcomp := hSd.comp_of_eq 0 hηd (by simp)
    change HasDerivAt (T 0) (d * η) 0 at hcomp
    rw [hcomp.deriv]
    exact mul_div_cancel₀ _ hd
  refine ⟨T, fun a => η * ζ a, C, hTa, hT₀, ?_, ?_⟩
  · rwa [hTd, Complex.ofReal_re]
  have hEq' : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), p.1 ∈ Metric.ball 0 ε ∧ p.2 ∈ Metric.ball 0 ε := by
    exact (continuousAt_fst.eventually (Metric.ball_mem_nhds _ hε)).and
      (continuousAt_snd.eventually (Metric.ball_mem_nhds _ hε))
  have hMlim : Tendsto M (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa only [hM₀] using hM.continuousAt.tendsto
  filter_upwards [hMlim.eventually hEq'] with p hp
  have he := (hEq p.1 hp.1 (η * p.2) hp.2).2
  rw [mul_pow, hη, one_mul] at he
  simpa [T, mul_comm, mul_left_comm, mul_assoc] using he

/-- Inverting the normalized coordinate `T` by the implicit function theorem: a local analytic
inverse `W` with `T(a, W(a, t)) = t`, in which the complex phase takes the cubic normal form, and
whose derivative `∂_t W(0, 0)` has positive real part. -/
private theorem exists_inverse_complex_normal_form {T : ℂ → ℂ → ℂ} {Z C : ℂ → ℂ}
    (hT : AnalyticAt ℂ (fun p : ℂ × ℂ => T p.1 p.2) (0, 0))
    (hT₀ : T 0 0 = 0) (hTd : 0 < (deriv (T 0) 0).re)
    (hEq : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), complexPhase p.1 (T p.1 p.2) =
      p.2 ^ 3 / 3 - Z p.1 * p.2 + C p.1) :
    ∃ W : ℂ × ℂ → ℂ, AnalyticAt ℂ W (0, 0) ∧ W (0, 0) = 0 ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), T p.1 (W p) = p.2) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), complexPhase p.1 p.2 = W p ^ 3 / 3 - Z p.1 * W p + C p.1) ∧
      0 < (deriv (fun z => W (0, z)) 0).re := by
  let T₂ : ℂ × ℂ → ℂ := fun p => T p.1 p.2
  have hT₂ : T₂ (0, 0) = 0 := hT₀
  let D := hT.hasStrictFDerivAt
  have hTne : deriv (T 0) 0 ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hTd
    exact lt_irrefl _ hTd
  have hInv := AnalyticAt.isInvertible_fderiv_inr_of_deriv_ne_zero (f := T₂) hT hTne
  let W := D.jointImplicitFunctionOfProdDomain hInv
  have hW : AnalyticAt ℂ W (0, 0) := by
    simpa [W, D, hT₂, hT₀] using D.analyticAt_jointImplicitFunctionOfProdDomain hInv hT
  have hW₀ : W (0, 0) = 0 := by
    simpa [W, D, hT₂, hT₀] using D.jointImplicitFunctionOfProdDomain_apply_self hInv
  have hTW : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), T p.1 (W p) = p.2 := by
    simpa [W, D, T₂, hT₀] using (show ∀ᶠ p : ℂ × ℂ in 𝓝 (0, T₂ (0, 0)),
        T₂ (p.1, W p) = p.2 from D.eventually_apply_jointImplicitFunctionOfProdDomain hInv)
  have hMap : Tendsto (fun p : ℂ × ℂ => (p.1, W p)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa only [hW₀] using (continuousAt_fst.prodMk hW.continuousAt).tendsto
  refine ⟨W, hW, hW₀, hTW, ?_, ?_⟩
  · filter_upwards [hMap.eventually hEq, hTW] with p he ht
    exact ht ▸ he
  have hD₀ : deriv (T 0) 0 * deriv (fun z => W (0, z)) 0 = 1 := by
    have hWa : AnalyticAt ℂ (fun w => W (0, w)) 0 :=
      hW.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hTa : AnalyticAt ℂ (T 0) 0 :=
      hT.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hT' : HasDerivAt (T 0) (deriv (T 0) 0) (W (0, 0)) :=
      hW₀.symm ▸ hTa.differentiableAt.hasDerivAt
    have he : (fun w : ℂ => T 0 (W (0, w))) =ᶠ[𝓝 0] id :=
      ((continuous_const.prodMk continuous_id).tendsto (0 : ℂ)).eventually hTW
    have hc := hT'.comp 0 (h := fun w => W (0, w)) hWa.differentiableAt.hasDerivAt
    exact (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id _)
  rw [eq_inv_of_mul_eq_one_right hD₀, Complex.inv_re]
  exact div_pos hTd (Complex.normSq_pos.mpr hTne)

/-- At the two critical points `t = ±a` of the complex phase, the inverse `W` of the normalized
coordinate takes values `w_±` with `T(a, w_±) = ±a` and `w_±² = Z(a)`, and the phase values at
`±a` are given by the cubic normal form. -/
private theorem eventually_critical_normal_form {T : ℂ → ℂ → ℂ} {Z C : ℂ → ℂ}
    {W : ℂ × ℂ → ℂ} (hW : AnalyticAt ℂ W (0, 0)) (hdne : deriv (fun z => W (0, z)) 0 ≠ 0)
    (hTW : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), T p.1 (W p) = p.2)
    (hForward : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      complexPhase p.1 p.2 = W p ^ 3 / 3 - Z p.1 * W p + C p.1) :
    ∀ᶠ a : ℂ in 𝓝 0,
      T a (W (a, a)) = a ∧ T a (W (a, -a)) = -a ∧
      W (a, a) ^ 2 = Z a ∧ W (a, -a) ^ 2 = Z a ∧
      complexPhase a a = W (a, a) ^ 3 / 3 - Z a * W (a, a) + C a ∧
      complexPhase a (-a) = W (a, -a) ^ 3 / 3 - Z a * W (a, -a) + C a := by
  have hWne : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), deriv (fun z => W (p.1, z)) p.2 ≠ 0 :=
    (AnalyticAt.deriv_second (T := fun a w => W (a, w)) hW).continuousAt.eventually_ne hdne
  have hderiv : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      (Complex.cosh p.1)⁻¹ * Complex.cosh p.2 - 1 =
        (W p ^ 2 - Z p.1) * deriv (fun z => W (p.1, z)) p.2 := by
    filter_upwards [hForward.eventually_nhds, hW.eventually_analyticAt] with p hp hwp
    have hlin : AnalyticAt ℂ (fun z : ℂ => (p.1, z)) p.2 :=
      analyticAt_const.prod analyticAt_id
    have hw := (hwp.comp_of_eq hlin (Prod.eta p)).differentiableAt.hasDerivAt
    have hpoly : HasDerivAt (fun z : ℂ => z ^ 3 / 3 - Z p.1 * z + C p.1)
        (W p ^ 2 - Z p.1) (W p) := by
      refine (((((hasDerivAt_id (W p)).pow 3).div_const 3).sub
        ((hasDerivAt_id (W p)).const_mul (Z p.1))).add_const (C p.1)).congr_deriv ?_
      norm_num [id_eq]
    have he := hlin.continuousAt.tendsto.eventually hp
    have hcomp := hpoly.comp p.2 hw
    exact (hasDerivAt_complexPhase _ _).unique (hcomp.congr_of_eventuallyEq he)
  have hplus : Tendsto (fun a : ℂ => (a, a)) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_id).tendsto _
  have hminus : Tendsto (fun a : ℂ => (a, -a)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa only [id_eq, neg_zero] using (continuous_id.prodMk continuous_neg).tendsto (0 : ℂ)
  have hcosh : ∀ᶠ a : ℂ in 𝓝 0, Complex.cosh a ≠ 0 :=
    Complex.continuous_cosh.continuousAt.eventually_ne (by simp)
  filter_upwards [hplus.eventually hTW, hminus.eventually hTW,
    hplus.eventually hForward, hminus.eventually hForward,
    hplus.eventually hderiv, hminus.eventually hderiv,
    hplus.eventually hWne, hminus.eventually hWne, hcosh] with a ht ht' hf hf' hd hd' hw hw' ha
  simp only [Complex.cosh_neg, inv_mul_cancel₀ ha, sub_self] at hd hd'
  exact ⟨ht, ht', sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hw),
    sub_eq_zero.mp ((mul_eq_zero.mp hd'.symm).resolve_right hw'), hf, hf'⟩

/-- If `W` is analytic at the origin and `Re ∂_t W(0, 0) > 0`, then for real `a` near `0` the
real part of `W(a, a) - W(a, -a)` has the sign of `a` (its derivative at `0` is `2 ∂_t W(0, 0)`).
-/
private theorem eventually_sign_re_sub_eq {W : ℂ × ℂ → ℂ} (hW : AnalyticAt ℂ W (0, 0))
    (hdpos : 0 < (deriv (fun z => W (0, z)) 0).re) :
    ∀ᶠ a : ℝ in 𝓝 0, SignType.sign (W ((a : ℂ), (a : ℂ)) - W ((a : ℂ), -(a : ℂ))).re =
      SignType.sign (a - 0) := by
  let d : ℂ := deriv (fun z => W (0, z)) 0
  let f (z : ℂ) := W (z, z) - W (z, -z)
  have hfD : HasDerivAt f (2 * d) 0 := by
    let L := fderiv ℂ W (0, 0)
    have hSlice : HasDerivAt (fun z : ℂ => ((0 : ℂ), z)) ((0, 1) : ℂ × ℂ) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hL : L (0, 1) = d :=
      (hW.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hSlice).deriv.symm
    have hp : HasDerivAt (fun z : ℂ => (z, z)) ((1, 1) : ℂ × ℂ) 0 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_id _)
    have hm : HasDerivAt (fun z : ℂ => (z, -z)) ((1, -1) : ℂ × ℂ) 0 :=
      (hasDerivAt_id _).prodMk ((hasDerivAt_id _).neg)
    have hp' := hW.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun z : ℂ => (z, z)) (x := 0) hp
    have hm' := hW.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun z : ℂ => (z, -z)) (x := 0) hm (by simp)
    have hh : HasDerivAt f (L (1, 1) - L (1, -1)) 0 := hp'.sub hm'
    refine hh.congr_deriv ?_
    rw [← map_sub, show ((1, 1) : ℂ × ℂ) - (1, -1) = (2 : ℂ) • ((0, 1) : ℂ × ℂ) by
      ext <;> norm_num, map_smul, hL, smul_eq_mul]
  have hfDreal : HasDerivAt (fun a : ℝ => (f a).re) (2 * d.re) 0 := by
    have hfC : HasDerivAt f (2 * d) ((0 : ℝ) : ℂ) := by simpa using hfD
    convert hfC.re_ofReal using 1
    simp [Complex.mul_re]
  apply eventually_nhdsWithin_sign_eq_of_deriv_pos
  · rw [hfDreal.deriv]; positivity
  · simp

/-- **Identification at a positive parameter.** Let `w₊, w₋` be the values of the inverse
coordinate at the critical points `±a`, `a > 0`, with `T(a, w_±) = ±a`, `w_±² = Z(a)`, the phase
values at `±a` given by the cubic normal form, and `Re(w₊ - w₋) > 0`. Then `w₊ = √ζ(a)`, so
`T(a, √ζ(a)) = a`, `Z(a) = ζ(a)` and `C(a) = 0`. -/
private theorem normal_form_eq_of_pos {T : ℂ → ℂ → ℂ} {Z C : ℂ → ℂ} {a : ℝ} (hapos : 0 < a)
    {w w' : ℂ} (ht : T a w = a) (ht' : T a w' = -a) (hq : w ^ 2 = Z a) (hq' : w' ^ 2 = Z a)
    (hp : complexPhase a a = w ^ 3 / 3 - Z a * w + C a)
    (hp' : complexPhase a (-a) = w' ^ 3 / 3 - Z a * w' + C a)
    (hsign : SignType.sign (w - w').re = SignType.sign (a - 0)) :
    T a (Real.sqrt (zeta a) : ℝ) = (a : ℂ) ∧ Z a = (zeta a : ℂ) ∧ C a = 0 := by
  have hnot : w ≠ w' := by
    intro he
    rw [he, ht'] at ht
    have heq := congrArg Complex.re ht
    simp only [Complex.neg_re, Complex.ofReal_re] at heq
    linarith
  have hwneg : w' = -w := (sq_eq_sq_iff_eq_or_eq_neg.mp (hq'.trans hq.symm)).resolve_left hnot.symm
  have hsign' : 0 < w.re := by
    have he := sign_eq_one_iff.mp (hsign.trans (sign_pos (by linarith : 0 < a - 0)))
    simp only [hwneg, sub_neg_eq_add, add_re] at he
    linarith
  have hc : C (a : ℂ) = 0 := by
    rw [complexPhase_neg, hwneg] at hp'
    linear_combination -(hp + hp') / 2
  have hwcube : w ^ 3 = ((Real.sqrt (zeta a) : ℝ) : ℂ) ^ 3 := by
    rw [← Complex.ofReal_pow, saddleRadius_cube hapos.le]
    have hp₀ : complexPhase (a : ℂ) (a : ℂ) = ((Real.tanh a - a : ℝ) : ℂ) := by
      rw [complexPhase_ofReal, phase_def, Real.tanh_eq_sinh_div_cosh, inv_mul_eq_div]
    rw [hp₀, ← hq, hc] at hp
    push_cast at hp ⊢
    linear_combination (3 / 2 : ℂ) * hp
  have hwroot := eq_of_cube_eq_ofReal_and_re_pos (Real.sqrt_nonneg _) hwcube hsign'
  have hζ := Real.sq_sqrt (inverse_spec hapos.le).1
  exact ⟨hwroot ▸ ht, hq.symm.trans (by rw [hwroot, ← Complex.ofReal_pow, hζ]), hc⟩

/-- Identification of the cubic normal form at the real saddle for small nonnegative parameters. -/
private theorem complex_normal_form_at_real_saddle {T : ℂ → ℂ → ℂ} {Z C : ℂ → ℂ}
    (hT : AnalyticAt ℂ (fun p : ℂ × ℂ => T p.1 p.2) (0, 0))
    (hT₀ : T 0 0 = 0) (hTd : 0 < (deriv (T 0) 0).re)
    (hEq : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), complexPhase p.1 (T p.1 p.2) =
      p.2 ^ 3 / 3 - Z p.1 * p.2 + C p.1) :
    ∀ᶠ a : ℝ in 𝓝[Ici 0] 0, T a (Real.sqrt (zeta a) : ℝ) = (a : ℂ) ∧
      Z a = (zeta a : ℂ) ∧ C a = 0 := by
  obtain ⟨W, hW, hW₀, hTW, hForward, hdpos⟩ := exists_inverse_complex_normal_form hT hT₀ hTd hEq
  have hdne : deriv (fun z => W (0, z)) 0 ≠ 0 := fun he => by
    rw [he, Complex.zero_re] at hdpos
    exact lt_irrefl _ hdpos
  have hR : Tendsto (fun a : ℝ => (a : ℂ)) (𝓝 0) (𝓝 0) := by
    have ht := Complex.continuous_ofReal.tendsto (0 : ℝ)
    rwa [Complex.ofReal_zero] at ht
  filter_upwards [(hR.eventually (eventually_critical_normal_form hW hdne hTW hForward)).filter_mono
      nhdsWithin_le_nhds, (eventually_sign_re_sub_eq hW hdpos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a hC hsign ha
  obtain ⟨ht, ht', hq, hq', hp, hp'⟩ := hC
  rcases eq_or_lt_of_le (show 0 ≤ a from ha) with rfl | hapos
  · simp only [Complex.ofReal_zero, hW₀] at hq hp
    have hh : zeta 0 = 0 := by simp [zeta_def, Real.tanh_eq_sinh_div_cosh]
    exact ⟨by simp [hh, hT₀], by simpa [hh] using hq.symm, by simpa [complexPhase] using hp.symm⟩
  · exact normal_form_eq_of_pos hapos ht ht' hq hq' hp hp' hsign


/-- Factorization of the complex phase difference by its order of vanishing at the saddle. -/
private theorem exists_complex_phase_factor (a : ℝ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (a : ℂ) ∧
      H (a : ℂ) = ((if a = 0 then 1 / 6 else Real.tanh a / 2 : ℝ) : ℂ) ∧
      ∀ᶠ t : ℂ in 𝓝 (a : ℂ), complexPhase a t - complexPhase a a =
        (t - (a : ℂ)) ^ (if a = 0 then (3 : ℕ) else 2) * H t := by
  let f := complexPhase (a : ℂ)
  have hf : AnalyticAt ℂ f (a : ℂ) :=
    (analyticAt_const.mul Complex.analyticAt_sinh).sub analyticAt_id
  have hn : Complex.cosh (a : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]
    exact_mod_cast (Real.cosh_pos a).ne'
  have hf' : deriv f = fun t => (Complex.cosh (a : ℂ))⁻¹ * Complex.cosh t - 1 :=
    funext fun t => (hasDerivAt_complexPhase (a : ℂ) t).deriv
  have hf'' : deriv (deriv f) = fun t => (Complex.cosh (a : ℂ))⁻¹ * Complex.sinh t := by
    rw [hf']
    exact funext fun t => (((Complex.hasDerivAt_cosh t).const_mul _).sub_const 1).deriv
  have hf₁ : iteratedDeriv 1 f (a : ℂ) = 0 := by
    rw [iteratedDeriv_one, hf']
    exact sub_eq_zero.mpr (inv_mul_cancel₀ hn)
  have hf₂ : iteratedDeriv 2 f (a : ℂ) = (Real.tanh a : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hf'',
      Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_cosh,
      ]
    exact inv_mul_eq_div _ _
  have hf₃ : iteratedDeriv 3 f (a : ℂ) = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hf'']
    rw [((Complex.hasDerivAt_sinh (a : ℂ)).const_mul (Complex.cosh (a : ℂ))⁻¹).deriv,
      inv_mul_cancel₀ hn]
  let g : ℂ → ℂ := fun u => f (u + (a : ℂ))
  have hg : AnalyticAt ℂ g 0 := hf.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
  have hgs (n : ℕ) : iteratedDeriv n g 0 = iteratedDeriv n f (a : ℂ) := by
    simpa only [zero_add] using congrFun
      (iteratedDeriv_comp_add_const (f := f) (n := n) (s := (a : ℂ))) 0
  have hshift : Tendsto (fun t : ℂ => t - (a : ℂ)) (𝓝 (a : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℂ => t - (a : ℂ)) (a : ℂ) :=
      continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hc.tendsto
  by_cases ha : a = 0
  · have hf₂₀ : iteratedDeriv 2 f (a : ℂ) = 0 := by
      rw [hf₂, ha]
      simp [Real.tanh_eq_sinh_div_cosh]
    obtain ⟨R, hR, he⟩ := hg.exists_eventuallyEq_sum_add_pow_mul 4
    let H : ℂ → ℂ := fun t => 1 / 6 + (t - (a : ℂ)) * R (t - (a : ℂ))
    have hH : AnalyticAt ℂ H (a : ℂ) :=
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
        (hR.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)))
    refine ⟨H, hH, by simp [H, ha], ?_⟩
    filter_upwards [hshift.eventually he] with t ht
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hgs, hf₁, hf₂₀, hf₃, smul_eq_mul, mul_zero, add_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one, pow_zero] at ht
    simp only [H, ite_eq_left ha]
    simp only [g, sub_add_cancel] at ht
    norm_num at ht
    linear_combination ht
  · obtain ⟨R, hR, he⟩ := hg.exists_eventuallyEq_sum_add_pow_mul 3
    let H : ℂ → ℂ := fun t => (Real.tanh a : ℂ) / 2 + (t - (a : ℂ)) * R (t - (a : ℂ))
    have hH : AnalyticAt ℂ H (a : ℂ) :=
      analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul
        (hR.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)))
    refine ⟨H, hH, by simp [H, ha], ?_⟩
    filter_upwards [hshift.eventually he] with t ht
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hgs, hf₁, hf₂, smul_eq_mul, mul_zero, add_zero, mul_one,
      Nat.factorial_succ, Nat.factorial_zero, Nat.cast_one, pow_zero] at ht
    simp only [H, ite_eq_right ha]
    simp only [g, sub_add_cancel] at ht
    norm_num at ht
    rw [← Complex.ofReal_tanh] at ht
    linear_combination ht

/-- A real root represents the difference of the cubic phase from the saddle value. -/
private theorem exists_real_root_of_phase_difference {a : ℝ} (ha : 0 ≤ a) :
    ∃ q : ℝ → ℝ, ∀ w ≥ 0, q w ^ (if a = 0 then (3 : ℕ) else 2) =
      w ^ 3 / 3 - zeta a * w - phase a a ∧
      SignType.sign (q w) = SignType.sign (w - Real.sqrt (zeta a)) := by
  obtain ⟨hz, -, hzero, hbase, hphase⟩ := inverse_spec ha
  let r := Real.sqrt (zeta a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrq := hphase r hr
  rw [hbase] at hrq
  rcases eq_or_lt_of_le ha with rfl | hapos
  · let c : ℝ := Real.exp (Real.log (1 / 3) / 3)
    have hc : 0 < c := Real.exp_pos _
    have hc₃ : c ^ 3 = 1 / 3 := by
      dsimp only [c]
      rw [← Real.exp_nat_mul, Nat.cast_ofNat,
        show (3 : ℝ) * (Real.log (1 / 3) / 3) = _ by ring, Real.exp_log (by norm_num)]
    have hζ : zeta 0 = 0 := by simp [zeta_def, Real.tanh_eq_sinh_div_cosh]
    refine ⟨fun w => w * c, fun w _ => ⟨?_, ?_⟩⟩
    · simp [mul_pow, hc₃, hζ, phase_def, div_eq_mul_inv]
    · simp [hζ, sign_mul, sign_pos hc]
  · have hr' : 0 < r := by
      apply hr.lt_of_ne'
      intro he
      have hh : inverse a r = a := hbase
      rw [he, hzero] at hh
      exact hapos.ne hh
    refine ⟨fun w => (w - r) * Real.sqrt (r + (w - r) / 3), fun w hw => ?_⟩
    have hpos : 0 < r + (w - r) / 3 := by linarith
    refine ⟨?_, by simp [sign_mul, sign_pos (Real.sqrt_pos.mpr hpos), r]⟩
    rw [ite_eq_right hapos.ne', mul_pow, Real.sq_sqrt hpos.le]
    have hr₂ : r ^ 2 = zeta a := Real.sq_sqrt hz
    linear_combination hrq - (w - r) * hr₂


/-- The real inverse agrees locally with the real part of the analytic coordinate. -/
private theorem inverse_eventuallyEq_re_complex_coordinate {a : ℝ} (ha : 0 ≤ a)
    {T : ℂ → ℂ} (ht : AnalyticAt ℂ T (Real.sqrt (zeta a) : ℝ))
    (ht₀ : T (Real.sqrt (zeta a) : ℝ) = (a : ℂ))
    (htd : 0 < (deriv T (Real.sqrt (zeta a) : ℝ)).re)
    (he : ∀ᶠ w : ℂ in 𝓝 ((Real.sqrt (zeta a) : ℝ) : ℂ),
      complexPhase a (T w) = w ^ 3 / 3 - (zeta a : ℂ) * w) :
    inverse a =ᶠ[𝓝[Ici 0] (Real.sqrt (zeta a))] fun w => (T (w : ℂ)).re := by
  obtain ⟨-, hmono, -, hbase, hphase⟩ := inverse_spec ha
  let r := Real.sqrt (zeta a)
  have hr : r ∈ Ici (0 : ℝ) := Real.sqrt_nonneg _
  have htᵣ : T (r : ℂ) = (a : ℂ) := ht₀
  have hbaseᵣ : inverse a r = a := hbase
  let m := if a = 0 then (3 : ℕ) else 2
  have hm : m = 2 ∨ m = 3 := by by_cases h : a = 0 <;> simp [m, h]
  have hm₀ : (m : ℂ) ≠ 0 := by rcases hm with he | he <;> rw [he] <;> norm_num
  let K := if a = 0 then (1 / 6 : ℝ) else Real.tanh a / 2
  have hK : 0 < K := by
    rcases eq_or_lt_of_le ha with rfl | hap
    · norm_num [K]
    · rw [show K = Real.tanh a / 2 by simp [K, hap.ne']]
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (div_pos (Real.sinh_pos_iff.mpr hap) (Real.cosh_pos _)) (by norm_num)
  obtain ⟨H, hH, hH₀, hfactor⟩ := exists_complex_phase_factor a
  change H (a : ℂ) = (K : ℂ) at hH₀
  have hHne : H (a : ℂ) ≠ 0 := by rw [hH₀]; exact Complex.ofReal_ne_zero.mpr hK.ne'
  have hHmem : H (a : ℂ) ∈ slitPlane := by rw [hH₀]; exact ofReal_mem_slitPlane.mpr hK
  obtain ⟨q, hq⟩ := exists_real_root_of_phase_difference ha
  let V : ℂ → ℂ := fun t => Complex.exp (Complex.log (H t) / (m : ℂ))
  let F : ℂ → ℂ := fun t => (t - (a : ℂ)) * V t
  have hV : AnalyticAt ℂ V (a : ℂ) := ((hH.clog hHmem).div_const).cexp'
  have hF : AnalyticAt ℂ F (a : ℂ) := (analyticAt_id.sub analyticAt_const).mul hV
  have hF₀ : F (a : ℂ) = 0 := by simp [F]
  have hFd : HasDerivAt F (V (a : ℂ)) (a : ℂ) := by
    simpa only [F, Pi.mul_def, id_eq, sub_self, zero_mul, one_mul, add_zero] using
      ((hasDerivAt_id (a : ℂ)).sub_const (a : ℂ)).mul hV.differentiableAt.hasDerivAt
  have hV₀ : V (a : ℂ) = (Real.exp (Real.log K / (m : ℝ)) : ℂ) := by
    simp only [V, hH₀, ← Complex.ofReal_log hK.le, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, ← Complex.ofReal_exp]
  have hFne : deriv F (a : ℂ) ≠ 0 := by
    rw [hFd.deriv, hV₀]
    exact_mod_cast (Real.exp_pos (Real.log K / (m : ℝ))).ne'
  let J := hF.hasStrictDerivAt.localInverse F (deriv F (a : ℂ)) (a : ℂ) hFne
  have hLeft : ∀ᶠ t : ℂ in 𝓝 (a : ℂ), J (F t) = t :=
    hF.hasStrictDerivAt.eventually_left_inverse hFne
  have hPow : ∀ᶠ t : ℂ in 𝓝 (a : ℂ), F t ^ m = complexPhase a t - complexPhase a a := by
    filter_upwards [hfactor, hH.continuousAt.eventually_ne hHne]
      with t hf hhn
    dsimp only [F, V]
    rw [mul_pow, ← Complex.exp_nat_mul,
      mul_div_cancel₀ (Complex.log (H t)) hm₀, Complex.exp_log hhn]
    exact hf.symm
  have hsignF : ∀ᶠ t : ℝ in 𝓝 a, SignType.sign (F (t : ℂ)).re = SignType.sign (t - a) := by
    apply eventually_nhdsWithin_sign_eq_of_deriv_pos
    · rw [hFd.re_ofReal.deriv, hV₀, Complex.ofReal_re]
      exact Real.exp_pos _
    · simp [hF₀]
  have hTD : HasDerivAt T (deriv T (r : ℂ)) (r : ℂ) := ht.differentiableAt.hasDerivAt
  have htF := hFd.comp_of_eq (r : ℂ) hTD htᵣ.symm
  have hsignT : ∀ᶠ w : ℝ in 𝓝 r,
      SignType.sign (F (T (w : ℂ))).re = SignType.sign (w - r) := by
    have hh := htF.re_ofReal
    apply eventually_nhdsWithin_sign_eq_of_deriv_pos
    · rw [show deriv (fun w : ℝ => (F (T (w : ℂ))).re) r = _ from hh.deriv,
        hV₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.exp_pos _) htd
    · rw [htᵣ, hF₀, Complex.zero_re]
  obtain ⟨g, hg, heg⟩ := exists_analytic_inverse_germ ha
  have hgr : g r = a := (heg.eq_of_nhdsWithin hr).symm.trans hbase
  have hIr : Tendsto (inverse a) (𝓝[Ici 0] r) (𝓝 a) := by
    have hlim : Tendsto g (𝓝[Ici 0] r) (𝓝 (g r)) := hg.continuousAt.continuousWithinAt
    rw [show g r = a from hgr] at hlim
    exact hlim.congr' heg.symm
  have hofr : Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[Ici 0] r) (𝓝 (r : ℂ)) :=
    (Complex.continuous_ofReal.tendsto r).mono_left nhdsWithin_le_nhds
  have hTlim : Tendsto (fun w : ℝ => T (w : ℂ)) (𝓝[Ici 0] r) (𝓝 (a : ℂ)) := by
    have hlim := ht.continuousAt.tendsto.comp hofr
    change Tendsto (fun w : ℝ => T (w : ℂ)) (𝓝[Ici 0] r) (𝓝 (T (r : ℂ))) at hlim
    rwa [htᵣ] at hlim
  have hIlim : Tendsto (fun w : ℝ => (inverse a w : ℂ)) (𝓝[Ici 0] r) (𝓝 (a : ℂ)) := by
    exact (Complex.continuous_ofReal.tendsto a).comp hIr
  filter_upwards [hTlim.eventually hLeft, hIlim.eventually hLeft, hTlim.eventually hPow,
    hIlim.eventually hPow, hIr.eventually hsignF, hsignT.filter_mono nhdsWithin_le_nhds,
    hofr.eventually he, self_mem_nhdsWithin] with w hTL hIL hTP hIP hIS hTS hTe hw
  have hsignI : SignType.sign (inverse a w - a) = SignType.sign (w - r) := by
    rcases lt_trichotomy w r with hlt | hwr | hgt
    · have hp := hmono hw hr hlt
      rw [hbase] at hp
      rw [sign_neg (sub_neg.mpr hp), sign_neg (sub_neg.mpr hlt)]
    · simp [hwr, hbaseᵣ]
    · have hp := hmono hr hw hgt
      rw [hbase] at hp
      rw [sign_pos (sub_pos.mpr hp), sign_pos (sub_pos.mpr hgt)]
  obtain ⟨hqP, hqS⟩ := hq w hw
  change q w ^ m = _ at hqP
  have hQcast := congrArg Complex.ofReal hqP
  push_cast at hQcast
  have hTP' : F (T (w : ℂ)) ^ m = (q w : ℂ) ^ m := by
    rw [hTP, hTe, complexPhase_ofReal]
    exact hQcast.symm
  have hIP' : F (inverse a w : ℂ) ^ m = (q w : ℂ) ^ m := by
    rw [hIP, complexPhase_ofReal, complexPhase_ofReal, hphase w hw]
    push_cast
    exact hQcast.symm
  have he₁ := eq_of_pow_eq_ofReal_of_sign hm hTP' (hTS.trans hqS.symm)
  have he₂ := eq_of_pow_eq_ofReal_of_sign hm hIP' (hIS.trans (hsignI.trans hqS.symm))
  have heq := congrArg J (he₁.trans he₂.symm)
  rw [hTL, hIL] at heq
  rw [heq, Complex.ofReal_re]


/-- The transition coefficients are right-continuous at zero. -/
private theorem continuousWithinAt_coefficient_zero (n : ℕ) :
    ContinuousWithinAt (coefficient n) (Ici 0) 0 := by
  obtain ⟨T, Z, C, hT, hT₀, hTd, hEq⟩ := exists_normalized_complex_inverse
  have hMatch := complex_normal_form_at_real_saddle hT hT₀ hTd hEq
  let r (a : ℝ) := Real.sqrt (zeta a)
  have hr₀ : r 0 = 0 := by simp [r, zeta_def, Real.tanh_eq_sinh_div_cosh]
  have htan : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun a => (Real.cosh_pos a).ne'
  have hr : Continuous r := Real.continuous_sqrt.comp
    ((Real.continuous_rpow_const (by norm_num : 0 ≤ (2 / 3 : ℝ))).comp
      (continuous_const.mul (continuous_id.sub htan)))
  let W (a : ℝ) : ℂ × ℂ := ((a : ℂ), (r a : ℂ))
  have hW : Continuous W := Complex.continuous_ofReal.prodMk (Complex.continuous_ofReal.comp hr)
  have hW₀ : W 0 = (0, 0) := by simp [W, hr₀]
  have hWlim : Tendsto W (𝓝 (0 : ℝ)) (𝓝 (0, 0)) := by simpa only [hW₀] using hW.tendsto 0
  let G (a : ℝ) := (iteratedDeriv (n + 1) (T (a : ℂ)) (r a : ℂ)).re / n.factorial
  have hG : ContinuousAt G 0 := by
    have hD := (AnalyticAt.iteratedDeriv_second hT (n + 1)).continuousAt
    have hD' : ContinuousAt (fun p : ℂ × ℂ =>
        (iteratedDeriv (n + 1) (T p.1) p.2).re / (n.factorial : ℝ)) (0, 0) :=
      (Complex.continuous_re.continuousAt.comp hD).div_const _
    have hh := hD'.comp_of_eq hW.continuousAt hW₀
    exact hh
  have hPos : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), 0 < (deriv (T p.1) p.2).re := by
    have hh := (AnalyticAt.deriv_second hT).continuousAt
    exact (Complex.continuous_re.continuousAt.comp hh).eventually (lt_mem_nhds hTd)
  have hGco : G =ᶠ[𝓝[Ici 0] 0] coefficient n := by
    filter_upwards [hMatch,
      (hWlim.eventually hT.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hWlim.eventually hEq.eventually_nhds).filter_mono nhdsWithin_le_nhds,
      (hWlim.eventually hPos).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with a hExact hTnear hEqNear hTpos ha
    obtain ⟨haT, haZ, haC⟩ := hExact
    have haA : AnalyticAt ℂ (T (a : ℂ)) (r a : ℂ) :=
      hTnear.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hcurve : Tendsto (fun w : ℂ => ((a : ℂ), w)) (𝓝 (r a : ℂ)) (𝓝 (W a)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have haEq : ∀ᶠ w : ℂ in 𝓝 (r a : ℂ), complexPhase a (T a w) = w ^ 3 / 3 - (zeta a : ℂ) * w :=
      (hcurve.eventually hEqNear).mono fun w hw => by simpa only [haZ, haC, add_zero] using hw
    have haGerm := inverse_eventuallyEq_re_complex_coordinate ha haA haT hTpos haEq
    rw [coefficient_eq_of_eventuallyEq_analytic haA.re_ofReal haGerm,
      Complex.iteratedDeriv_re_ofReal_eq haA]
  exact hG.continuousWithinAt.congr_of_eventuallyEq_of_mem hGco.symm self_mem_Ici

/-- The inverse-Jacobian coefficients are continuous for `a ≥ 0`, including at coalescence.
Olver, Chapter 9, §12, pp. 352–354. -/
theorem continuousOn_coefficient (s : ℕ) : ContinuousOn (coefficient s) (Ici 0) := by
  intro a ha
  rcases eq_or_lt_of_le (show 0 ≤ a from ha) with rfl | hapos
  · exact continuousWithinAt_coefficient_zero s
  · exact (continuousAt_coefficient_of_pos hapos s).continuousWithinAt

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
