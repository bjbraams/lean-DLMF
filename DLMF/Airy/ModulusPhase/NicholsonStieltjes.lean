/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein
public import DLMF.Airy.ModulusPhase.Representations
public import DLMF.Airy.ModulusPhase.ReciprocalExpansionsCore
import DLMF.Airy.ModulusPhase.NicholsonKernel
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.CompletelyMonotone.Integral.Tail
import Mathlib.Analysis.Calculus.ParametricIntegral
import DLMFMathlib.MeasureTheory.Integral.WeightedTail

/-!
# A Stieltjes representation of the Nicholson integrals

After scaling by the inverse cube of the Airy argument, Nicholson's integral for the
weighted modulus has a completely monotone Laplace density. Its normalized reciprocal
is a complete Bernstein function. The derivative modulus gives a complete Bernstein
function itself, whose normalized reciprocal is Stieltjes.
-/

public noncomputable section

open Filter MeasureTheory Set Asymptotics TauCeti
open scoped ENNReal NNReal Real Topology

namespace DLMF.Airy.ModulusPhase

/-- The density of the weighted Nicholson integral under the substitution `t = u³/12`. -/
def nicholsonDensity (a t : ℝ) : ℝ :=
  4 * (12 * t) ^ ((a - 2) / 3) * Real.exp (-((12 * t) ^ (1 / 3 : ℝ)))

/-- The Nicholson integral with weight `u^a`. -/
def nicholsonLaplace (a v : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ a * Real.exp (-(v * u ^ 3 / 12))

/-- Positive change of variable and Jacobian for Nicholson’s density. -/
private theorem density_change_data (a v : ℝ) :
    ∃ (φ φ' : ℝ → ℝ), φ '' Ioi 0 = Ioi 0 ∧
      (∀ u ∈ Ioi 0, HasDerivWithinAt φ (φ' u) (Ioi 0) u) ∧ InjOn φ (Ioi 0) ∧
      ∀ u ∈ Ioi 0, |φ' u| * (Real.exp (-(v * φ u)) * nicholsonDensity a (φ u)) =
        Real.exp (-u) * u ^ a * Real.exp (-(v * u ^ 3 / 12)) := by
  let φ : ℝ → ℝ := fun u => u ^ 3 / 12
  refine ⟨φ, fun u => u ^ 2 / 4, ?_, ?_, ?_, ?_⟩
  · change (fun u : ℝ => u ^ 3 / 12) '' Ioi 0 = Ioi 0
    ext1 t
    constructor
    · rintro ⟨u, (hu : 0 < u), rfl⟩
      exact show 0 < u ^ 3 / 12 by positivity
    · intro (ht : 0 < t)
      refine ⟨(12 * t) ^ (1 / 3 : ℝ), show 0 < (12 * t) ^ (1 / 3 : ℝ) by positivity, ?_⟩
      dsimp only
      rw [← Real.rpow_mul_natCast (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one]
      ring
  · intro u _
    exact (((hasDerivAt_pow 3 u).div_const 12).congr_deriv (by push_cast; ring)).hasDerivWithinAt
  · intro u (hu : 0 < u) w (hw : 0 < w) he
    exact (pow_left_inj₀ hu.le hw.le (by norm_num : (3 : ℕ) ≠ 0)).mp (by simpa [φ] using he)
  · intro u (hu : 0 < u)
    simp only [nicholsonDensity, φ, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 4)]
    rw [show (12 * (u ^ 3 / 12) : ℝ) = u ^ 3 by ring,
      ← Real.rpow_natCast_mul hu.le, show ((3 : ℕ) : ℝ) * ((a - 2) / 3) = a - 2 by push_cast; ring,
      ← Real.rpow_natCast_mul hu.le, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one, show v * (u ^ 3 / 12) = v * u ^ 3 / 12 by ring,
      ← Real.rpow_natCast u 2]
    calc
      _ = Real.exp (-(v * u ^ 3 / 12)) * Real.exp (-u) * (u ^ (2 : ℝ) * u ^ (a - 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hu, show (2 + (a - 2) : ℝ) = a by ring]; ring

/-- Laplace representation after the density substitution. -/
private theorem density_change (a v : ℝ) :
    nicholsonLaplace a v = ∫ t in Ioi (0 : ℝ), Real.exp (-(v * t)) * nicholsonDensity a t := by
  obtain ⟨φ, φ', himg, hφ', hφin, he⟩ := density_change_data a v
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ' hφin]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => (he u hu).symm

/-- Integrability of the weighted density for a greater than −1 and v nonnegative. -/
private theorem integrable_density {a v : ℝ} (ha : -1 < a) (hv : 0 ≤ v) :
    IntegrableOn (fun t => Real.exp (-(v * t)) * nicholsonDensity a t) (Ioi 0) := by
  obtain ⟨φ, φ', himg, hφ', hφin, he⟩ := density_change_data a v
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ' hφin]
  exact (wIntegral ha hv).congr_fun (fun u hu => (he u hu).symm) measurableSet_Ioi

/-- Complete monotonicity of the density for a at most two. -/
private theorem density_isCompletelyMonotone {a : ℝ} (ha : a ≤ 2) :
    IsCompletelyMonotoneOnIoi (nicholsonDensity a) := by
  have hs : 0 ≤ (2 - a) / 3 := by positivity
  have hr := isCompletelyMonotoneOnIoi_rpow_neg hs
  have he := (isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
    (x := (12 : ℝ) ^ (1 / 3 : ℝ)) (s := 1 / 3) (by positivity) (by norm_num)
    (by norm_num)).isCompletelyMonotoneOnIoi
  refine ((hr.mul he).smul (c := 4 * (12 : ℝ) ^ ((a - 2) / 3)) (by positivity)).congr
    fun t (ht : 0 < t) => ?_
  simp only [nicholsonDensity, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) ht.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) ht.le,
    show (a - 2) / 3 = -((2 - a) / 3) by ring]
  ring

/-- Right continuity of Nicholson’s Laplace transform for a greater than −1. -/
private theorem continuousWithinAt_nicholsonLaplace_zero {a : ℝ} (ha : -1 < a) :
    ContinuousWithinAt (nicholsonLaplace a) (Ici 0) 0 := by
  rw [ContinuousWithinAt]
  simp only [nicholsonLaplace]
  let F (v u : ℝ) := Real.exp (-u) * u ^ a * Real.exp (-(v * u ^ 3 / 12))
  have hpos : ∀ᶠ v : ℝ in 𝓝[≥] 0, 0 ≤ v := self_mem_nhdsWithin
  change Tendsto (fun v => ∫ u in Ioi (0 : ℝ), F v u) (𝓝[≥] 0) (𝓝 (∫ u in Ioi (0 : ℝ), F 0 u))
  refine tendsto_integral_filter_of_dominated_convergence (F 0) (hpos.mono fun v hv =>
    (wIntegral ha hv).aestronglyMeasurable) (hpos.mono fun v hv => ?_) (wIntegral ha le_rfl) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have he : Real.exp (-(v * u ^ 3 / 12)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
    simp only [F, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity) he
  · exact .of_forall fun u => ((by fun_prop : Continuous (fun v => F v u)).continuousWithinAt)

/-- The weighted modulus is a Stieltjes function of the inverse cube of the argument. -/
theorem isStieltjesFunction_nicholsonLaplace :
    IsStieltjesFunction (nicholsonLaplace (-(1 / 2))) := by
  refine (isStieltjesFunction_const_add_integral_exp_neg_mul 0
    (density_isCompletelyMonotone (by norm_num : -(1 / 2 : ℝ) ≤ 2))
    (fun _ hv => integrable_density (by norm_num) hv.le)).congr fun v _ => ?_
  simpa only [NNReal.coe_zero, zero_add] using density_change (-(1 / 2)) v

/-- At the origin, the weighted Nicholson modulus is the half-integer Gamma integral. -/
theorem nicholsonLaplace_zero : nicholsonLaplace (-(1 / 2)) 0 = Real.sqrt π := by
  simp only [nicholsonLaplace, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
  rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  ext u
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring]

/-- The normalized reciprocal modulus is a complete Bernstein function. -/
theorem isCompleteBernsteinFunction_nicholsonLaplace_inv :
    IsCompleteBernsteinFunction fun v => Real.sqrt π / nicholsonLaplace (-(1 / 2)) v := by
  have h0 := continuousWithinAt_nicholsonLaplace_zero (by norm_num : -1 < -(1 / 2 : ℝ))
  have hn : nicholsonLaplace (-(1 / 2)) 0 ≠ 0 := by rw [nicholsonLaplace_zero]; positivity
  have hInv := (isCompleteBernsteinFunction_iff_continuousWithinAt_isStieltjesFunction_inv
    (fun v => (nicholsonLaplace (-(1 / 2)) v)⁻¹)).2
    ⟨h0.inv₀ hn, by simpa only [inv_inv] using isStieltjesFunction_nicholsonLaplace⟩
  refine (hInv.smul (r := Real.sqrt π) (Real.sqrt_nonneg _)).congr fun v _ => ?_
  simp [smul_eq_mul, div_eq_mul_inv]

/-- The weighted Nicholson modulus in the parameter `s^{-3}`. -/
theorem nicholsonLaplace_scaling {s : ℝ} (hs : 0 < s) :
    nicholsonLaplace (-(1 / 2)) ((s ^ 3)⁻¹) =
      π * Real.sqrt π * s ^ (1 / 2 : ℝ) * airyModulus (-s) ^ 2 := by
  rw [sq_eq_integral, show (∫ t in Ioi (0 : ℝ), kernel (-s) t) =
    s ^ (-(-(1 / 2) + 1) : ℝ) * nicholsonLaplace (-(1 / 2)) ((s ^ 3)⁻¹) from wScale hs _]
  rw [show (-(-(1 / 2) + 1) : ℝ) = -(1 / 2) by ring, Real.rpow_neg hs.le]
  have hp := Real.pi_ne_zero
  have hq : Real.sqrt π ≠ 0 := by positivity
  have hs' : s ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Combined densities of orders −1/2 and −3/2 for the derivative. -/
private def derivativeDensity (t : ℝ) : ℝ :=
  nicholsonDensity (-(1 / 2)) t + nicholsonDensity (-(3 / 2)) t

/-- Measurability of the combined density. -/
private theorem derivativeDensity_measurable : Measurable derivativeDensity := by
  unfold derivativeDensity nicholsonDensity
  fun_prop

/-- Nonnegativity on the positive half-line. -/
private theorem derivativeDensity_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ derivativeDensity t := by
  unfold derivativeDensity nicholsonDensity
  positivity

/-- Multiplication by t raises the density index by three. -/
private theorem density_shift {t : ℝ} (ht : 0 < t) (a : ℝ) :
    t * nicholsonDensity a t = 1 / 12 * nicholsonDensity (a + 3) t := by
  simp only [nicholsonDensity]
  rw [show (a + 3 - 2) / 3 = (a - 2) / 3 + 1 by ring,
    Real.rpow_add (by positivity : 0 < 12 * t), Real.rpow_one]
  ring

/-- Finiteness of the combined first moment. -/
private theorem derivativeDensity_firstMoment :
    IntegrableOn (fun t => t * derivativeDensity t) (Ioi 0) := by
  have h1 := integrable_density (a := 5 / 2) (by norm_num) (v := 0) le_rfl
  have h2 := integrable_density (a := 3 / 2) (by norm_num) (v := 0) le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul] at h1 h2
  refine IntegrableOn.congr_fun ((h1.add h2).const_mul (1 / 12))
    (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  simp only [derivativeDensity, mul_add, density_shift ht, Pi.add_apply]
  norm_num

/-- Integrability beyond each positive cutoff. -/
private theorem derivativeDensity_tail {t : ℝ} (ht : 0 < t) :
    IntegrableOn derivativeDensity (Ioi t) := by
  refine ((derivativeDensity_firstMoment.mono_set (Ioi_subset_Ioi ht.le)).const_mul t⁻¹).mono'
    derivativeDensity_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : t < s)
  have hρ := derivativeDensity_nonneg (ht.trans hs)
  rw [Real.norm_of_nonneg hρ, ← mul_assoc]
  exact le_mul_of_one_le_left hρ (by rw [inv_mul_eq_div, le_div_iff₀ ht, one_mul]; exact hs.le)

/-- Complete monotonicity of the combined density. -/
private theorem derivativeDensity_isCM : IsCompletelyMonotoneOnIoi derivativeDensity :=
  (density_isCompletelyMonotone (by norm_num : -(1 / 2 : ℝ) ≤ 2)).add
    (density_isCompletelyMonotone (by norm_num : -(3 / 2 : ℝ) ≤ 2))

/-- Laplace formula for the weight on the nonnegative axis. -/
private theorem wG_eq_nicholsonLaplace {v : ℝ} (hv : 0 ≤ v) :
    wG v = nicholsonLaplace (-(1 / 2)) v + v / 2 * nicholsonLaplace (3 / 2) v := by
  simp only [wG, nicholsonLaplace, ← integral_const_mul]
  have h1 := wIntegral (a := -(1 / 2)) (by norm_num) hv
  have h2 := (wIntegral (a := 3 / 2) (by norm_num) hv).const_mul (v / 2)
  rw [← integral_add h1 h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
  ring

/-- Right continuity of the weight at zero. -/
private theorem continuousWithinAt_wG_zero : ContinuousWithinAt wG (Ici 0) 0 := by
  have h1 := continuousWithinAt_nicholsonLaplace_zero (by norm_num : -1 < -(1 / 2 : ℝ))
  have h2 := continuousWithinAt_nicholsonLaplace_zero (by norm_num : -1 < (3 / 2 : ℝ))
  refine (h1.add ((continuousWithinAt_id.div_const 2).mul h2)).congr
    (fun v hv => wG_eq_nicholsonLaplace hv) (wG_eq_nicholsonLaplace le_rfl)

/-- The weight starts at √π. -/
private theorem wG_zero : wG 0 = Real.sqrt π := by
  rw [wG_eq_nicholsonLaplace le_rfl, nicholsonLaplace_zero]
  simp

/-- The first moment with exponential damping gives the derivative. -/
private theorem wG_hasDerivAt_density {v : ℝ} (hv : 0 < v) : HasDerivAt wG
    (∫ t in Ioi 0, t * Real.exp (-(v * t)) * derivativeDensity t) v := by
  refine (hasDerivAt_wG hv).congr_deriv ?_
  rw [wG_deriv_eq hv]
  have h52 := wIntegral (a := 5 / 2) (by norm_num) hv.le
  have h32 := wIntegral (a := 3 / 2) (by norm_num) hv.le
  have hE : (∫ u in Ioi (0 : ℝ), Real.exp (-u) * (u ^ (5 / 2 : ℝ) + u ^ (3 / 2 : ℝ)) *
        Real.exp (-(v * u ^ 3 / 12))) =
      nicholsonLaplace (5 / 2) v + nicholsonLaplace (3 / 2) v := by
    simp only [nicholsonLaplace, ← integral_add h52 h32]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [hE, density_change (5 / 2) v, density_change (3 / 2) v,
    ← integral_add (integrable_density (by norm_num : -1 < (5 / 2 : ℝ)) hv.le)
      (integrable_density (by norm_num : -1 < (3 / 2 : ℝ)) hv.le), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  have h1 := density_shift ht (-(1 / 2))
  have h2 := density_shift ht (-(3 / 2))
  norm_num at h1 h2
  simp only [derivativeDensity]
  linear_combination -(Real.exp (-(v * t))) * (h1 + h2)

/-- Bernstein integral with constant term √π. -/
private def wGFromDensity (v : ℝ) : ℝ := Real.sqrt π +
  ∫ t in Ioi 0, (1 - Real.exp (-(v * t))) * derivativeDensity t

/-- Linear upper bound for the exponential increment. -/
private theorem one_sub_exp_neg_mul_bounds {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    0 ≤ 1 - Real.exp (-(v * t)) ∧ 1 - Real.exp (-(v * t)) ≤ v * t := by
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hv ht.le])),
    by linarith [Real.add_one_le_exp (-(v * t))]⟩

/-- Integrability of the Bernstein integrand for nonnegative parameters. -/
private theorem integrable_wGFromDensity {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-(v * t))) * derivativeDensity t) (Ioi 0) := by
  have hm := derivativeDensity_measurable
  have hm' : Measurable (fun t : ℝ => (1 - Real.exp (-(v * t))) * derivativeDensity t) := by
    fun_prop
  refine (derivativeDensity_firstMoment.const_mul v).mono' hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  obtain ⟨hl, hr⟩ := one_sub_exp_neg_mul_bounds hv ht
  have hρ := derivativeDensity_nonneg ht
  rw [Real.norm_of_nonneg (mul_nonneg hl hρ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr hρ

/-- Initial value of the Bernstein integral. -/
private theorem wGFromDensity_zero : wGFromDensity 0 = Real.sqrt π := by simp [wGFromDensity]

/-- Right continuity of the Bernstein integral. -/
private theorem continuousWithinAt_wGFromDensity_zero :
    ContinuousWithinAt wGFromDensity (Ici 0) 0 := by
  have hpos : ∀ᶠ v : ℝ in 𝓝[≥] 0, 0 ≤ v := self_mem_nhdsWithin
  have hle : ∀ᶠ v : ℝ in 𝓝[≥] 0, v < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  let F (v t : ℝ) := (1 - Real.exp (-(v * t))) * derivativeDensity t
  apply Tendsto.const_add
  refine tendsto_integral_filter_of_dominated_convergence (fun t => t * derivativeDensity t)
    (hpos.mono fun _ hv => (integrable_wGFromDensity hv).aestronglyMeasurable) ?_
    derivativeDensity_firstMoment (.of_forall fun t => ?_)
  · filter_upwards [hpos.and hle] with v hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    obtain ⟨hl, hr⟩ := one_sub_exp_neg_mul_bounds hv.1 ht
    have hρ := derivativeDensity_nonneg ht
    rw [Real.norm_of_nonneg (mul_nonneg hl hρ)]
    exact mul_le_mul_of_nonneg_right (hr.trans (mul_le_of_le_one_left ht.le hv.2.le)) hρ
  · change ContinuousWithinAt (fun v => F v t) (Ici 0) 0
    exact (by fun_prop : Continuous (fun v => F v t)).continuousWithinAt

/-- Derivative of the Bernstein integral at a positive argument. -/
private theorem hasDerivAt_wGFromDensity {v : ℝ} (hv : 0 < v) : HasDerivAt wGFromDensity
    (∫ t in Ioi 0, t * Real.exp (-(v * t)) * derivativeDensity t) v := by
  let F (w t : ℝ) := (1 - Real.exp (-(w * t))) * derivativeDensity t
  let F' (w t : ℝ) := t * Real.exp (-(w * t)) * derivativeDensity t
  have hm := derivativeDensity_measurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioi 0)) (s := Ioi 0) (isOpen_Ioi.mem_nhds hv)
    (Eventually.of_forall fun _ => by dsimp only [F]; fun_prop)
    (integrable_wGFromDensity hv.le) (by dsimp only [F']; fun_prop) ?_
    derivativeDensity_firstMoment ?_
  · exact h.2.const_add _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w (hw : 0 < w)
    have he : Real.exp (-(w * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hρ := derivativeDensity_nonneg ht
    have hF : 0 ≤ t * Real.exp (-(w * t)) * derivativeDensity t := by positivity
    simp only [F', Real.norm_of_nonneg hF]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht.le he) hρ
  · exact .of_forall fun t w _ => by
      have hd := (((hasDerivAt_id w).mul_const t).neg.exp.const_sub 1).mul_const
        (derivativeDensity t)
      refine hd.congr_deriv ?_
      simp only [F', Pi.neg_apply, id_eq, one_mul]
      ring

/-- The Bernstein integral recovers the weight. -/
private theorem wG_eq_integral_density {v : ℝ} (hv : 0 ≤ v) : wG v = wGFromDensity v := by
  let g : ℝ → ℝ := fun v => wG v - wGFromDensity v
  have hc : ContinuousOn g (Ici 0) := by
    intro t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
    · exact continuousWithinAt_wG_zero.sub continuousWithinAt_wGFromDensity_zero
    · exact ((hasDerivAt_wG ht).sub (hasDerivAt_wGFromDensity ht)).continuousAt.continuousWithinAt
  have hd {t : ℝ} (ht : t ∈ interior (Ici 0)) : HasDerivAt g 0 t := by
    rw [interior_Ici] at ht
    change HasDerivAt (wG - wGFromDensity) 0 t
    simpa only [sub_self] using (wG_hasDerivAt_density ht).sub (hasDerivAt_wGFromDensity ht)
  have hdiff : DifferentiableOn ℝ g (interior (Ici 0)) := fun _ ht =>
    (hd ht).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc hdiff fun _ ht => (hd ht).deriv.ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hc hdiff fun _ ht => (hd ht).deriv.le
  have hzero : (0 : ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  have he := le_antisymm (hanti hzero hv hv) (hmono hzero hv hv)
  exact sub_eq_zero.mp (he.trans (by simp [g, wG_zero, wGFromDensity_zero]))

/-- Integrating the exponential density gives its cumulative weight. -/
private theorem integral_exp_weight {v t : ℝ} (ht : 0 < t) :
    (∫ u in Ioo 0 t, v * Real.exp (-(v * u))) = 1 - Real.exp (-(v * t)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hd (u : ℝ) : HasDerivAt (fun u => -Real.exp (-(v * u))) (v * Real.exp (-(v * u))) u := by
    convert (((hasDerivAt_id u).const_mul v).neg.exp.neg) using 1
    · rfl
    · change v * Real.exp (-(v * u)) = -(Real.exp (-(v * u)) * -(v * 1))
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((by fun_prop : Continuous (fun u : ℝ => v * Real.exp (-(v * u)))).intervalIntegrable _ _)]
  simp [sub_eq_add_neg, add_comm]

/-- The weight is a complete Bernstein function. -/
private theorem isCompleteBernsteinFunction_wG : IsCompleteBernsteinFunction wG := by
  let K (t : ℝ) := ∫ s in Ioi t, derivativeDensity s
  have hK := derivativeDensity_isCM.integral_Ioi ⟨1, zero_lt_one, derivativeDensity_tail one_pos⟩
  have hKc := hK.contDiffOn.continuousOn
  have hKi : IntegrableOn K (Ioi 0) := by
    have hid (s : ℝ) (hs : 0 < s) : (∫ _t in Ioo 0 s, (1 : ℝ)) = s := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hs.le]
      simp
    simpa only [K, one_mul] using (integrableOn_mul_tailIntegral derivativeDensity_measurable
      (fun _ => derivativeDensity_nonneg) (fun _ => derivativeDensity_tail)
      (w := fun _ => 1) (W := id) continuous_const (fun _ _ => zero_le_one) hid
      (by simpa only [id_eq, mul_comm] using derivativeDensity_firstMoment) hKc).1
  have hKexp (v : ℝ) (hv : 0 < v) : IntegrableOn (fun t => Real.exp (-(v * t)) * K t) (Ioi 0) := by
    refine hKi.mono' ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(v * t)))).continuousOn.mul
      hKc |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hk : 0 ≤ K t := hK.nonneg ht
    have he : Real.exp (-(v * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hk)]
    exact mul_le_of_le_one_left hk he
  have hKwind (v : ℝ) (hv : 0 < v) : wG v / v = Real.sqrt π / v +
      ∫ t in Ioi 0, Real.exp (-(v * t)) * K t := by
    have he := (integrableOn_mul_tailIntegral derivativeDensity_measurable
      (fun _ => derivativeDensity_nonneg)
      (fun _ => derivativeDensity_tail) (w := fun t => v * Real.exp (-(v * t)))
      (by fun_prop) (fun _ _ => by positivity) (fun _ => integral_exp_weight (v := v))
      (by simpa only [mul_comm] using integrable_wGFromDensity hv.le) hKc).2
    simp only [K, mul_assoc, integral_const_mul] at he ⊢
    rw [wG_eq_integral_density hv.le, wGFromDensity]
    rw [show (∫ t in Ioi 0, (1 - Real.exp (-(v * t))) * derivativeDensity t) =
      v * ∫ t in Ioi 0, Real.exp (-(v * t)) * ∫ s in Ioi t, derivativeDensity s from by
        simpa only [mul_comm (derivativeDensity _)] using he.symm]
    field_simp
  have hst := (isStieltjesFunction_inv.smul (r := Real.sqrt π) (Real.sqrt_nonneg _)).add
    (isStieltjesFunction_const_add_integral_exp_neg_mul 0 hK hKexp)
  have hst' : IsStieltjesFunction fun v => wG v / v := hst.congr fun v (hv : 0 < v) => by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_zero, zero_add,
      ← div_eq_mul_inv]
      using hKwind v hv
  obtain ⟨G, hG, hGeq⟩ :=
    isStieltjesFunction_iff_exists_isCompleteBernsteinFunction_eqOn_mul.mp hst'
  have hGeq' : EqOn G wG (Ioi 0) := fun v (hv : 0 < v) => by
    calc G v = v * (wG v / v) := hGeq hv
         _ = wG v := by field_simp
  refine hG.congr fun v (hv : 0 ≤ v) => ?_
  rcases hv.eq_or_lt with rfl | hv
  · have hG0 := hG.isBernsteinFunction.continuousOn.continuousWithinAt
      (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0))
    exact tendsto_nhds_unique (continuousWithinAt_Ioi_iff_Ici.mpr continuousWithinAt_wG_zero)
      ((continuousWithinAt_Ioi_iff_Ici.mpr hG0).congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin hGeq'))
  · exact (hGeq' hv).symm

/-- The normalized reciprocal derivative modulus is a Stieltjes function. -/
theorem isStieltjesFunction_wG_inv : IsStieltjesFunction fun v => Real.sqrt π / wG v := by
  exact (isCompleteBernsteinFunction_wG.isStieltjesFunction_inv.smul (Real.sqrt_nonneg π)).congr
    fun _ _ => div_eq_mul_inv _ _

end DLMF.Airy.ModulusPhase
