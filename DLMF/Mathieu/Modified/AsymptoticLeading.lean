/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.AsymptoticData
import all DLMF.Mathieu.Modified.Equation
import DLMF.Mathieu.Modified.Wronskians
import DLMF.Bessel.LogarithmicAsymptotics
import DLMF.Core.SectorLimits
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Asymptotics

/-!
# The leading term of the modified Mathieu expansion

For fixed admissible `ν` and nonzero `h`, the cross-product series gives the first term of
DLMF 28.25.1 uniformly in the logarithmic sectors of DLMF 28.25.4 and 28.25.5.

## Main results

* `normalized_sub_one_isBigO`: the normalized solutions equal `1 + O(exp (-Re z))`.
* `asymptoticPrefactor_ne_zero`: the continued prefactor is nonzero for `Re z > 0`.
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu.HankelExpansion

/-- The angular restriction of the Hankel expansion for a fixed complex parameter. -/
def parameterSector (first : Bool) (h : ℂ) (δ : ℝ) : Filter ℂ :=
  modMathieuAsymptoticFilter h (sign first * π / 2 - 3 * π / 2 + δ)
    (sign first * π / 2 + 3 * π / 2 - δ)

/-- The real part tends to infinity on the angular sector. -/
theorem tendsto_re_parameterSector (first : Bool) (h : ℂ) (δ : ℝ) :
    Tendsto Complex.re (parameterSector first h δ) atTop :=
  (show Tendsto Complex.re (comap Complex.re atTop) atTop from Filter.map_comap_le).mono_left
    inf_le_left

/-- The angular sector shrinks as the margin at its boundaries increases. -/
theorem parameterSector_mono (first : Bool) (h : ℂ) {δ ε : ℝ} (hδε : ε ≤ δ) :
    parameterSector first h δ ≤ parameterSector first h ε := by
  apply inf_le_inf_left
  apply Filter.principal_mono.mpr
  intro z hz
  change _ ≤ Complex.arg h + z.im ∧ Complex.arg h + z.im ≤ _ at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

/-- Nonzero complex scaling places the exponential J solution on the chosen logarithmic sheet. -/
private theorem besselJExp_eq_besselJOnLog_of_ne_zero {h : ℂ} (hh : h ≠ 0) (μ z : ℂ) :
    besselJExp μ h z = DLMF.Bessel.besselJOnLog μ (Complex.log h + z) := by
  rw [besselJExp_def, DLMF.Bessel.besselJOnLog_def, Complex.exp_add, Complex.exp_log hh]
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hh (by norm_num)),
    show h / 2 = h * ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.log_mul_ofReal _ (by norm_num) _ hh, Real.log_div (by norm_num) (by norm_num),
    Real.log_one, zero_sub, Complex.ofReal_neg, ← Complex.exp_add]
  congr 2 <;> ring

/-- Nonzero complex scaling gives the logarithmic Y solution. -/
private theorem besselYExp_eq_besselYOnLog_of_ne_zero {h : ℂ} (hh : h ≠ 0) (μ z : ℂ) :
    besselYExp μ h z = DLMF.Bessel.besselYOnLog μ (Complex.log h + z) := by
  rw [besselYExp_def]
  by_cases hm : ∃ k : ℤ, μ = k
  · rw [ite_eq_left hm, (DLMF.Bessel.besselYOnLog_def _ _).1 hm]
    simp only [besselJExp_eq_besselJOnLog_of_ne_zero hh]
  · rw [ite_eq_right hm, (DLMF.Bessel.besselYOnLog_def _ _).2 (not_exists.mp hm)]
    simp only [besselJExp_eq_besselJOnLog_of_ne_zero hh]

/-- The exponential Mathieu cylinder uses the logarithm of the nonzero parameter. -/
private theorem mathieuCylExp_eq_logarithmic_of_ne_zero {h : ℂ} (hh : h ≠ 0)
    (first : Bool) (ν z : ℂ) :
    mathieuCylExp (kind first) ν h z =
      (if first then DLMF.Bessel.hankelH1OnLog else DLMF.Bessel.hankelH2OnLog) ν
        (Complex.log h + z) := by
  cases first <;> simp [kind, mathieuCylExp, DLMF.Bessel.hankelH1OnLog_def,
    DLMF.Bessel.hankelH2OnLog_def, besselJExp_eq_besselJOnLog_of_ne_zero hh,
    besselYExp_eq_besselYOnLog_of_ne_zero hh]

/-- The parameter sector maps into the logarithmic Hankel sector. -/
private theorem tendsto_logSector_parameterSector {h : ℂ} (first : Bool) (δ : ℝ) :
    Tendsto (fun z => Complex.log h + z) (parameterSector first h δ)
      (comap (fun w : ℂ => w - (sign first : ℂ) * I * π / 2)
        (DLMF.Core.logSector (3 * π / 2 - δ))) := by
  rw [Filter.tendsto_comap_iff, DLMF.Core.tendsto_logSector_iff]
  constructor
  · have hr := (tendsto_re_parameterSector first h δ).atTop_add
      (tendsto_const_nhds (x := (Complex.log h).re))
    apply (Real.tendsto_exp_atTop.comp hr).congr
    intro z
    simp [sub_re, add_re, mul_re, mul_im, add_comm]
  · have he := Filter.Eventually.filter_mono
      (show parameterSector first h δ ≤ 𝓟 {z : ℂ |
        sign first * π / 2 - 3 * π / 2 + δ ≤ Complex.arg h + z.im ∧
          Complex.arg h + z.im ≤ sign first * π / 2 + 3 * π / 2 - δ} from inf_le_right)
      (Filter.eventually_principal.mpr fun _ hz => hz)
    filter_upwards [he] with z hz
    change |(Complex.log h + z - (sign first : ℂ) * I * π / 2).im| ≤ _
    simp only [sub_im, add_im, Complex.log_im, div_ofNat_im, mul_im, mul_re, ofReal_re,
      I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The nonzero-scale exponential cylinder has the corresponding Hankel profile estimate. -/
private theorem mathieuCylExp_sub_profile_isBigO_of_ne_zero {h : ℂ} {δ : ℝ} (hh : h ≠ 0)
    (hδ : 0 < δ) (hδπ : δ < 3 * π / 2) (first : Bool) (ν : ℂ) :
    (fun z => mathieuCylExp (kind first) ν h z - profile first ν (Complex.log h + z))
      =O[parameterSector first h δ]
        (fun z => profile first ν (Complex.log h + z) * (Real.exp (-z.re) : ℂ)) := by
  have hraw := DLMF.Bessel.isBigO_hankelOnLog_remainder ν first hδ hδπ 1
  let k := Real.sqrt (2 / π)
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 / π)).ne'
  have hs : (sign first : ℂ) = (if first then 1 else -1) := by cases first <;> simp [sign]
  have ht := tendsto_logSector_parameterSector (h := h) first δ
  rw [hs] at ht
  have hcomp := hraw.comp_tendsto ht
  have herror : (fun z => mathieuCylExp (kind first) ν h z -
      profile first ν (Complex.log h + z)) =O[parameterSector first h δ]
        (fun z => profile first ν (Complex.log h + z) * exp (-(Complex.log h + z))) := by
    have hc := IsBigO.const_mul_right hk hcomp
    refine hc.congr (fun z => ?_) (fun z => ?_)
    · have hpartial : DLMF.Bessel.hankelOnLogPartialSum ν first 1 (Complex.log h + z) =
          profile first ν (Complex.log h + z) := by
        cases first <;> simp [DLMF.Bessel.hankelOnLogPartialSum_def, profile, sign]
      simp only [Function.comp_apply]
      rw [hpartial, mathieuCylExp_eq_logarithmic_of_ne_zero hh first]
      cases first <;> rfl
    · simp only [Function.comp_apply, profile]
      rw [mul_assoc (Real.sqrt (2 / π) : ℂ), ← Complex.exp_add]
      congr 2
      rw [hs]
      push_cast
      ring
  have he : (fun z : ℂ => exp (-(Complex.log h + z))) =O[parameterSector first h δ]
      (fun z => (Real.exp (-z.re) : ℂ)) := by
    refine IsBigO.of_bound (Real.exp (-(Complex.log h).re)) (Eventually.of_forall fun z => ?_)
    rw [norm_exp, Complex.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, neg_re, add_re,
      neg_add_rev, add_comm]
  exact herror.trans <|
    (isBigO_refl (fun z => profile first ν (Complex.log h + z)) _).mul he

/-- Changing Hankel order changes the profile by a constant phase. -/
private theorem profile_change_order (first : Bool) (μ ν w : ℂ) :
    profile first μ w = exp (-(sign first : ℂ) * I * (μ - ν) * π / 2) * profile first ν w := by
  rw [profile, profile, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The leading profile controls the modified Mathieu remainder. -/
private theorem modMathieuM_sub_profile_isBigO {ν h : ℂ} {δ : ℝ} (hadm : ModMathieuAdmissible ν h)
    (hh : h ≠ 0) (hδ : 0 < δ) (hδπ : δ < 3 * π / 2) (first : Bool) :
    (fun z => modMathieuM (kind first) ν z h - profile first ν (Complex.log h + z))
      =O[parameterSector first h δ]
        (fun z => profile first ν (Complex.log h + z) * (Real.exp (-z.re) : ℂ)) := by
  let l := parameterSector first h δ
  let P := fun μ : ℂ => fun z : ℂ => profile first μ (Complex.log h + z)
  let R := fun z : ℂ => (Real.exp (-z.re) : ℂ)
  have hre : Tendsto Complex.re l atTop := tendsto_re_parameterSector first h δ
  have hR : R =o[l] (fun _ => (1 : ℂ)) := isLittleO_exp_neg_re hre
  have hCyl (μ : ℂ) :
      (fun z => mathieuCylExp (kind first) μ h z - P μ z) =O[l] (fun z => P μ z * R z) :=
    mathieuCylExp_sub_profile_isBigO_of_ne_zero hh hδ hδπ first μ
  have hPR (μ : ℂ) : (fun z => P μ z * R z) =o[l] P μ := by
    simpa only [mul_one] using (isBigO_refl (P μ) l).mul_isLittleO hR
  have hCylO (μ : ℂ) : (fun z => ‖mathieuCylExp (kind first) μ h z‖) =O[l] P ν := by
    have hC := ((isBigO_refl (P μ) l).sub_iff_left).mp
      ((hCyl μ).trans (hPR μ).isBigO)
    have hP : P μ =O[l] P ν := by
      refine ((isBigO_refl (P ν) l).const_mul_left
        (exp (-(sign first : ℂ) * I * (μ - ν) * π / 2))).congr_left fun z => ?_
      exact (profile_change_order first μ ν (Complex.log h + z)).symm
    exact (hC.trans hP).norm_left
  let n := modMathieuIndex ν h
  let μ : ℂ := ν + 2 * n
  have hU :
      (fun z => ‖mathieuCylExp (kind first) (ν - 1) h z‖ +
        ‖mathieuCylExp (kind first) ν h z‖ + ‖mathieuCylExp (kind first) (ν + 1) h z‖ +
          ‖mathieuCylExp (kind first) μ h z‖) =O[l] P ν :=
    (((hCylO (ν - 1)).add (hCylO ν)).add (hCylO (ν + 1))).add (hCylO μ)
  have hj₁ : 1 ≤ kind first := by cases first <;> decide
  have hj₄ : kind first ≤ 4 := by cases first <;> decide
  have hTail :
      (fun z => modMathieuM (kind first) ν z h - (-1 : ℂ) ^ n * mathieuCylExp (kind first) μ h z)
        =O[l] (fun z => P ν z * R z) := by
    have ht := (modMathieuM_sub_mathieuCylExp_isBigO_of_admissible _ hj₁ hj₄ hadm hh).mono
      (show l ≤ comap Complex.re atTop from inf_le_left)
    have he := hU.norm_right.mul (isBigO_refl (fun z : ℂ => Real.exp (-z.re)) l)
    have he' := he.congr_right (g₂ := fun z => ‖P ν z * R z‖) (fun z => by
      dsimp only [R]
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le])
    exact ht.trans (isBigO_norm_right.mp he')
  have hLead :
      (fun z => (-1 : ℂ) ^ n * mathieuCylExp (kind first) μ h z - P ν z)
        =O[l] (fun z => P ν z * R z) := by
    have H := (hCyl μ).const_mul_left ((-1 : ℂ) ^ n)
    have he (z : ℂ) : (-1 : ℂ) ^ n * P μ z = P ν z :=
      profile_add_two_mul first ν (Complex.log h + z) n
    have H' := H.const_mul_right (zpow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))
    refine H'.congr (fun z => ?_) (fun z => ?_)
    · rw [mul_sub, he]
    · rw [← mul_assoc, he]
  exact (hTail.add hLead).congr_left (fun z => by ring)

/-- Exponential factorization of the half-angle hyperbolic cosine. -/
theorem cosh_half (z : ℂ) : Complex.cosh (z / 2) = exp (z / 2) * (1 + exp (-z)) / 2 := by
  rw [Complex.cosh, mul_add, mul_one, ← Complex.exp_add, show z / 2 + -z = -(z / 2) by ring]

/-- The factor `1 + exp (-z)` is nonzero on the open right half-plane. -/
theorem one_add_exp_neg_ne_zero {z : ℂ} (hz : 0 < z.re) : 1 + exp (-z) ≠ 0 := by
  have he : ‖exp (-z)‖ < 1 := by rw [norm_exp, neg_re, ← Real.exp_zero]; gcongr; linarith
  intro h
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at he
  exact (lt_irrefl _ he)

/-- The continued square root factor of the prefactor is nonzero on the right half-plane. -/
theorem cosh_half_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.cosh (z / 2) ≠ 0 := by
  rw [cosh_half]
  exact div_ne_zero (mul_ne_zero (exp_ne_zero _) (one_add_exp_neg_ne_zero hz)) (by norm_num)

/-- The asymptotic prefactor equals the profile times its explicit exponential correction. -/
private theorem prefactor_eq_profile_mul {ν h z : ℂ} (hh : h ≠ 0) (first : Bool) :
    modMathieuAsymptoticPrefactor (sign first) ν h z =
      profile first ν (Complex.log h + z) * exp ((sign first : ℂ) * I * h * exp (-z)) /
        (1 + exp (-z)) := by
  let r : ℝ := 2 * π
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : (2 * π * h : ℂ) = (r : ℂ) * h := by push_cast [r]; rfl
  have hk : ((2 * π * h : ℂ) ^ (1 / 2 : ℂ)) =
      (Real.sqrt r : ℂ) * exp (Complex.log h / 2) := by
    rw [hc, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hh),
      Complex.log_ofReal_mul hr hh, add_mul, Complex.exp_add]
    rw [show (Complex.log h * (1 / 2)) = Complex.log h / 2 by ring]
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  have hsqrt : (Real.sqrt r : ℂ) * (Real.sqrt (2 / π) : ℂ) = 2 := by
    norm_cast
    rw [← Real.sqrt_mul hr.le, show r * (2 / π) = 2 * 2 by dsimp [r]; field_simp,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
  rw [modMathieuAsymptoticPrefactor_def, hk, cosh_half, profile, Complex.exp_add (log h) z,
    Complex.exp_log hh]
  rw [show (Real.sqrt r : ℂ) * exp (log h / 2) * (exp (z / 2) * (1 + exp (-z)) / 2) =
      ((Real.sqrt r : ℂ) / 2 * exp ((log h + z) / 2)) * (1 + exp (-z)) by
        rw [show (log h + z) / 2 = log h / 2 + z / 2 by ring, Complex.exp_add]; ring,
    ← div_div,
    show (Real.sqrt r : ℂ) / 2 * exp ((log h + z) / 2) =
      ((Real.sqrt (2 / π) : ℂ) * exp (-(log h + z) / 2))⁻¹ by
        apply eq_inv_of_mul_eq_one_left
        rw [show -(log h + z) / 2 = -((log h + z) / 2) by ring, Complex.exp_neg]
        calc
          _ = ((Real.sqrt r : ℂ) * (Real.sqrt (2 / π) : ℂ)) / 2 *
              (exp ((log h + z) / 2) * (exp ((log h + z) / 2))⁻¹) := by ring
          _ = 1 := by rw [hsqrt, mul_inv_cancel₀ (exp_ne_zero _), mul_one]; norm_num]
  simp only [div_inv_eq_mul]
  congr 1
  rw [mul_left_comm (exp _) (Real.sqrt (2 / π) : ℂ), mul_assoc (Real.sqrt (2 / π) : ℂ),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [Complex.cosh]
  ring

/-- The asymptotic prefactor is nonzero in the open right half-plane. -/
theorem asymptoticPrefactor_ne_zero {σ ν h z : ℂ} (hh : h ≠ 0) (hz : 0 < z.re) :
    modMathieuAsymptoticPrefactor σ ν h z ≠ 0 := by
  have hC : (2 * π * h : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) hh
  rw [modMathieuAsymptoticPrefactor_def,
    Complex.cpow_def_of_ne_zero hC]
  exact div_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _) (cosh_half_ne_zero hz))

/-- The normalized modified Mathieu solution equals `1 + O(exp (-Re z))` in the
sectors of DLMF 28.25.4 and 28.25.5. -/
private theorem normalized_sub_one_isBigO {ν h : ℂ} (hadm : ModMathieuAdmissible ν h) (hh : h ≠ 0)
    (first : Bool) {δ : ℝ} (hδ : 0 < δ) :
    (fun z => modMathieuM (kind first) ν z h / modMathieuAsymptoticPrefactor (sign first) ν h z - 1)
      =O[parameterSector first h δ] (fun z => (Real.exp (-z.re) : ℂ)) := by
  let ε := min δ (π / 2)
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hεπ : ε < 3 * π / 2 := (min_le_right δ (π / 2)).trans_lt (by linarith [Real.pi_pos])
  apply IsBigO.mono _ (parameterSector_mono first h (min_le_left δ (π / 2)))
  let l := parameterSector first h ε
  let P := fun z => profile first ν (Complex.log h + z)
  let R := fun z : ℂ => (Real.exp (-z.re) : ℂ)
  let d := fun z : ℂ => -(sign first : ℂ) * I * h * exp (-z)
  have hM := modMathieuM_sub_profile_isBigO hadm hh hε hεπ first
  have hP (z : ℂ) : P z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 2 / π)).ne')
      (exp_ne_zero _)
  have hdiff : (fun z => modMathieuM (kind first) ν z h / P z - 1) =O[l] R := by
    have H := (isBigO_mul_iff_isBigO_div (Eventually.of_forall hP)).mp
      (hM.congr_left (f₂ := fun z => P z * (modMathieuM (kind first) ν z h / P z - 1))
        (fun z => by
          symm
          rw [mul_sub, ← mul_div_assoc, mul_comm (P z), mul_div_cancel_right₀ _ (hP z), mul_one]))
    exact H.congr_right (fun z => mul_div_cancel_left₀ (R z) (hP z))
  have hre : Tendsto Complex.re l atTop := tendsto_re_parameterSector first h ε
  have he : Tendsto (fun z : ℂ => exp (-z)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Complex.norm_exp, Complex.neg_re] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hre
  have hd : Tendsto d l (𝓝 0) := by simpa [d] using he.const_mul (-(sign first : ℂ) * I * h)
  have hexp : (fun z : ℂ => exp (-z)) =O[l] R := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    rw [one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_exp, neg_re]
  have hdO : d =O[l] R := hexp.const_mul_left _
  have hExp : (fun u : ℂ => exp u - 1) =O[𝓝 0] (fun u => u) := by
    simpa using Complex.exp_sub_sum_range_isBigO_pow 1
  have hE := (hExp.comp_tendsto hd).trans hdO
  have hEbounded : (fun z => exp (d z)) =O[l] (fun _ => (1 : ℂ)) :=
    (hd.cexp).isBigO_one ℂ
  let T := fun z : ℂ => (1 + exp (-z)) * exp (d z)
  have hT : (fun z => T z - 1) =O[l] R := by
    refine (((hexp.mul hEbounded).congr_right (fun z => mul_one (R z))).add hE).congr_left ?_
    intro z; dsimp [T]; ring
  have hTb : T =O[l] (fun _ => (1 : ℂ)) := by
    have hR : R =O[l] (fun _ => (1 : ℂ)) := (isLittleO_exp_neg_re hre).isBigO
    exact ((isBigO_refl _ _).sub_iff_left).mp (hT.trans hR)
  have hb := ((hdiff.mul hTb).congr_right (fun z => mul_one (R z))).add hT
  refine hb.congr' ?_ EventuallyEq.rfl
  filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
  rw [prefactor_eq_profile_mul hh first]
  have ht : T z = (1 + exp (-z)) / exp ((sign first : ℂ) * I * h * exp (-z)) := by
    change (1 + exp (-z)) * exp (d z) = _
    rw [show d z = -((sign first : ℂ) * I * h * exp (-z)) by dsimp [d]; ring,
      Complex.exp_neg ((sign first : ℂ) * I * h * exp (-z)), div_eq_mul_inv]
  rw [ht]
  change _ = modMathieuM (kind first) ν z h /
    (P z * exp ((sign first : ℂ) * I * h * exp (-z)) / (1 + exp (-z))) - 1
  field_simp [hP z, exp_ne_zero, one_add_exp_neg_ne_zero hz]
  ring

end DLMF.Mathieu.HankelExpansion
