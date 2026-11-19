/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.LargeOrder
public import DLMF.Bessel.SecondKind
public import DLMFMathlib.Analysis.SpecificLimits.SecondOrderRecurrence
import DLMF.Bessel.Elementary
import DLMF.Bessel.CylinderMagnitude
import DLMF.Bessel.Basic.AnalyticFamilies
import DLMFMathlib.Analysis.SpecificLimits.AffineRecurrence

/-!
# Minimal solutions and stable recurrence directions

Temme, *Special Functions* (1996), Chapter 13, §§13.3–13.4. Consecutive ratios,
relative growth and normalized backward approximation are distinguished from
large-argument asymptotics.
-/

public noncomputable section
open Filter Asymptotics Complex Set
open scoped Topology Nat Real
namespace DLMF.Bessel

/-- The consecutive lower-parameter ratio of the regularized `₀F₁` kernel,
scaled by the natural parameter, tends to one for every fixed complex argument. -/
theorem tendsto_natCast_mul_regularized0F1_ratio (u : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      regularizedHGFun (∅ : Multiset ℂ) {(n : ℂ) + 2} u /
        regularizedHGFun (∅ : Multiset ℂ) {(n : ℂ) + 1} u) atTop (𝓝 1) := by
  let G : ℕ → ℂ := fun n => (n.factorial : ℂ) *
    regularizedHGFun (∅ : Multiset ℂ) {(n : ℂ) + 1} u
  have hG : Tendsto G atTop (𝓝 1) := by
    convert (tendsto_Gamma_mul_regularized0F1 u).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) using 1
    funext n
    simp only [Function.comp_def, ofReal_natCast, Gamma_nat_eq_factorial, G]
  have hrreal : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    (tendsto_div_add_const 1).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => (n : ℂ) / ((n : ℂ) + 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ofReal_div, ofReal_add, ofReal_natCast, ofReal_one] using
      (continuous_ofReal.tendsto 1).comp hrreal
  have hlim := hr.mul ((hG.comp (tendsto_add_atTop_nat 1)).div hG one_ne_zero)
  simp only [div_self (one_ne_zero : (1 : ℂ) ≠ 0), mul_one] at hlim
  apply hlim.congr'
  filter_upwards [hG.eventually_ne one_ne_zero] with n hn
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnp : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hF : regularizedHGFun (∅ : Multiset ℂ) {(n : ℂ) + 1} u ≠ 0 := by
    exact (mul_ne_zero_iff.mp hn).2
  dsimp only [G, Function.comp_def, Pi.div_apply]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  field_simp [hnf, hnp, hF]


/-- A factorial majorant for `I` of natural order at a positive real argument. -/
theorem norm_besselI_nat_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖besselI n x‖ ≤ Real.exp (x ^ 2 / 4) * (x / 2) ^ n / n.factorial := by
  have h := norm_besselJ_le (ν := (n : ℝ)) (Nat.cast_nonneg n) (I * x)
  have hnorm : ‖I * (x : ℂ)‖ = x := by
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hx.le, one_mul]
  simp only [ofReal_natCast, cpow_natCast, norm_pow, norm_div, hnorm,
    Real.Gamma_nat_eq_factorial] at h
  norm_num only [norm_ofNat] at h
  rw [besselI_nat_eq, norm_mul, norm_pow, norm_neg, norm_I, one_pow, one_mul]
  convert h using 1
  ring

/-- For fixed positive real argument, `I` of natural order tends to zero. -/
theorem tendsto_besselI_nat_order_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => besselI n x) atTop (𝓝 0) := by
  have hbase := (Real.summable_pow_div_factorial (x / 2)).tendsto_atTop_zero
  have hA := hbase.const_mul (Real.exp (x ^ 2 / 4))
  have hnorm : Tendsto (fun n : ℕ => ‖besselI n x‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (norm_besselI_nat_le hx)
    simpa only [mul_zero, mul_div_assoc] using hA
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- For fixed positive real argument, `(n+1)|I_{n+1}(x)|` tends to zero. -/
theorem Real.tendsto_natCast_succ_mul_norm_besselI_nat_succ {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ‖besselI (n + 1 : ℕ) x‖)
      atTop (𝓝 0) := by
  have hbase := (Real.summable_pow_div_factorial (x / 2)).tendsto_atTop_zero
  have hA := hbase.const_mul (Real.exp (x ^ 2 / 4) * (x / 2))
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) ?_
    (by simpa only [mul_zero, mul_div_assoc] using hA)
  intro n
  have h := mul_le_mul_of_nonneg_left (norm_besselI_nat_le hx (n + 1))
    (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))
  convert h using 1
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  ring

/-- The consecutive-order `J` ratio, Temme §13.3, Example 1, pp. 338–339,
synopsis TEM-13-04. -/
theorem tendsto_order_mul_besselJ_ratio {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℂ) * besselJ (n + 1) z / besselJ n z)
      atTop (𝓝 (z / 2)) := by
  have hlim := (tendsto_natCast_mul_regularized0F1_ratio (-(z ^ 2 / 4))).const_mul (z / 2)
  rw [mul_one] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  have hc : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hcp : (z / 2) ^ n ≠ 0 := pow_ne_zero n hc
  have hpow : (z / 2) ^ ((n : ℂ) + 1) = (z / 2) ^ n * (z / 2) := by
    rw [cpow_add _ _ hc, cpow_natCast, cpow_one]
  dsimp only
  rw [besselJ_eq_regularized, besselJ_eq_regularized, hpow, cpow_natCast,
    show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  symm
  calc
    (n : ℂ) * ((z / 2) ^ n * (z / 2) * regularizedHGFun ∅ {(n : ℂ) + 2}
        (-(z ^ 2 / 4))) / ((z / 2) ^ n * regularizedHGFun ∅ {(n : ℂ) + 1}
        (-(z ^ 2 / 4))) =
      ((z / 2) ^ n * ((z / 2) * ((n : ℂ) * regularizedHGFun ∅ {(n : ℂ) + 2}
        (-(z ^ 2 / 4))))) / ((z / 2) ^ n * regularizedHGFun ∅ {(n : ℂ) + 1}
        (-(z ^ 2 / 4))) := by congr 1; ring
    _ = ((z / 2) * ((n : ℂ) * regularizedHGFun ∅ {(n : ℂ) + 2} (-(z ^ 2 / 4)))) /
        regularizedHGFun ∅ {(n : ℂ) + 1} (-(z ^ 2 / 4)) := mul_div_mul_left _ _ hcp
    _ = _ := by ring

/-- For every fixed complex argument, the first-kind Bessel function tends to zero along
natural orders. -/
theorem tendsto_besselJ_nat_order_zero (z : ℂ) :
    Tendsto (fun n : ℕ => besselJ n z) atTop (𝓝 0) := by
  have hbase := (Real.summable_pow_div_factorial (‖z‖ / 2)).tendsto_atTop_zero
  have hlim := hbase.const_mul (Real.exp (‖z‖ ^ 2 / 4))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n : ℕ => ?_)
    (by simpa only [mul_zero, mul_div_assoc] using hlim)
  have h := norm_besselJ_le (ν := (n : ℝ)) (Nat.cast_nonneg n) z
  simp only [ofReal_natCast, cpow_natCast, norm_pow, norm_div, norm_ofNat,
    Real.Gamma_nat_eq_factorial] at h
  convert h using 1; ring

/-- The cross product of adjacent natural-order first- and second-kind solutions has the
nonzero dominant-solution limit at every nonzero principal argument. -/
theorem tendsto_besselJ_nat_mul_besselY_nat_succ {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => besselJ n z * besselY (n + 1) z) atTop
      (𝓝 (-2 / ((Real.pi : ℂ) * z))) := by
  let J : ℕ → ℂ := fun n => besselJ n z
  let Y : ℕ → ℂ := fun n => besselY n z
  have hscaled : Tendsto (fun n : ℕ => (n : ℂ) * J (n + 1) / J n) atTop (𝓝 (z / 2)) := by
    simpa only [J, Nat.cast_add, Nat.cast_one] using tendsto_order_mul_besselJ_ratio hz
  have hJne : ∀ᶠ n in atTop, J n ≠ 0 := by
    filter_upwards [hscaled.eventually_ne (div_ne_zero hz two_ne_zero)] with n hn
    intro he
    simp only [he, div_zero] at hn
    exact hn rfl
  have hinv : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_natCast, ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hratio : Tendsto (fun n : ℕ => J (n + 1) / J n) atTop (𝓝 0) := by
    have h := hscaled.mul hinv
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hcoeff : Tendsto (fun n : ℕ => J (n + 2) / J n) atTop (𝓝 0) := by
    have h := (hratio.comp (tendsto_add_atTop_nat 1)).mul hratio
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hJne] with n hn
    dsimp only [Function.comp_def]
    rw [show n + 1 + 1 = n + 2 by omega]
    field_simp
  have hrec : ∀ᶠ n in atTop,
      J (n + 1) * Y (n + 2) = J (n + 2) / J n * (J n * Y (n + 1)) +
        (-2 / ((Real.pi : ℂ) * z)) := by
    filter_upwards [hJne] with n hn
    have hW := besselJ_succ_mul_besselY_sub_of_ne_zero ((n + 1 : ℕ) : ℂ) hz
    simp only [Nat.cast_add, Nat.cast_one] at hW
    dsimp only [J, Y] at hn ⊢
    push_cast
    rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring] at hW
    field_simp [hn] at hW ⊢
    linear_combination -hW
  have hrec' : ∀ᶠ n in atTop,
      (fun n => J n * Y (n + 1)) (n + 1) =
        (J (n + 2) / J n) • (J n * Y (n + 1)) + (-2 / ((Real.pi : ℂ) * z)) := by
    simpa only [smul_eq_mul, Nat.add_assoc] using hrec
  have h := tendsto_of_eventually_eq_smul_add_of_tendsto_zero
    (u := fun n => J n * Y (n + 1)) hcoeff
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => -2 / ((Real.pi : ℂ) * z)) atTop
      (𝓝 (-2 / ((Real.pi : ℂ) * z)))) hrec'
  simpa only [J, Y, Nat.cast_add, Nat.cast_one, smul_eq_mul] using h

/-- The consecutive-order `Y` ratio, Temme §13.3, Example 1, synopsis TEM-13-04. -/
theorem tendsto_besselY_order_ratio_div {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => besselY (n + 1) z / besselY n z / n)
      atTop (𝓝 (2 / z)) := by
  let J : ℕ → ℂ := fun n => besselJ n z
  let Y : ℕ → ℂ := fun n => besselY n z
  let T : ℕ → ℂ := fun n => J n * Y (n + 1)
  let C : ℂ := -2 / ((Real.pi : ℂ) * z)
  have hC : C ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by
    exact_mod_cast Real.pi_ne_zero) hz)
  have hT : Tendsto T atTop (𝓝 C) := by
    simpa only [T, J, Y, C, Nat.cast_add, Nat.cast_one] using
      tendsto_besselJ_nat_mul_besselY_nat_succ hz
  have hscaled : Tendsto (fun n : ℕ => (n : ℂ) * J (n + 1) / J n) atTop (𝓝 (z / 2)) := by
    simpa only [J, Nat.cast_add, Nat.cast_one] using tendsto_order_mul_besselJ_ratio hz
  have hinv : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_natCast, ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hratio : Tendsto (fun n : ℕ => J (n + 1) / J n) atTop (𝓝 0) := by
    have h := hscaled.mul hinv
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hscaled' : Tendsto (fun n : ℕ => ((n : ℂ) + 1) * J (n + 1) / J n)
      atTop (𝓝 (z / 2)) := by
    simpa only [add_zero] using (hscaled.add hratio).congr (fun n : ℕ => by ring)
  have hlim := ((hT.comp (tendsto_add_atTop_nat 1)).div hT hC).div hscaled'
    (div_ne_zero hz two_ne_zero)
  have hlim' : Tendsto (fun n : ℕ =>
      Y (n + 2) / Y (n + 1) / ((n : ℂ) + 1)) atTop (𝓝 (2 / z)) := by
    convert hlim.congr' ?_ using 1
    · rw [div_self hC]
      field_simp
    filter_upwards [hT.eventually_ne hC,
      (tendsto_add_atTop_nat 1).eventually (hT.eventually_ne hC)] with n hn hn'
    have hJn := (mul_ne_zero_iff.mp hn).1
    have hYn := (mul_ne_zero_iff.mp hn).2
    have hJn' := (mul_ne_zero_iff.mp hn').1
    dsimp only [T, Pi.div_apply, Function.comp_def]
    rw [show n + 1 + 1 = n + 2 by omega]
    field_simp
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show (2 : ℂ) = 1 + 1 by norm_num, add_assoc] using hlim'

/-- First-kind Bessel functions are minimal in the order recurrence,
Temme §13.3, Example 1, synopsis TEM-13-04. -/
theorem tendsto_besselJ_div_besselY_order {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => besselJ n z / besselY n z) atTop (𝓝 0) := by
  have hJ := tendsto_besselJ_nat_order_zero z
  have hT := tendsto_besselJ_nat_mul_besselY_nat_succ hz
  have hC : -2 / ((Real.pi : ℂ) * z) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz)
  have hlim := ((hJ.comp (tendsto_add_atTop_nat 1)).mul hJ).div hT hC
  simp only [zero_mul, zero_div] at hlim
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply hlim.congr'
  filter_upwards [hT.eventually_ne hC] with n hn
  have hJne := (mul_ne_zero_iff.mp hn).1
  have hYne := (mul_ne_zero_iff.mp hn).2
  dsimp only [Function.comp_def, Pi.div_apply]
  push_cast
  field_simp

/-- The consecutive-order `I` ratio, Temme §13.3, Example 1, synopsis TEM-13-04. -/
theorem tendsto_order_mul_besselI_ratio {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℂ) * besselI (n + 1) x / besselI n x)
      atTop (𝓝 (x / 2 : ℂ)) := by
  have hj := tendsto_order_mul_besselJ_ratio (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hx.ne'))
  have hlim := hj.const_mul (-I)
  have ht : (-I) * (I * (x : ℂ) / 2) = (x : ℂ) / 2 := by
    linear_combination -(x : ℂ) / 2 * I_sq
  rw [ht] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  have hp : (-I) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr I_ne_zero)
  dsimp only
  rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by simp, besselI_nat_eq,
    besselI_nat_eq, pow_succ]
  symm
  calc
    (n : ℂ) * ((-I) ^ n * (-I) * besselJ ((n + 1 : ℕ) : ℂ) (I * x)) /
        ((-I) ^ n * besselJ n (I * x)) =
      ((-I) ^ n * ((-I) * ((n : ℂ) * besselJ ((n + 1 : ℕ) : ℂ) (I * x)))) /
        ((-I) ^ n * besselJ n (I * x)) := by congr 1; ring
    _ = ((-I) * ((n : ℂ) * besselJ ((n + 1 : ℕ) : ℂ) (I * x))) /
        besselJ n (I * x) := mul_div_mul_left _ _ hp
    _ = _ := by simp only [Nat.cast_add, Nat.cast_one]; ring

/-- The consecutive-order `K` ratio, Temme §13.3, Example 1, synopsis TEM-13-04. -/
theorem tendsto_besselK_order_ratio_div {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => besselK (n + 1) x / besselK n x / n)
      atTop (𝓝 (2 / x : ℂ)) := by
  let k : ℝ → ℝ := fun ν => (besselK ν x).re
  have hpos (ν : ℝ) : 0 < k ν := by
    obtain ⟨v, hv, hval⟩ := besselK_ofReal_pos ν hx
    simpa only [k, hval, ofReal_re] using hv
  have hcast (ν : ℝ) : besselK ν x = (k ν : ℂ) := by
    obtain ⟨v, _, hval⟩ := besselK_ofReal_pos ν hx
    simp only [k, hval, ofReal_re]
  let R : ℕ → ℝ := fun n => k ((n : ℝ) - 1) / k n / n
  have hRpos (n : ℕ) : 0 ≤ R n := by
    dsimp only [R]
    exact div_nonneg (div_nonneg (hpos _).le (hpos _).le) (Nat.cast_nonneg n)
  have hRle : ∀ᶠ n : ℕ in atTop, R n ≤ (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hk := (Real.strictMonoOn_re_besselK_order hx).monotoneOn
      (mem_Ici.mpr (by linarith : 0 ≤ (n : ℝ) - 1))
      (mem_Ici.mpr (Nat.cast_nonneg n)) (by linarith : (n : ℝ) - 1 ≤ n)
    dsimp only [R]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (hpos n)).mpr hk) hnp.le
  have hR : Tendsto R atTop (𝓝 0) := squeeze_zero'
    (Eventually.of_forall hRpos) hRle
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hreal := hR.const_add (2 / x)
  rw [add_zero] at hreal
  have hcomplex := (continuous_ofReal.tendsto (2 / x)).comp hreal
  convert hcomplex.congr' ?_ using 1
  · norm_cast
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn))
  have hrec := besselK_add_sub (n : ℂ) (Or.inl hx : (x : ℂ) ∈ slitPlane)
  have hminus : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hplus : (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hcenter : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  rw [hminus, hplus, hcast, hcast, hcenter, hcast] at hrec
  have hrecR : 2 * (n : ℝ) / x * k n = k ((n : ℝ) + 1) - k ((n : ℝ) - 1) := by
    exact_mod_cast hrec
  field_simp [hx.ne'] at hrecR
  have heqR : 2 / x + R n = k ((n : ℝ) + 1) / k n / n := by
    dsimp only [R]
    field_simp [(hpos (n : ℝ)).ne', hx.ne', hn0]
    linear_combination hrecR
  dsimp only [Function.comp_def]
  rw [hplus]
  simp only [hcenter]
  rw [hcast, hcast, ← ofReal_div, ← ofReal_div]
  exact congrArg (fun t : ℝ => (t : ℂ)) heqR

/-- The modified first kind is minimal against the signed modified second kind,
Temme §13.3, Example 1, synopsis TEM-13-04. -/
theorem tendsto_besselI_div_signed_besselK_order {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => besselI n x / ((-1 : ℂ) ^ n * besselK n x))
      atTop (𝓝 0) := by
  have hnorm (ν : ℝ) : ‖besselK ν x‖ = (besselK ν x).re := by
    obtain ⟨v, hv, hval⟩ := besselK_ofReal_pos ν hx
    rw [hval, norm_real, Real.norm_of_nonneg hv.le, ofReal_re]
  have hpos : 0 < (besselK 0 x).re := by
    obtain ⟨v, hv, hval⟩ := besselK_ofReal_pos 0 hx
    simp only [ofReal_zero] at hval
    simpa only [hval, ofReal_re] using hv
  have hk (n : ℕ) : (besselK 0 x).re ≤ ‖besselK n x‖ := by
    have hle := (Real.strictMonoOn_re_besselK_order hx).monotoneOn
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
    rw [ofReal_zero, ← hnorm (n : ℝ), ofReal_natCast] at hle
    exact hle
  have hlim := (tendsto_besselI_nat_order_zero hx).norm.div_const ((besselK 0 x).re)
  have hlimzero : Tendsto (fun n : ℕ => ‖besselI n x‖ / (besselK 0 x).re)
      atTop (𝓝 0) := by simpa only [norm_zero, zero_div] using hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlimzero
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos (hk n)

/-- The Bessel normalization makes Miller backward recursion converge,
Temme (13.14), synopsis TEM-13-11. -/
theorem tendsto_miller_besselI {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Tendsto (fun N : ℕ => Complex.SecondOrderRecurrence.millerApproximation
      (fun k => besselI k x) (fun k => (-1 : ℂ) ^ k * besselK k x)
      (fun k => if k = 0 then 1 else 2) (Complex.exp x) N n)
      atTop (𝓝 (besselI n x)) := by
  let f : ℕ → ℂ := fun k => besselI k x
  let g : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * besselK k x
  let weight : ℕ → ℂ := fun k => if k = 0 then 1 else 2
  have hf : HasSum (fun k => weight k * f k) (exp x) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [weight, f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Finset.sum_range_one, ite_true, one_mul, Nat.cast_zero, ofReal_zero, mul_zero,
      cos_zero, mul_one]
      using hasSum_besselI_cos (x : ℂ) 0
  have hnorm (k : ℕ) : ‖g k‖ = (besselK k x).re := by
    obtain ⟨v, hv, hval⟩ := besselK_ofReal_pos (k : ℝ) hx
    simp only [ofReal_natCast] at hval
    simp only [g, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      hval, norm_real, Real.norm_of_nonneg hv.le, ofReal_re]
  have hpos (k : ℕ) : 0 < (besselK k x).re := by
    obtain ⟨v, hv, hval⟩ := besselK_ofReal_pos (k : ℝ) hx
    simp only [ofReal_natCast] at hval
    simpa only [hval, ofReal_re] using hv
  have hmono {j k : ℕ} (hjk : j ≤ k) : (besselK j x).re ≤ (besselK k x).re := by
    have h := (Real.strictMonoOn_re_besselK_order hx).monotoneOn
      (mem_Ici.mpr (Nat.cast_nonneg j)) (mem_Ici.mpr (Nat.cast_nonneg k))
      (by exact_mod_cast hjk : (j : ℝ) ≤ k)
    simpa only [ofReal_natCast] using h
  have hweight (j : ℕ) : ‖weight j‖ ≤ 2 := by
    dsimp only [weight]
    split_ifs <;> norm_num
  have hbound (N : ℕ) :
      ‖f (N + 1) / g (N + 1) * ∑ j ∈ Finset.range (N + 1), weight j * g j‖ ≤
        2 * ((N + 1 : ℕ) : ℝ) * ‖besselI (N + 1 : ℕ) x‖ := by
    rw [Finset.mul_sum]
    calc
      ‖∑ j ∈ Finset.range (N + 1), f (N + 1) / g (N + 1) * (weight j * g j)‖ ≤
          ∑ j ∈ Finset.range (N + 1), ‖f (N + 1) / g (N + 1) * (weight j * g j)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), 2 * ‖besselI (N + 1 : ℕ) x‖ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul, norm_div, hnorm (N + 1), norm_mul, hnorm j]
        have hle := hmono (Nat.le_of_lt (Finset.mem_range.mp hj))
        calc
          ‖f (N + 1)‖ / (besselK (N + 1 : ℕ) x).re *
              (‖weight j‖ * (besselK j x).re) ≤
            ‖f (N + 1)‖ / (besselK (N + 1 : ℕ) x).re *
              (2 * (besselK (N + 1 : ℕ) x).re) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hweight j) hle (hpos j).le (by norm_num))
              (div_nonneg (norm_nonneg _) (hpos (N + 1)).le)
          _ = _ := by
            dsimp only [f]
            field_simp [(hpos (N + 1)).ne']
            exact mul_div_cancel_right₀ _ (hpos (N + 1)).ne'
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hcontamination : Tendsto (fun N => f (N + 1) / g (N + 1) *
      ∑ j ∈ Finset.range (N + 1), weight j * g j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hbound
    have hweighted := (Real.tendsto_natCast_succ_mul_norm_besselI_nat_succ hx).const_mul 2
    simpa only [mul_zero, mul_assoc] using hweighted
  exact Complex.SecondOrderRecurrence.tendsto_millerApproximation (exp_ne_zero _) hf
    (tendsto_besselI_div_signed_besselK_order hx) hcontamination n

end DLMF.Bessel
