/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.ParabolicCylinder.Basic.Functions
import DLMF.ParabolicCylinder.PositiveParameterError
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# The fixed-argument large-positive-parameter cylinder scale

Olver, *Asymptotics and Special Functions*, Chapter 9, §5,
pp. 334–336. The normalization is the canonical Weber
function U(a,z). The uniform Liouville–Green estimate and Binet's formula
give the relative error `O(n⁻¹ᐟ²)` for every real fixed argument.
-/

public noncomputable section
open Filter Asymptotics Set
open scoped Topology
namespace DLMF.Confluent

/-- The positive cylinder phase is linear up to a cubic error at the origin. -/
private theorem abs_parabolicCylinderXiBar_sub_le_cube (t : ℝ) : |parabolicCylinderXiBar t - t|
    ≤ |t| ^ 3 := by
  let f : ℝ → ℝ := fun θ => parabolicCylinderXiBar (t * θ) - t * θ
  let f' : ℝ → ℝ := fun θ => (Real.sqrt ((t * θ) ^ 2 + 1) - 1) * t
  have hD (θ : ℝ) : HasDerivAt f (f' θ) θ := by
    have hd := (hasDerivAt_id θ).const_mul t
    apply (((CylinderUniformExpansion.hasDerivAt_xiBar (t * θ)).comp θ hd).sub hd).congr_deriv
    dsimp only [f']
    ring
  have hB (θ : ℝ) (hθ : θ ∈ Ico (0 : ℝ) 1) : ‖f' θ‖ ≤ |t| ^ 3 := by
    have h₁ : 1 ≤ Real.sqrt ((t * θ) ^ 2 + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have h₂ : Real.sqrt ((t * θ) ^ 2 + 1) - 1 ≤ (t * θ) ^ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (t * θ) ^ 2 + 1 by positivity),
        sq_nonneg (Real.sqrt ((t * θ) ^ 2 + 1) - 1)]
    dsimp only [f']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 h₁)]
    calc
      _ ≤ (t * θ) ^ 2 * |t| := mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
      _ ≤ t ^ 2 * |t| := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.1 hθ.2.le)
            (sq_nonneg t)).trans_eq (mul_one _)) (abs_nonneg _)
      _ = _ := by rw [pow_succ |t| 2, sq_abs]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun θ _ => (hD θ).hasDerivWithinAt) hB
  have h0 : parabolicCylinderXiBar 0 = 0 := by norm_num [parabolicCylinderXiBar]
  simpa only [f, mul_one, mul_zero, h0, sub_zero, Real.norm_eq_abs] using h

/-- The real scale for the fixed-argument large-parameter cylinder function. -/
private def transitionMain (x a : ℝ) : ℝ :=
  Real.sqrt Real.pi * x ^ (x / 2) * Real.exp (-x / 2 - a * Real.sqrt x) / Real.Gamma (x + 1)

/-- The real variable in the uniform positive-cylinder expansion for fixed argument. -/
private def transitionArgument (x a : ℝ) : ℝ := a / (2 * Real.sqrt (x + 1 / 2))

/-- The logarithmic normalization correction in the fixed-argument cylinder scale. -/
private def transitionExponent (x a : ℝ) : ℝ :=
  DLMF.Gamma.binetIntegral x + (1 / 4 - (x + 1) / 2 * Real.log (1 + 1 / (2 * x))) -
    1 / 4 * Real.log (1 + transitionArgument x a ^ 2) +
    (a * Real.sqrt x - (2 * x + 1) * parabolicCylinderXiBar (transitionArgument x a))

/-- The fixed-argument scale and the uniform leading factor differ by an exponential correction. -/
private theorem leadingFactor_div_transitionMain {x : ℝ} (hx : 0 < x) (a : ℝ) :
    PositiveCylinderError.leadingFactor (2 * x + 1) (transitionArgument x a) /
      transitionMain x a = Real.exp (transitionExponent x a) := by
  let t := transitionArgument x a
  have hu : 0 < 2 * x + 1 := by positivity
  have hbase : 0 < 1 + 1 / (2 * x) := by positivity
  have ht : 0 < t ^ 2 + 1 := by positivity
  have HG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hmain : 0 < transitionMain x a := by unfold transitionMain; positivity
  have hleading : 0 < PositiveCylinderError.leadingFactor (2 * x + 1) (transitionArgument x a) := by
    unfold PositiveCylinderError.leadingFactor CylinderUniformExpansion.posAmplitude
    positivity
  rw [← Real.exp_log (div_pos hleading hmain)]
  congr 1
  rw [Real.log_div hleading.ne' hmain.ne']
  have hlog : Real.log (2 * x + 1) =
      Real.log 2 + Real.log x + Real.log (1 + 1 / (2 * x)) := by
    rw [show (2 * x + 1) = 2 * x * (1 + 1 / (2 * x)) by field_simp,
      Real.log_mul (by positivity) hbase.ne', Real.log_mul (by norm_num) hx.ne']
  have hG : Real.log (Real.Gamma (x + 1)) = (x + 1 / 2) * Real.log x - x +
      (1 / 2) * (Real.log 2 + Real.log Real.pi) + DLMF.Gamma.binetIntegral x := by
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',
      DLMF.Gamma.log_Gamma_eq_add_binetIntegral hx,
      Real.log_mul (by norm_num) Real.pi_ne_zero]
    ring
  rw [PositiveCylinderError.leadingFactor_def, CylinderUniformExpansion.posAmplitude,
    transitionMain, Real.log_div (by positivity) HG.ne', hG]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  rw [Real.log_sqrt Real.pi_pos.le, Real.log_rpow hx, Real.log_rpow (by norm_num),
    Real.log_rpow hu, Real.log_rpow ht, Real.log_exp, Real.log_exp, Real.log_exp, hlog,
    transitionExponent]
  rw [add_comm (transitionArgument x a ^ 2)]
  ring

/-- The logarithmic shift from a positive real x to x + 1/2 has an inverse-linear error. -/
private theorem abs_transitionNormalization_le {x : ℝ} (hx : 0 < x) :
    |DLMF.Gamma.binetIntegral x + (1 / 4 - (x + 1) / 2 * Real.log (1 + 1 / (2 * x)))|
      ≤ 1 / (4 * x) := by
  let r := 1 / (2 * x)
  have hr : 0 < r := by positivity
  have hupper : Real.log (1 + r) ≤ r := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + r by positivity)
    linarith
  have hlower : 1 / 4 ≤ (x + 1) / 2 * Real.log (1 + r) := by
    calc
      _ ≤ (x + 1) / 2 * (2 * r / (r + 2)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        dsimp only [r]
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hr.le) (by positivity)
  have h := DLMF.Gamma.binetIntegral_pos_lt hx
  have hmul := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (x + 1) / 2 by positivity)
  have he : (x + 1) / 2 * r = 1 / 4 + 1 / (4 * x) := by
    dsimp only [r]
    field_simp
    norm_num
  have hdom : 1 / (12 * x) ≤ 1 / (4 * x) := by gcongr; linarith
  rw [abs_le]
  rw [he] at hmul
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The logarithmic correction is bounded by a constant times the inverse square root. -/
private theorem abs_transitionExponent_le {x : ℝ} (hx : 1 ≤ x) (a : ℝ) :
    |transitionExponent x a| ≤ (1 + a ^ 2 + |a| ^ 3 + |a|) / Real.sqrt x := by
  let s := Real.sqrt x
  let r := Real.sqrt (x + 1 / 2)
  let u := 2 * x + 1
  let t := transitionArgument x a
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 < s := Real.sqrt_pos.2 hx0
  have hsr : s ≤ r := Real.sqrt_le_sqrt (by linarith)
  have hr : 0 < r := hs.trans_le hsr
  have hu : 0 < u := by dsimp only [u]; positivity
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have hr2 : r ^ 2 = x + 1 / 2 := Real.sq_sqrt (by positivity)
  have hux : u = 2 * r ^ 2 := by dsimp only [u]; rw [hr2]; ring
  have hsx : s ≤ x := by nlinarith [sq_nonneg (s - 1)]
  have ht2 : t ^ 2 ≤ (a ^ 2 / 4) / s := by
    have hsxR : s ≤ r ^ 2 := by rw [hr2]; linarith
    rw [show t = a / (2 * r) from rfl, div_pow, mul_pow, div_div]
    norm_num
    exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
      (mul_le_mul_of_nonneg_left hsxR (by norm_num))
  have hAlog : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg t))
  have hAlin : Real.log (1 + t ^ 2) ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t ^ 2 by positivity)
    linarith
  have hAl : |1 / 4 * Real.log (1 + t ^ 2)| ≤ (a ^ 2 / 16) / s := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 / 4 * ((a ^ 2 / 4) / s) :=
        mul_le_mul_of_nonneg_left (hAlin.trans ht2) (by norm_num)
      _ = _ := by ring
  have hut : u * t = a * r := by
    rw [hux, show t = a / (2 * r) from rfl]
    field_simp
  have hut3 : u * |t| ^ 3 = (|a| ^ 3 / 4) / r := by
    rw [hux, show t = a / (2 * r) from rfl, abs_div, abs_of_pos (by positivity : 0 < 2 * r)]
    field_simp
    ring
  have hrs : r - s ≤ (1 / 2) / s := by
    rw [le_div_iff₀ hs]
    have he : (r - s) * (r + s) = 1 / 2 := by nlinarith [hr2, hs2]
    have hle := mul_le_mul_of_nonneg_left (show s ≤ r + s by linarith) (sub_nonneg.2 hsr)
    linarith [he, hle]
  have hphase : |a * s - u * parabolicCylinderXiBar t| ≤ (|a| / 2 + |a| ^ 3 / 4) / s := by
    have he : a * s - u * parabolicCylinderXiBar t = a * (s - r) - u * (parabolicCylinderXiBar t -
        t) := by
      linear_combination -hut
    rw [he]
    calc
      _ ≤ |a * (s - r)| + |u * (parabolicCylinderXiBar t - t)| := abs_sub _ _
      _ = |a| * (r - s) + u * |parabolicCylinderXiBar t - t| := by
        rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.2 hsr), abs_of_pos hu]
        ring
      _ ≤ |a| * ((1 / 2) / s) + u * |t| ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_left hrs (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_parabolicCylinderXiBar_sub_le_cube t) hu.le)
      _ ≤ |a| * ((1 / 2) / s) + (|a| ^ 3 / 4) / s := by
        rw [hut3]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hs hsr)
      _ = _ := by ring
  have hNorm : |DLMF.Gamma.binetIntegral x +
        (1 / 4 - (x + 1) / 2 * Real.log (1 + 1 / (2 * x)))| ≤ (1 / 4) / s := by
    refine (abs_transitionNormalization_le hx0).trans ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_left (by norm_num) hs hsx
  unfold transitionExponent
  calc
    _ ≤ |DLMF.Gamma.binetIntegral x + (1 / 4 - (x + 1) / 2 * Real.log (1 + 1 / (2 * x))) -
          1 / 4 * Real.log (1 + t ^ 2)| + |a * s - u * parabolicCylinderXiBar t| := abs_add_le _ _
    _ ≤ ((1 / 4) / s + (a ^ 2 / 16) / s) + (|a| / 2 + |a| ^ 3 / 4) / s :=
      add_le_add ((abs_sub _ _).trans (add_le_add hNorm hAl)) hphase
    _ ≤ _ := by
      simp only [← add_div]
      apply div_le_div_of_nonneg_right _ hs.le
      linarith [sq_nonneg a, abs_nonneg a, pow_nonneg (abs_nonneg a) 3]

/-- The exact fixed-argument scale and its relative inverse-square-root error.
Olver, Chapter 9, §5, pp. 334–336. -/
theorem isBigO_parabolicCylinderU_nat_add_half_div_main_sub_one (a : ℝ) :
    (fun n : ℕ => parabolicCylinderU ((n : ℂ) + 1 / 2) a /
      ((Real.sqrt Real.pi * (n : ℝ) ^ ((n : ℝ) / 2) *
        Real.exp (-(n : ℝ) / 2 - a * Real.sqrt n) / Real.Gamma (n + 1) : ℝ) : ℂ) - 1)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-1 / 2 : ℝ)) := by
  let K : ℝ := 1 + a ^ 2 + |a| ^ 3 + |a|
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨C, hC, hUniform⟩ := PositiveCylinderError.error_uniform_parameter_and_tail.1
  refine IsBigO.of_bound (C * Real.exp 1 + 2 * K) ?_
  filter_upwards [eventually_ge_atTop (⌈K ^ 2⌉₊ + 1)] with n hn
  let x : ℝ := n
  let t := transitionArgument x a
  let u := 2 * x + 1
  let s := Real.sqrt x
  have hx1 : 1 ≤ x := by
    have : 1 ≤ n := by omega
    dsimp only [x]
    exact_mod_cast this
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hs : 0 < s := Real.sqrt_pos.2 hx0
  have hsx : s ≤ x := by
    have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
    nlinarith [sq_nonneg (s - 1)]
  have hu : 1 ≤ u := by dsimp only [u]; linarith
  have hsU : s ≤ u := by dsimp only [u]; linarith
  have hKs : K ≤ s := by
    have hKn : K ^ 2 ≤ x := (Nat.le_ceil _).trans (by
      dsimp only [x]
      exact_mod_cast (Nat.le_trans (Nat.le_succ (⌈K ^ 2⌉₊)) hn))
    simpa only [Real.sqrt_sq hK.le] using Real.sqrt_le_sqrt hKn
  have hExp := abs_transitionExponent_le hx1 a
  have hExp1 : |transitionExponent x a| ≤ 1 := hExp.trans ((div_le_one hs).2 hKs)
  let E := Real.exp (transitionExponent x a)
  have hE : ‖(E : ℂ)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans hExp1)
  have hEsub : ‖(E : ℂ) - 1‖ ≤ 2 * (K / s) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.abs_exp_sub_one_le hExp1).trans
      (mul_le_mul_of_nonneg_left hExp (by norm_num))
  have hError : ‖PositiveCylinderError.error u t‖ ≤ C / s :=
    (hUniform u hu t).trans (div_le_div_of_nonneg_left hC.le hs hsU)
  have hargReal : Real.sqrt (2 * u) * t = a := by
    have he : 2 * u = 4 * (x + 1 / 2) := by dsimp only [u]; ring
    rw [he, Real.sqrt_mul (by norm_num)]
    norm_num
    dsimp only [t, transitionArgument]
    have h : 0 < Real.sqrt (x + 1 / 2) := Real.sqrt_pos.2 (by positivity)
    field_simp [h.ne']
  have harg : (Real.sqrt (2 * u) : ℂ) * t = a := by exact_mod_cast hargReal
  have haorder : (u : ℂ) / 2 = (n : ℂ) + 1 / 2 := by
    push_cast [u, x]
    ring
  have hmain : 0 < transitionMain x a := by
    have := Real.Gamma_pos_of_pos (show 0 < x + 1 by positivity)
    unfold transitionMain
    positivity
  have hleading : 0 < PositiveCylinderError.leadingFactor u t := by
    unfold PositiveCylinderError.leadingFactor CylinderUniformExpansion.posAmplitude
    positivity
  have hratio : (PositiveCylinderError.leadingFactor u t : ℂ) / transitionMain x a = E := by
    exact_mod_cast leadingFactor_div_transitionMain hx0 a
  have hc₁ : (transitionMain x a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmain.ne'
  have hc₂ : (PositiveCylinderError.leadingFactor u t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hleading.ne'
  have hTarget : ‖(n : ℝ) ^ (-1 / 2 : ℝ)‖ = s⁻¹ := by
    dsimp only [s, x]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [hTarget]
  have hEq : parabolicCylinderU ((n : ℂ) + 1 / 2) a / (transitionMain x a : ℂ) - 1 =
      PositiveCylinderError.error u t * (E : ℂ) + ((E : ℂ) - 1) := by
    rw [PositiveCylinderError.error_def, harg, haorder, ← hratio]
    field_simp
    ring
  calc
    _ = ‖PositiveCylinderError.error u t * (E : ℂ) + ((E : ℂ) - 1)‖ :=
      congrArg norm hEq
    _ ≤ ‖PositiveCylinderError.error u t‖ * ‖(E : ℂ)‖ + ‖(E : ℂ) - 1‖ := by
      simpa only [norm_mul] using norm_add_le (PositiveCylinderError.error u t * (E : ℂ))
        ((E : ℂ) - 1)
    _ ≤ C / s * Real.exp 1 + 2 * (K / s) :=
      add_le_add (mul_le_mul hError hE (norm_nonneg _) (by positivity)) hEsub
    _ = _ := by ring

end DLMF.Confluent
