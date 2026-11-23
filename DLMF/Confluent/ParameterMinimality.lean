/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Asymptotics.LargeParameter

import DLMF.Confluent.KummerProperties
import DLMF.Confluent.TricomiRotated
import DLMF.Gamma.Asymptotics.Stirling
import DLMFMathlib.Analysis.Asymptotics.IntegralComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Minimal solutions and stable recurrence directions

Temme, *Special Functions* (1996), Chapter 13, §§13.3–13.4. Consecutive ratios,
relative growth and normalized backward approximation are distinguished from
large-argument asymptotics. The upper-parameter Tricomi rate follows from
the Laplace kernel near its saddle. The upper-parameter Kummer rate follows from
positive Gamma moments and comparison with the hyperbolic cosine series. The
lower-parameter Kummer rate follows from the large-denominator expansion and
the Gamma-ratio limit. The lower-parameter Tricomi rate follows from the
power moments of its translated Laplace density.
-/

public noncomputable section
open Complex Filter Asymptotics MeasureTheory Set DLMF.Hypergeometric
open scoped Topology Nat Real
namespace DLMF.Confluent

/-- The real Laplace kernel for the upper-parameter sequence, with the order isolated. -/
private def upperParameterKernel (a c z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (c - a - 1) * (t / (1 + t)) ^ n

/-- The positive-real Laplace integrand in the upper-parameter Kummer formula. -/
private theorem ofReal_upperParameterKernel (a c z : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (upperParameterKernel a c z n t : ℂ) =
      exp (-(z : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) + n - 1) *
        (1 + (t : ℂ)) ^ ((c : ℂ) - (a + n) - 1) := by
  have ht₁ : 0 < 1 + t := by positivity
  have h₁ : ((a : ℂ) + n - 1) = ((a + (n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
  have h₂ : ((c : ℂ) - (a + n) - 1) = ((c - (a + (n : ℝ)) - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have h₃ : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
  rw [h₁, h₂, h₃, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_cpow ht₁.le,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [upperParameterKernel,
    show a + (n : ℝ) - 1 = (a - 1) + n by ring,
    show c - (a + (n : ℝ)) - 1 = (c - a - 1) + -(n : ℝ) by ring,
    Real.rpow_add ht, Real.rpow_add ht₁, Real.rpow_neg ht₁.le,
    Real.rpow_natCast, Real.rpow_natCast, div_pow, div_eq_mul_inv]
  ring

/-- The real Laplace kernel is integrable for every positive upper parameter and argument. -/
private theorem integrableOn_upperParameterKernel {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (c : ℝ) (n : ℕ) :
    IntegrableOn (upperParameterKernel a c z n) (Ioi 0) := by
  have hn : 0 < ((a : ℂ) + n).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    positivity
  have h := (kummerU_laplace_integrable (a := (a : ℂ) + n) (b := c) (z := z)
    hn (by simpa only [Complex.ofReal_re] using hz)).norm
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  rw [← ofReal_upperParameterKernel _ _ _ _ (show 0 < t from ht), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  dsimp only [upperParameterKernel]
  have ht' : 0 < t := ht
  positivity

/-- The exact real integral for the Gamma-normalized upper-parameter solution. -/
private theorem Gamma_mul_kummerU_eq_integral_upperParameterKernel {a z : ℝ}
    (ha : 0 < a) (hz : 0 < z) (c : ℝ) (n : ℕ) :
    Gamma ((a : ℂ) + n) * kummerU ((a : ℂ) + n) c z =
      ((∫ t in Ioi 0, upperParameterKernel a c z n t : ℝ) : ℂ) := by
  have hn : 0 < ((a : ℂ) + n).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    positivity
  rw [kummerU_laplace (b := (c : ℂ)) hn (by simpa only [Complex.ofReal_re] using hz),
    ← mul_assoc, mul_one_div_cancel (Gamma_ne_zero_of_re_pos hn), one_mul]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (upperParameterKernel a c z n t : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht =>
        (ofReal_upperParameterKernel a c z n ht).symm
    _ = _ := integral_ofReal

/-- Express the order-dependent power through its real logarithm on the integration domain. -/
private theorem upperParameterKernel_eq_exp {a c z : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) :
    upperParameterKernel a c z n t =
      Real.exp (-((n : ℝ) * Real.log (1 + t⁻¹) + z * t)) *
        t ^ (a - 1) * (1 + t) ^ (c - a - 1) := by
  have he : t / (1 + t) = (1 + t⁻¹)⁻¹ := by
    have h₁ : 1 + t ≠ 0 := by positivity
    have h₂ : 1 + t⁻¹ ≠ 0 := by positivity
    field_simp [ht.ne', h₁, h₂]
    ring
  have hPow : (t / (1 + t)) ^ n = Real.exp (-((n : ℝ) * Real.log (1 + t⁻¹))) := by
    rw [he, ← Real.rpow_natCast, Real.rpow_def_of_pos (inv_pos.mpr (by positivity)), Real.log_inv]
    congr 1
    ring
  rw [upperParameterKernel, hPow, neg_add, Real.exp_add]
  ring_nf

/-- The logarithm controlling the Tricomi upper-parameter saddle lies between two reciprocals. -/
private theorem log_one_add_inv_bounds {t : ℝ} (ht : 0 < t) :
    (t + 1)⁻¹ ≤ Real.log (1 + t⁻¹) ∧ Real.log (1 + t⁻¹) ≤ t⁻¹ := by
  have hlo := Real.le_log_one_add_of_nonneg (inv_nonneg.2 ht.le)
  have hhi := Real.log_le_sub_one_of_pos (show 0 < 1 + t⁻¹ by positivity)
  refine ⟨?_, by linarith [hhi]⟩
  refine le_trans ?_ hlo
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith

/-- An exponential upper bound from the geometric mean at the Tricomi saddle. -/
private theorem exists_integral_upperParameterKernel_le {a z q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hqz : q < z) (c : ℝ) :
    ∃ C > 0, ∀ n : ℕ, (∫ t in Ioi 0, upperParameterKernel a c z n t) ≤
      C * Real.exp (-2 * Real.sqrt q * Real.sqrt n) := by
  let K := upperParameterKernel a c (z - q) 0
  let B := ∫ t in Ioi (0 : ℝ), K t
  have hZ : 0 < z - q := sub_pos.2 hqz
  have hK : IntegrableOn K (Ioi 0) := integrableOn_upperParameterKernel ha hZ c 0
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    unfold K upperParameterKernel
    positivity
  refine ⟨(B + 1) * Real.exp q, mul_pos (by linarith) (Real.exp_pos _), fun n => ?_⟩
  have hcn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  let E := Real.exp (q - 2 * Real.sqrt q * Real.sqrt n)
  have hpt (t : ℝ) (ht : 0 < t) : upperParameterKernel a c z n t ≤ E * K t := by
    have hT : 0 < t + 1 := by positivity
    have hs := sq_nonneg (Real.sqrt ((n : ℝ) / (t + 1)) - Real.sqrt (q * (t + 1)))
    have hmul : Real.sqrt ((n : ℝ) / (t + 1)) * Real.sqrt (q * (t + 1)) =
        Real.sqrt q * Real.sqrt n := by
      rw [← Real.sqrt_mul (div_nonneg hcn hT.le), ← Real.sqrt_mul hq.le]
      congr 1
      field_simp
    have hAM : 2 * Real.sqrt q * Real.sqrt n ≤ (n : ℝ) / (t + 1) + q * (t + 1) := by
      nlinarith [hs, Real.sq_sqrt (div_nonneg hcn hT.le),
        Real.sq_sqrt (mul_nonneg hq.le hT.le)]
    have hlog := mul_le_mul_of_nonneg_left (log_one_add_inv_bounds ht).1 hcn
    have hE : -((n : ℝ) * Real.log (1 + t⁻¹) + z * t) ≤
        q - 2 * Real.sqrt q * Real.sqrt n + (-(z - q) * t) := by
      rw [div_eq_mul_inv] at hAM
      nlinarith
    dsimp only [K]
    rw [upperParameterKernel_eq_exp ht (n := n), upperParameterKernel_eq_exp ht (n := 0)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    calc
      _ ≤ Real.exp (q - 2 * Real.sqrt q * Real.sqrt n + (-(z - q) * t)) *
          t ^ (a - 1) * (1 + t) ^ (c - a - 1) := by gcongr
      _ = _ := by dsimp only [E]; rw [Real.exp_add]; ring_nf
  have hi := setIntegral_mono_on (integrableOn_upperParameterKernel ha (hq.trans hqz) c n)
    (hK.const_mul E) measurableSet_Ioi (fun t ht => hpt t ht)
  rw [integral_const_mul] at hi
  refine hi.trans ?_
  have hE : E = Real.exp q * Real.exp (-2 * Real.sqrt q * Real.sqrt n) := by
    dsimp only [E]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  calc
    _ = B * Real.exp q * Real.exp (-2 * Real.sqrt q * Real.sqrt n) := by ring
    _ ≤ _ := by gcongr; linarith

/-- On one interval to the right of the saddle, the kernel has an explicit lower bound. -/
private theorem le_integral_upperParameterKernel {a z : ℝ} (ha : 0 < a) (hz : 0 < z)
    (c : ℝ) {n : ℕ} (hn : z ≤ n) :
    let r := Real.sqrt ((n : ℝ) / z)
    let P := |a - 1| + |c - a - 1|
    (3 * r) ^ (-P) * Real.exp (-(2 * z * r + z)) ≤
      ∫ t in Ioi 0, upperParameterKernel a c z n t := by
  intro r P
  have hcn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hr₁ : 1 ≤ r := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt ((le_div_iff₀ hz).2 (by linarith))
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hr₂ : r ^ 2 = n / z := Real.sq_sqrt (div_nonneg hcn hz.le)
  have hnR : (n : ℝ) / r = z * r := by
    rw [div_eq_iff hr.ne']
    calc (n : ℝ) = r ^ 2 * z := (div_eq_iff hz.ne').1 hr₂.symm
      _ = _ := by ring
  let L := (3 * r) ^ (-P) * Real.exp (-(2 * z * r + z))
  have hpt (t : ℝ) (ht : t ∈ Icc r (r + 1)) : L ≤ upperParameterKernel a c z n t := by
    have ht0 : 0 < t := hr.trans_le ht.1
    have ht₁ : 1 ≤ t := hr₁.trans ht.1
    have ht₃ : 1 + t ≤ 3 * r := by linarith [ht.2]
    have hb₁ : (3 * r) ^ (-|a - 1|) ≤ t ^ (a - 1) :=
      (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (neg_nonpos.2 (abs_nonneg _))).trans
        (Real.rpow_le_rpow_of_exponent_le ht₁ (neg_abs_le _))
    have hb₂ : (3 * r) ^ (-|c - a - 1|) ≤ (1 + t) ^ (c - a - 1) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) ht₃ (neg_nonpos.2 (abs_nonneg _))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_abs_le _))
    have hPe : (3 * r) ^ (-P) = (3 * r) ^ (-|a - 1|) * (3 * r) ^ (-|c - a - 1|) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      dsimp only [P]
      ring
    have he₁ : (n : ℝ) * Real.log (1 + t⁻¹) ≤ z * r := by
      calc
        _ ≤ (n : ℝ) * t⁻¹ := mul_le_mul_of_nonneg_left (log_one_add_inv_bounds ht0).2 hcn
        _ ≤ (n : ℝ) * r⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hr ht.1) hcn
        _ = _ := by rw [← div_eq_mul_inv, hnR]
    have he₂ : z * t ≤ z * (r + 1) := mul_le_mul_of_nonneg_left ht.2 hz.le
    have he : Real.exp (-(2 * z * r + z)) ≤
        Real.exp (-((n : ℝ) * Real.log (1 + t⁻¹) + z * t)) := by
      exact Real.exp_le_exp.2 (by linarith)
    rw [upperParameterKernel_eq_exp ht0]
    dsimp only [L]
    rw [hPe]
    calc
      _ ≤ t ^ (a - 1) * (1 + t) ^ (c - a - 1) *
          Real.exp (-((n : ℝ) * Real.log (1 + t⁻¹) + z * t)) := by gcongr
      _ = _ := by ring
  have hS : Icc r (r + 1) ⊆ Ioi 0 := fun t ht => hr.trans_le ht.1
  have hInt := integrableOn_upperParameterKernel ha hz c n
  calc
    _ = ∫ _ in Icc r (r + 1), L := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : r ≤ r + 1)]
      simp only [add_sub_cancel_left, one_smul, L]
    _ ≤ ∫ t in Icc r (r + 1), upperParameterKernel a c z n t :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hInt.mono_set hS) measurableSet_Icc hpt
    _ ≤ _ := setIntegral_mono_set hInt ?_ (Eventually.of_forall hS)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  unfold upperParameterKernel
  positivity

-- The original positive lower-parameter hypothesis is retained.
set_option linter.unusedVariables false in
/-- Upper-parameter Tricomi logarithmic growth, Temme §13.3, Example 7,
p. 341, synopsis TEM-13-07. -/
theorem Real.tendsto_log_norm_kummerU_upper_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log ‖Complex.Gamma (a + n) *
      kummerU (a + n) c z / Complex.Gamma a‖ / Real.sqrt n)
      atTop (𝓝 (-2 * Real.sqrt z)) := by
  let F : ℕ → ℝ := fun n => ∫ t in Ioi 0, upperParameterKernel a c z n t
  let k : ℝ := |a - 1| + |c - a - 1|
  let g : ℕ → ℝ := fun n => Real.log (F n) / Real.sqrt n
  have hN : ∀ᶠ n : ℕ in atTop, z ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_ge_atTop z
  have hFpos (n : ℕ) (hn : z ≤ (n : ℝ)) : 0 < F n := by
    have hr : 0 < Real.sqrt ((n : ℝ) / z) := Real.sqrt_pos.2 (div_pos (hz.trans_le hn) hz)
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity)
      (-k)) (Real.exp_pos _)).trans_le (le_integral_upperParameterKernel ha hz c hn)
  have hNRoot : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hConst (x : ℝ) : Tendsto (fun n : ℕ => x / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hNRoot
  have hLog : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    simp only [← Real.sqrt_eq_rpow] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto g atTop (𝓝 (-2 * Real.sqrt z)) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · let D : ℝ := -k * (Real.log 3 - Real.log z / 2) - z
      have hlower : Tendsto
          (fun n : ℕ => -2 * Real.sqrt z + ((-k / 2) * (Real.log n / Real.sqrt n) +
            D / Real.sqrt n)) atTop (𝓝 (-2 * Real.sqrt z)) := by
        simpa only [mul_zero, add_zero] using ((hLog.const_mul (-k / 2)).add (hConst D)).const_add _
      filter_upwards [hN, hlower.eventually (Ioi_mem_nhds hy)] with n hn hyₙ
      have hnpos : 0 < (n : ℝ) := hz.trans_le hn
      let r := Real.sqrt ((n : ℝ) / z)
      have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
      have hroot : z * r = Real.sqrt z * Real.sqrt n := by
        dsimp only [r]
        rw [Real.sqrt_div hnpos.le]
        have hs : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
        have he := Real.sq_sqrt hz.le
        field_simp [hs.ne']
        nlinarith [he]
      have hlogR : Real.log r = (Real.log n - Real.log z) / 2 := by
        dsimp only [r]
        rw [Real.log_sqrt (by positivity), Real.log_div hnpos.ne' hz.ne']
      have hh := Real.log_le_log
        (show 0 < (3 * r) ^ (-k) * Real.exp (-(2 * z * r + z)) from
          mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))
        (le_integral_upperParameterKernel ha hz c hn)
      rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_mul (by norm_num) hr.ne', hlogR,
        Real.log_exp, show 2 * z * r = 2 * (z * r) by ring, hroot] at hh
      have hden := Real.sqrt_pos.2 hnpos
      exact hyₙ.trans_le (by
        calc
          _ = ((-k) * (Real.log 3 + (Real.log n - Real.log z) / 2) -
              (2 * (Real.sqrt z * Real.sqrt n) + z)) / Real.sqrt n := by
            dsimp only [D]
            field_simp [hden.ne']
            ring
          _ ≤ g n := div_le_div_of_nonneg_right hh hden.le)
    · have hChoice : ∃ q : ℝ, 0 < q ∧ q < z ∧ -2 * Real.sqrt q < y := by
        have hcont : Continuous (fun q : ℝ => -2 * Real.sqrt q) :=
          continuous_const.mul Real.continuous_sqrt
        have hev : ∀ᶠ q in 𝓝[<] z, 0 < q ∧ q < z ∧ -2 * Real.sqrt q < y := by
          filter_upwards [Ioo_mem_nhdsLT hz,
            (hcont.continuousAt.eventually_lt_const hy).filter_mono nhdsWithin_le_nhds]
              with q hq hqy
          exact ⟨hq.1, hq.2, hqy⟩
        exact hev.exists
      obtain ⟨q, hq, hqz, hqy⟩ := hChoice
      obtain ⟨C, hC, hu⟩ := exists_integral_upperParameterKernel_le ha hq hqz c
      have hu' : Tendsto (fun n : ℕ => Real.log C / Real.sqrt n - 2 * Real.sqrt q) atTop
          (𝓝 (-2 * Real.sqrt q)) := by
        simpa only [zero_sub, neg_mul] using (hConst (Real.log C)).sub_const (2 * Real.sqrt q)
      filter_upwards [hN, hu'.eventually_lt_const hqy] with n hn hbound
      have he := Real.log_le_log (hFpos n hn) (hu n)
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at he
      have hden := Real.sqrt_pos.2 (hz.trans_le hn)
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right he hden.le) ?_
      have hnorm : (Real.log C + -2 * Real.sqrt q * Real.sqrt n) / Real.sqrt n =
          Real.log C / Real.sqrt n - 2 * Real.sqrt q := by
        field_simp [hden.ne']
        ring
      rwa [hnorm]
  have hγ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hNorm := hlim.sub (hConst (Real.log (Real.Gamma a)))
  rw [sub_zero] at hNorm
  refine hNorm.congr' ?_
  filter_upwards [hN] with n hn
  rw [Gamma_mul_kummerU_eq_integral_upperParameterKernel ha hz c n,
    Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (hFpos n hn) hγ), Real.log_div (hFpos n hn).ne' hγ.ne',
    sub_div]

/-- The Kummer series evaluated at real arguments. -/
private theorem kummerM_real_series {a b x : ℝ} (hb : 0 < b) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * n.factorial) * x ^ n) (kummerM a b x).re := by
  have hb' : ∀ k : ℕ, (b : ℂ) ≠ -k := not_neg_nat_of_re_pos (by simpa using hb)
  convert Complex.hasSum_re (hasSum_kummerM (a := (a : ℂ)) hb' (z := (x : ℂ))) using 1
  funext n
  simp [kummerMCoeff, pochhammer_ofReal, ← ofReal_natCast, ← ofReal_mul,
    ← ofReal_div, ← ofReal_pow]

/-- The modulus agrees with the nonnegative real value for positive Kummer data. -/
private theorem norm_kummerM_of_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ x) :
    ‖kummerM a b x‖ = (kummerM a b x).re := by
  have hreal : (kummerM (a : ℂ) b x).im = 0 := by
    have h := conj_kummerM (a : ℂ) (b : ℂ) (x : ℂ)
    simp only [conj_ofReal] at h
    have hi := congrArg Complex.im h
    rw [conj_im] at hi
    linarith [hi]
  have he : ((((kummerM (a : ℂ) b x).re : ℝ)) : ℂ) = kummerM a b x := by
    apply Complex.ext
    · simp
    · simp [hreal]
  conv_lhs => rw [← he]
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_re_kummerM_of_nonneg ha hb hx))]

/-- The positive Pochhammer ratios grow more slowly than every geometric sequence. -/
private theorem exists_pochhammer_le_mul_pow_pochhammer {a b q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 1 < q) :
    ∃ C > 0, ∀ n : ℕ, (ascPochhammer ℝ n).eval a ≤
      C * q ^ n * (ascPochhammer ℝ n).eval b := by
  let P (r : ℝ) (n : ℕ) := (ascPochhammer ℝ n).eval r
  let f (n : ℕ) := P a n / (q ^ n * P b n)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hP (r : ℝ) (hr : 0 < r) (n : ℕ) : 0 < P r n := ascPochhammer_pos n r hr
  have hf (n : ℕ) : 0 < f n := div_pos (hP a ha n) (mul_pos (pow_pos hq₀ _) (hP b hb n))
  have hStep (n : ℕ) : f (n + 1) / f n = (a + n) / (b + n) / q := by
    dsimp only [f, P]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    field_simp
    exact div_self (mul_ne_zero (hP a ha n).ne' (hP b hb n).ne')
  have hB : Tendsto (fun n : ℕ => b + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop
  have hRatio : Tendsto (fun n : ℕ => (a + (n : ℝ)) / (b + n)) atTop (𝓝 1) := by
    have h₀ : Tendsto (fun _ : ℕ => a - b) atTop (𝓝 (a - b)) := tendsto_const_nhds
    have h := (h₀.div_atTop hB).add_const 1
    rw [zero_add] at h
    apply h.congr
    intro n
    have hb₀ : b + (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hsum : Summable f := by
    refine summable_of_ratio_test_tendsto_lt_one ((div_lt_one hq₀).2 hq)
      (Eventually.of_forall fun n => (hf n).ne') ?_
    refine (hRatio.div_const q).congr fun n => ?_
    rw [Real.norm_of_nonneg (hf _).le, Real.norm_of_nonneg (hf _).le, hStep]
  obtain ⟨D, hD⟩ := exists_norm_le_of_cauchySeq hsum.hasSum.tendsto_sum_nat.cauchySeq
  refine ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _), fun n => ?_⟩
  have h := (hD n).trans (le_max_left D 1)
  rw [Real.norm_of_nonneg (hf n).le] at h
  exact ((div_le_iff₀ (mul_pos (pow_pos hq₀ _) (hP b hb n))).1 h).trans_eq (by ring)

/-- The half-parameter Pochhammer denominator is the even factorial divided by four to the n. -/
private theorem ascPochhammer_half_mul_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2) * n.factorial = ((2 * n).factorial : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    calc
      _ = ((1 / 2 + (n : ℝ)) * (n + 1)) * ((ascPochhammer ℝ n).eval (1 / 2) * n.factorial) := by
        ring
      _ = _ := by rw [ih]; ring_nf

/-- The half-parameter hypergeometric series is the hyperbolic cosine at twice the square root. -/
private theorem hasSum_cosh_from_half_pochhammer {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => x ^ n / ((ascPochhammer ℝ n).eval (1 / 2) * n.factorial))
      (Real.cosh (2 * Real.sqrt x)) := by
  refine (Real.hasSum_cosh (2 * Real.sqrt x)).congr_fun fun n => ?_
  rw [ascPochhammer_half_mul_factorial, pow_mul, mul_pow, Real.sq_sqrt hx]
  field_simp
  ring

/-- Termwise lower comparison with the half-parameter hyperbolic-cosine series. -/
private theorem exists_exp_sqrt_le_re_kummerM {b z q : ℝ}
    (hb : 0 < b) (hz : 0 < z) (hq : 1 < q) :
    ∃ C > 0, ∀ a > 0, Real.exp (2 * Real.sqrt (a * z / q)) / C ≤ (kummerM a b z).re := by
  obtain ⟨C, hC, hP⟩ := exists_pochhammer_le_mul_pow_pochhammer
    (b := 1 / 2) hb (by norm_num) hq
  refine ⟨2 * C, by positivity, fun a ha => ?_⟩
  have hS := (hasSum_cosh_from_half_pochhammer (show 0 ≤ a * z / q by positivity)).div_const C
  have hM : Real.cosh (2 * Real.sqrt (a * z / q)) / C ≤ (kummerM a b z).re := by
    have hR := kummerM_real_series (a := a) (x := z) hb
    rw [← hS.tsum_eq, ← hR.tsum_eq]
    apply hS.summable.tsum_le_tsum _ hR.summable
    intro n
    have hPa : a ^ n ≤ (ascPochhammer ℝ n).eval a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ascPochhammer_succ_eval]
        gcongr
        · exact (ascPochhammer_pos n a ha).le
        · exact le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hPn := mul_le_mul_of_nonneg_right (hP n)
      (show 0 ≤ (n.factorial : ℝ) by positivity)
    calc
      _ = a ^ n / ((C * q ^ n * (ascPochhammer ℝ n).eval (1 / 2)) * n.factorial) * z ^ n := by
        rw [div_pow, mul_pow]
        ring
      _ ≤ a ^ n / ((ascPochhammer ℝ n).eval b * n.factorial) * z ^ n :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (pow_nonneg ha.le _) (by
            exact mul_pos (ascPochhammer_pos _ _ hb) (by positivity)) hPn)
          (pow_nonneg hz.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hPa (mul_nonneg (ascPochhammer_pos _ _ hb).le
          (Nat.cast_nonneg _))) (pow_nonneg hz.le _)
  refine le_trans ?_ hM
  rw [Real.cosh_eq, ← div_div]
  apply div_le_div_of_nonneg_right _ hC.le
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_add_of_nonneg_right (Real.exp_pos _).le

/-- A positive Gamma moment bound for the half-parameter comparison series. -/
private theorem re_kummerM_le_cosh_moment {b z q : ℝ} (hb : 0 < b) (hz : 0 < z)
    (hq : 1 < q) :
    ∃ C > 0, ∀ a > 0, Real.sqrt (q * z) / Real.sqrt a < 1 →
      (kummerM a b z).re ≤ C * Real.exp (Real.sqrt (q * z) * Real.sqrt a) *
        (1 / (1 - Real.sqrt (q * z) / Real.sqrt a)) ^ a := by
  obtain ⟨C, hC, hP⟩ := exists_pochhammer_le_mul_pow_pochhammer
    (a := 1 / 2) (by norm_num) hb hq
  refine ⟨C, hC, fun a ha hr₁ => ?_⟩
  let s := Real.sqrt a
  let m := Real.sqrt (q * z)
  let r := m / s
  have hs : 0 < s := Real.sqrt_pos.2 ha
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hm : 0 < m := Real.sqrt_pos.2 (mul_pos hq₀ hz)
  have hr : 0 < 1 - r := sub_pos.2 hr₁
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  let B (k : ℕ) := (ascPochhammer ℝ k).eval (1 / 2) * (k.factorial : ℝ)
  let W : ℝ → ℝ := fun t => Real.exp (m * s) / Real.Gamma a *
    (Real.exp (-(1 - r) * t) * t ^ (a - 1))
  let F (k : ℕ) (t : ℝ) := (q * z) ^ k / (B k * Real.Gamma a) *
    (Real.exp (-t) * t ^ (a + (k : ℝ) - 1))
  have hW : IntegrableOn W (Ioi 0) := by
    have h := integrableOn_exp_mul_rpow_mul_one_add_pow (s := a - 1) (by linarith) hr 0
    simpa only [W, IntegrableOn, pow_zero, mul_one] using
      h.const_mul (Real.exp (m * s) / Real.Gamma a)
  have hFi (k : ℕ) : IntegrableOn (F k) (Ioi 0) :=
    (Real.GammaIntegral_convergent (show 0 < a + (k : ℝ) by positivity)).const_mul _
  have hFval (k : ℕ) : (∫ t in Ioi 0, F k t) =
      (ascPochhammer ℝ k).eval a * (q * z) ^ k / B k := by
    dsimp only [F]
    rw [integral_const_mul, ← Real.Gamma_eq_integral (by positivity : 0 < a + (k : ℝ))]
    have hGk : Real.Gamma (a + k) = (ascPochhammer ℝ k).eval a * Real.Gamma a := by
      have he := Gamma_add_nat_eq_pochhammer_mul_Gamma
        (α := (a : ℂ)) (by simpa only [Complex.ofReal_re] using ha) k
      simp only [pochhammer_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_add,
        Complex.Gamma_ofReal, ← Complex.ofReal_mul] at he
      exact Complex.ofReal_inj.mp he
    rw [hGk]
    have hB : 0 < B k := mul_pos (ascPochhammer_pos k _ (by norm_num)) (by positivity)
    field_simp
  have hBW (t : ℝ) (ht : 0 < t) : 2 * Real.sqrt (q * z * t) ≤ m * s + r * t := by
    rw [Real.sqrt_mul (mul_nonneg hq₀.le hz.le)]
    have hT := Real.sq_sqrt ht.le
    have h := sq_nonneg (s - Real.sqrt t)
    have h' : 2 * s * Real.sqrt t ≤ s ^ 2 + t := by
      nlinarith [h, hT]
    change 2 * (m * Real.sqrt t) ≤ m * s + (m / s) * t
    have he : m * s + (m / s) * t = m * (s ^ 2 + t) / s := by
      field_simp
    rw [he, le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_left h' hm.le]
  have hSum (N : ℕ) (t : ℝ) (ht : 0 < t) :
      (∑ k ∈ Finset.range N, F k t) ≤ W t := by
    have hpiece (k : ℕ) : F k t =
        (Real.exp (-t) * t ^ (a - 1) / Real.Gamma a) * ((q * z * t) ^ k / B k) := by
      dsimp only [F]
      rw [show a + (k : ℝ) - 1 = (a - 1) + k by ring, Real.rpow_add ht,
        Real.rpow_natCast, mul_pow]
      ring
    simp only [hpiece, ← Finset.mul_sum]
    let u := 2 * Real.sqrt (q * z * t)
    have hhs := hasSum_cosh_from_half_pochhammer (show 0 ≤ q * z * t by positivity)
    have ht₁ : (∑ k ∈ Finset.range N, (q * z * t) ^ k / B k) ≤ Real.cosh u := by
      rw [← hhs.tsum_eq]
      apply hhs.summable.sum_le_tsum
      intro n _
      exact div_nonneg (pow_nonneg (by positivity) _)
        (mul_nonneg (ascPochhammer_pos n _ (by norm_num)).le (Nat.cast_nonneg _))
    have hcosh : Real.cosh u ≤ Real.exp u := by
      rw [Real.cosh_eq]
      have hE : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.2
        (by dsimp only [u]; linarith [Real.sqrt_nonneg (q * z * t)])
      linarith [hE]
    have hnorm : 0 ≤ Real.exp (-t) * t ^ (a - 1) / Real.Gamma a := by positivity
    calc
      _ ≤ (Real.exp (-t) * t ^ (a - 1) / Real.Gamma a) * Real.exp (m * s + r * t) :=
        mul_le_mul_of_nonneg_left (ht₁.trans (hcosh.trans (Real.exp_le_exp.2 (hBW t ht)))) hnorm
      _ = _ := by
        dsimp only [W]
        rw [Real.exp_add]
        have hE : Real.exp (-t) * Real.exp (r * t) = Real.exp (-(1 - r) * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hE]
        ring
  have hTerm (k : ℕ) :
      (ascPochhammer ℝ k).eval a / ((ascPochhammer ℝ k).eval b * k.factorial) * z ^ k
        ≤ C * (∫ t in Ioi 0, F k t) := by
    have hbk := mul_le_mul_of_nonneg_right (hP k) (show 0 ≤ (k.factorial : ℝ) by positivity)
    have hp := ascPochhammer_pos k a ha
    rw [hFval k]
    have hB : 0 < B k := mul_pos (ascPochhammer_pos k _ (by norm_num)) (by positivity)
    have hD : B k / (C * q ^ k) ≤ (ascPochhammer ℝ k).eval b * k.factorial := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [B]
      linear_combination hbk
    calc
      _ ≤ (ascPochhammer ℝ k).eval a / (B k / (C * q ^ k)) * z ^ k :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hp.le (by positivity) hD) (by positivity)
      _ = _ := by rw [div_div_eq_mul_div, mul_pow]; ring
  have hUpper : (kummerM a b z).re ≤ C * (∫ t in Ioi 0, W t) := by
    apply le_of_tendsto (kummerM_real_series hb).tendsto_sum_nat
    refine Eventually.of_forall fun N => ?_
    calc
      _ ≤ ∑ k ∈ Finset.range N, C * (∫ t in Ioi 0, F k t) :=
        Finset.sum_le_sum fun k _ => hTerm k
      _ = C * (∫ t in Ioi 0, ∑ k ∈ Finset.range N, F k t) := by
        rw [← Finset.mul_sum, integral_finsetSum _ (fun k _ => hFi k)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrable_finsetSum _ (fun k _ => hFi k))
          hW measurableSet_Ioi fun t ht => hSum N t ht) hC.le
  refine hUpper.trans_eq ?_
  dsimp only [W]
  rw [integral_const_mul]
  have hI : (∫ t in Ioi 0, Real.exp (-(1 - r) * t) * t ^ (a - 1)) =
      (1 / (1 - r)) ^ a * Real.Gamma a := by
    simpa only [mul_comm, neg_mul, mul_neg] using Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  rw [hI]
  change C * (Real.exp (m * s) / Real.Gamma a * ((1 / (1 - r)) ^ a * Real.Gamma a)) =
    C * Real.exp (m * s) * (1 / (1 - r)) ^ a
  field_simp [hΓ.ne']

/-- The normalized logarithm of the positive real Kummer function as its first parameter grows. -/
private theorem tendsto_log_re_kummerM_atTop {b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    Tendsto (fun a : ℝ => Real.log (kummerM a b z).re / Real.sqrt a)
      atTop (𝓝 (2 * Real.sqrt z)) := by
  have hConst (C : ℝ) : Tendsto (fun a : ℝ => C / Real.sqrt a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have ha₀ : ∀ᶠ a : ℝ in atTop, 0 < a := eventually_gt_atTop 0
  have hChoose (f : ℝ → ℝ) (hf : ContinuousAt f 1) {t : ℝ} (ht : f 1 < t) :
      ∃ q : ℝ, 1 < q ∧ f q < t := by
    have hq : ∀ᶠ q : ℝ in 𝓝[>] (1 : ℝ), 1 < q := self_mem_nhdsWithin
    have hev : ∀ᶠ q in 𝓝[>] (1 : ℝ), 1 < q ∧ f q < t :=
      hq.and ((hf.eventually_lt_const ht).filter_mono nhdsWithin_le_nhds)
    exact hev.exists
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hf : ContinuousAt (fun q : ℝ => -(2 * Real.sqrt (z / q))) 1 :=
      (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.div continuousAt_id one_ne_zero))).neg
    obtain ⟨q, hq, htq⟩ := hChoose _ hf (t := -t) (by simpa only [div_one] using neg_lt_neg ht)
    obtain ⟨C, hC, hCbound⟩ := exists_exp_sqrt_le_re_kummerM hb hz hq
    have ht₁ : t < 2 * Real.sqrt (z / q) := neg_lt_neg_iff.mp htq
    have hL : Tendsto (fun a : ℝ => 2 * Real.sqrt (z / q) - Real.log C / Real.sqrt a)
        atTop (𝓝 (2 * Real.sqrt (z / q))) := by
      simpa only [sub_zero] using (hConst (Real.log C)).const_sub (2 * Real.sqrt (z / q))
    filter_upwards [ha₀, hL.eventually (Ioi_mem_nhds ht₁)] with a ha hta
    have h := Real.log_le_log (div_pos (Real.exp_pos _) hC) (hCbound a ha)
    rw [Real.log_div (Real.exp_pos _).ne' hC.ne', Real.log_exp,
      show a * z / q = a * (z / q) by ring, Real.sqrt_mul ha.le] at h
    refine hta.trans_le ?_
    have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    calc
      _ = (2 * (Real.sqrt a * Real.sqrt (z / q)) - Real.log C) / Real.sqrt a := by
        field_simp [hsq.ne']
      _ ≤ _ := div_le_div_of_nonneg_right h hsq.le
  · have hf : Continuous (fun q : ℝ => 2 * Real.sqrt (q * z)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.mul_const z))
    obtain ⟨q, hq, htq⟩ := hChoose _ hf.continuousAt (by simpa using ht)
    let m := Real.sqrt (q * z)
    have hm : 0 < m := Real.sqrt_pos.2 (mul_pos (zero_lt_one.trans hq) hz)
    have hhalf : ∀ᶠ a : ℝ in atTop, 2 * m < Real.sqrt a :=
      Real.tendsto_sqrt_atTop.eventually_gt_atTop (2 * m)
    obtain ⟨C, hC, hCbound⟩ := re_kummerM_le_cosh_moment hb hz hq
    have hU : Tendsto (fun a : ℝ => 2 * m + (Real.log C + 2 * m ^ 2) / Real.sqrt a)
        atTop (𝓝 (2 * m)) := by
      simpa only [add_zero] using (hConst (Real.log C + 2 * m ^ 2)).const_add (2 * m)
    filter_upwards [ha₀, hhalf, hU.eventually_lt_const htq] with a ha hhalf hat
    let s := Real.sqrt a
    let r := m / s
    have hs : 0 < s := Real.sqrt_pos.2 ha
    have hrhalf : r < 1 / 2 := (div_lt_iff₀ hs).2 (by linarith)
    have hr₁ : r < 1 := hrhalf.trans (by norm_num)
    have hbase : 0 < 1 - r := sub_pos.2 hr₁
    have hlog : Real.log (1 / (1 - r)) ≤ r + 2 * r ^ 2 := by
      calc
        _ ≤ 1 / (1 - r) - 1 := Real.log_le_sub_one_of_pos (div_pos one_pos hbase)
        _ = r / (1 - r) := by field_simp; ring
        _ ≤ _ := by
          rw [div_le_iff₀ hbase]
          nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1 - 2 * r by linarith)]
    have hpos : 0 < (kummerM a b z).re :=
      zero_lt_one.trans_le (one_le_re_kummerM_of_nonneg ha.le hb hz.le)
    have h := Real.log_le_log hpos (hCbound a ha hr₁)
    change Real.log (kummerM a b z).re ≤
      Real.log (C * Real.exp (m * s) * (1 / (1 - r)) ^ a) at h
    rw [Real.log_mul (mul_pos hC (Real.exp_pos _)).ne'
        (Real.rpow_pos_of_pos (div_pos one_pos hbase) _).ne',
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_rpow (div_pos one_pos hbase)] at h
    have he : a * (r + 2 * r ^ 2) = m * s + 2 * m ^ 2 := by
      calc
        _ = s ^ 2 * (r + 2 * r ^ 2) := by rw [Real.sq_sqrt ha.le]
        _ = _ := by
          dsimp only [r]
          field_simp [hs.ne']
    have hbound : Real.log (kummerM a b z).re ≤ Real.log C + m * s + a * (r + 2 * r ^ 2) := by
      linarith only [h, mul_le_mul_of_nonneg_left hlog ha.le]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hbound hs.le) ?_
    rw [he]
    change (Real.log C + m * s + (m * s + 2 * m ^ 2)) / s < t
    have hn : (Real.log C + m * s + (m * s + 2 * m ^ 2)) / s =
        2 * m + (Real.log C + 2 * m ^ 2) / s := by
      field_simp [hs.ne']
      ring
    rwa [hn]

/-- Gamma normalization of the upper-parameter Kummer sequence has polynomial growth. -/
private theorem tendsto_upperParameter_gamma_ratio (a c : ℝ) :
    Tendsto (fun n : ℕ => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c) /
      (n : ℂ) ^ ((c : ℂ) - 1)) atTop (𝓝 1) := by
  have h := (DLMF.Gamma.Gamma_ratio_power (a := (a : ℂ)) (b := (a : ℂ) + 1 - c)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_natCast]
  have h₁ : (n : ℂ) + ((a : ℂ) + 1 - c) = a + n + 1 - c := by ring
  have h₂ : (a : ℂ) - ((a : ℂ) + 1 - c) = (c : ℂ) - 1 := by ring
  rw [h₁, h₂, add_comm (n : ℂ) (a : ℂ)]

/-- Upper-parameter Kummer logarithmic growth, Temme §13.3, Example 7,
p. 341, synopsis TEM-13-07. -/
theorem Real.tendsto_log_norm_kummerM_upper_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun n : ℕ => Real.log ‖Complex.Gamma (a + n) *
      kummerM (a + n) c z / Complex.Gamma (a + n + 1 - c)‖ / Real.sqrt n)
      atTop (𝓝 (2 * Real.sqrt z)) := by
  let Q : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c)
  let R : ℕ → ℝ := fun n => ‖Q n / (n : ℂ) ^ ((c : ℂ) - 1)‖
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp hNat
  have hN : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [norm_one] using (tendsto_upperParameter_gamma_ratio a c).norm
  have hR₀ : ∀ᶠ n in atTop, 0 < R n := hR.eventually (Ioi_mem_nhds zero_lt_one)
  have hlogR := (Real.continuousAt_log one_ne_zero).tendsto.comp hR
  rw [Real.log_one] at hlogR
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  simp only [← Real.sqrt_eq_rpow] at hlog
  have hLogQ : Tendsto (fun n : ℕ => Real.log ‖Q n‖ / Real.sqrt n) atTop (𝓝 0) := by
    have h := (hlogR.div_atTop hS).add ((hlog.comp hNat).const_mul (c - 1))
    simp only [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hN, hR₀] with n hn hr
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    have hp : 0 < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn₀ _
    have hpc : (n : ℂ) = (((n : ℝ) : ℂ)) := by push_cast; rfl
    have hRn : R n = ‖Q n‖ / (n : ℝ) ^ (c - 1) := by
      dsimp only [R]
      rw [norm_div, hpc, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.sub_re,
        Complex.ofReal_re, Complex.one_re]
    have hQ₀ : 0 < ‖Q n‖ := by
      rw [hRn] at hr
      exact (div_pos_iff_of_pos_right hp).1 hr
    simp only [Function.comp_apply, hRn, Real.log_div hQ₀.ne' hp.ne', Real.log_rpow hn₀]
    ring
  have hShift : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop a hNat
  have hRatio : Tendsto (fun n : ℕ => Real.sqrt (a + n) / Real.sqrt n) atTop (𝓝 1) := by
    have hA : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    have h := (hA.div_atTop hNat).const_add 1
    rw [add_zero] at h
    have hnorm : Tendsto (fun n : ℕ => (a + n) / (n : ℝ)) atTop (𝓝 1) := by
      refine h.congr' ?_
      filter_upwards [hN] with n hn
      have hn₀ : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      field_simp
      ring
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
    rw [Real.sqrt_one] at hs
    refine hs.congr fun n => ?_
    simp only [Function.comp_apply, Real.sqrt_div (by positivity : 0 ≤ a + (n : ℝ))]
  have hRate : Tendsto (fun n : ℕ => Real.log ‖kummerM (a + n) c z‖ / Real.sqrt n)
      atTop (𝓝 (2 * Real.sqrt z)) := by
    have h := ((tendsto_log_re_kummerM_atTop hc hz).comp hShift).mul hRatio
    rw [mul_one] at h
    refine h.congr fun n => ?_
    have ha₀ : 0 < a + (n : ℝ) := by positivity
    have hroot := Real.sqrt_pos.2 ha₀
    simp only [Function.comp_apply, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
      norm_kummerM_of_nonneg ha₀.le hc hz.le]
    field_simp [hroot.ne']
  have h := hLogQ.add hRate
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hR₀] with n hr
  have hQ₀ : ‖Q n‖ ≠ 0 := by
    intro hzero
    simp only [R, norm_div, hzero, zero_div, lt_self_iff_false] at hr
  have ha₀ : 0 ≤ a + (n : ℝ) := by positivity
  have hM₀ : ‖kummerM (a + n) c z‖ ≠ 0 := by
    have hpos := zero_lt_one.trans_le (one_le_re_kummerM_of_nonneg ha₀ hc hz.le)
    rw [← norm_kummerM_of_nonneg ha₀ hc hz.le, Complex.ofReal_add, Complex.ofReal_natCast] at hpos
    exact hpos.ne'
  have he : Gamma ((a : ℂ) + n) * kummerM (a + n) c z / Gamma (a + n + 1 - c) =
      Q n * kummerM (a + n) c z := by
    dsimp only [Q]
    ring
  rw [he, norm_mul, Real.log_mul hQ₀ hM₀, add_div]

/-- The upper-parameter Tricomi solution is minimal, Temme §13.3, Example 7,
synopsis TEM-13-07. -/
theorem Real.tendsto_kummerU_div_kummerM_upper_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    Tendsto (fun n : ℕ =>
      (Complex.Gamma (a + n) * kummerU (a + n) c z / Complex.Gamma a) /
        (Complex.Gamma (a + n) * kummerM (a + n) c z /
          Complex.Gamma (a + n + 1 - c))) atTop (𝓝 0) := by
  let A : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) * kummerU (a + n) c z / Gamma a
  let B : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) * kummerM (a + n) c z /
    Gamma ((a : ℂ) + n + 1 - c)
  let Q : ℕ → ℂ := fun n => Gamma ((a : ℂ) + n) / Gamma ((a : ℂ) + n + 1 - c)
  have hZ : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
  have hS : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hU : ∀ᶠ n in atTop, Real.log ‖A n‖ / Real.sqrt n < -Real.sqrt z :=
    (Real.tendsto_log_norm_kummerU_upper_parameter ha hc hz).eventually_lt_const (by linarith)
  have hQ : Tendsto (fun n : ℕ => Q n / (n : ℂ) ^ ((c : ℂ) - 1)) atTop (𝓝 1) :=
    tendsto_upperParameter_gamma_ratio a c
  have hQNorm : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖Q n / (n : ℂ) ^ ((c : ℂ) - 1)‖ := by
    have h := hQ.norm
    rw [norm_one] at h
    exact h.eventually (Ioi_mem_nhds (by norm_num))
  let g : ℕ → ℝ := fun n => 2 * (n : ℝ) ^ (1 - c) * Real.exp (-Real.sqrt z * Real.sqrt n)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (2 * (1 - c)) (Real.sqrt z) hZ).comp hS).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    have hp : Real.sqrt (n : ℝ) ^ (2 * (1 - c)) = (n : ℝ) ^ (1 - c) := by
      rw [Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [Function.comp_apply, hp, g]
    ring
  show Tendsto (fun n : ℕ => A n / B n) atTop (𝓝 0)
  refine squeeze_zero_norm' (a := g) ?_ hg
  filter_upwards [hU, hQNorm, eventually_gt_atTop (0 : ℕ)] with n hu hq hn
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hs := Real.sqrt_pos.2 hn₀
  have hA : ‖A n‖ ≤ Real.exp (-Real.sqrt z * Real.sqrt n) := by
    by_cases hA0 : ‖A n‖ = 0
    · rw [hA0]
      positivity
    · exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0))).1
        ((div_lt_iff₀ hs).1 hu).le
  have hp : 0 < (n : ℝ) ^ (c - 1) := Real.rpow_pos_of_pos hn₀ _
  have hQn : (n : ℝ) ^ (c - 1) / 2 ≤ ‖Q n‖ := by
    have hpc : (n : ℂ) = (((n : ℝ) : ℂ)) := by push_cast; rfl
    rw [norm_div, hpc, Complex.norm_cpow_eq_rpow_re_of_pos hn₀, Complex.sub_re,
      Complex.ofReal_re, Complex.one_re] at hq
    have h := (lt_div_iff₀ hp).1 hq
    linarith [h]
  have hMn : 1 ≤ ‖kummerM ((a : ℂ) + n) c z‖ := by
    have ha' : 0 ≤ a + (n : ℝ) := by positivity
    have hm := (one_le_re_kummerM_of_nonneg ha' hc hz.le).trans (Complex.re_le_norm _)
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using hm
  have hBn : (n : ℝ) ^ (c - 1) / 2 ≤ ‖B n‖ := by
    calc
      _ ≤ ‖Q n‖ := hQn
      _ ≤ ‖Q n‖ * ‖kummerM ((a : ℂ) + n) c z‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hMn (norm_nonneg _)
      _ = _ := by
        rw [← norm_mul]
        dsimp only [Q, B]
        ring_nf
  rw [norm_div]
  calc
    _ ≤ Real.exp (-Real.sqrt z * Real.sqrt n) / ((n : ℝ) ^ (c - 1) / 2) :=
      div_le_div₀ (Real.exp_pos _).le hA (half_pos hp) hBn
    _ = g n := by
      have he : 1 - c = -(c - 1) := by ring
      dsimp only [g]
      rw [he, Real.rpow_neg hn₀.le]
      ring

-- The original positive-parameter interface is retained.
set_option linter.unusedVariables false in
/-- The normalized lower-parameter Kummer solution, Temme §13.3, Example 8,
p. 342, synopsis TEM-13-07. -/
theorem Real.isEquivalent_kummerM_lower_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    (fun n : ℕ => Complex.Gamma (c + n - a) * kummerM a (c + n) z /
      Complex.Gamma (c + n)) ~[atTop] (fun n : ℕ => (n : ℂ) ^ (-(a : ℂ))) := by
  have hB := kummerM_large_b (a : ℂ) (z : ℂ) 1
  simp only [Finset.sum_range_one, pochhammer_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    div_one, pow_zero, pow_one] at hB
  have hI : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    rw [Complex.ofReal_zero] at h
    exact h.congr fun x => Complex.ofReal_inv x
  have hM : Tendsto (fun t : ℝ => kummerM a t z) atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using (hB.trans_tendsto hI).add_const (1 : ℂ)
  have hMN := hM.comp (tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hRatio := (DLMF.Gamma.Gamma_ratio_power (a := (c : ℂ) - a) (b := (c : ℂ))).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply isEquivalent_of_tendsto_one
  rw [← mul_one (1 : ℂ)]
  refine (hRatio.mul hMN).congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_natCast, Pi.div_apply]
  have h₁ : (n : ℂ) + ((c : ℂ) - a) = c + n - a := by ring
  have h₂ : (c : ℂ) - a - c = -a := by ring
  rw [h₁, h₂, add_comm (n : ℂ) (c : ℂ)]
  ring

/-- Tricomi's translated Laplace density, extended by zero below its left endpoint. -/
private def lowerParameterDensity (a c z : ℝ) (s : ℝ) : ℝ :=
  (Ioi (1 : ℝ)).indicator (fun t => Real.exp (-z * t) * (t - 1) ^ (a - 1) * t ^ (c - a)) s

/-- Weighted moments of the translated density, expressed by the Laplace integral for `U`. -/
private lemma lowerParameterDensity_moment {a c z : ℝ} (ha : 0 < a) (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun t => lowerParameterDensity a c z t * t ^ n) (Ioi 0) ∧
      kummerU a (c + (n + 1 : ℕ)) z =
        Complex.exp z / Gamma a *
          (((∫ t in Ioi (0 : ℝ), lowerParameterDensity a c z t * t ^ n) : ℝ) : ℂ) := by
  let K (t : ℝ) := Real.exp (-z * t) * t ^ (a - 1) * (1 + t) ^ (c + (n : ℝ) - a)
  let H (s : ℝ) := (Real.exp (-z * s) * (s - 1) ^ (a - 1) * s ^ (c - a)) * s ^ n
  have hK (t : ℝ) (ht : 0 < t) :
      (K t : ℂ) = exp (-(z : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
        (1 + (t : ℂ)) ^ ((c : ℂ) + (n + 1 : ℕ) - a - 1) := by
    have h₁ : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h₂ : ((c : ℂ) + (n + 1 : ℕ) - a - 1) = ((c + (n : ℝ) - a : ℝ) : ℂ) := by
      push_cast
      ring
    have h₃ : 1 + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
    rw [h₁, h₂, h₃, ← ofReal_cpow ht.le, ← ofReal_cpow (by positivity : 0 ≤ 1 + t),
      ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul]
  have haC : 0 < (a : ℂ).re := by simpa only [ofReal_re]
  have hzC : 0 < (z : ℂ).re := by simpa only [ofReal_re]
  have hiK : IntegrableOn K (Ioi 0) := by
    refine IntegrableOn.congr_fun (kummerU_laplace_integrable
      (b := (c : ℂ) + (n + 1 : ℕ)) haC hzC).norm
      (fun t ht => ?_) measurableSet_Ioi
    have ht₀ : 0 < t := ht
    rw [← hK t ht₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      dsimp only [K]
      positivity)]
  have hshift (t : ℝ) (ht : 0 < t) : H (t + 1) = Real.exp (-z) * K t := by
    dsimp only [H, K]
    rw [add_sub_cancel_right, show -z * (t + 1) = -z + -z * t by ring, Real.exp_add,
      add_comm t 1, ← Real.rpow_natCast (1 + t) n, ← mul_assoc, ← mul_assoc]
    have hp := (Real.rpow_add (by positivity : 0 < 1 + t) (c - a) (n : ℝ)).symm
    calc
      _ = Real.exp (-z) * Real.exp (-z * t) * t ^ (a - 1) *
          ((1 + t) ^ (c - a) * (1 + t) ^ (n : ℝ)) := by ring
      _ = _ := by rw [hp, show c - a + (n : ℝ) = c + (n : ℝ) - a by ring]
  have hTrans := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
  have hEmb := (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
  have hset : (fun s : ℝ => s + 1) ⁻¹' Ioi 1 = Ioi 0 := by
    ext t
    simp
  have hsub := hTrans.setIntegral_preimage_emb hEmb H (Ioi 1)
  rw [hset, setIntegral_congr_fun measurableSet_Ioi (fun t ht => hshift t ht),
    integral_const_mul] at hsub
  have hiH : IntegrableOn H (Ioi 1) := by
    have h := hTrans.integrableOn_comp_preimage hEmb (f := H) (s := Ioi 1)
    rw [hset] at h
    exact h.mp (IntegrableOn.congr_fun (hiK.const_mul _)
      (fun t ht => (hshift t ht).symm) measurableSet_Ioi)
  have hInd : (fun t => lowerParameterDensity a c z t * t ^ n) = (Ioi 1).indicator H := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [lowerParameterDensity, H, ht]
  have hM : (∫ t in Ioi (0 : ℝ), lowerParameterDensity a c z t * t ^ n) =
      Real.exp (-z) * ∫ t in Ioi 0, K t := by
    rw [hInd, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]
    exact hsub.symm
  refine ⟨hInd ▸ (hiH.integrable_indicator measurableSet_Ioi).integrableOn, ?_⟩
  rw [kummerU_laplace haC hzC,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hK t ht).symm),
    integral_complex_ofReal, hM, ofReal_mul, ofReal_exp, ofReal_neg, exp_neg]
  have he : exp (z : ℂ) ≠ 0 := exp_ne_zero _
  field_simp

/-- The translated Tricomi weight approaches the Gamma density at infinity. -/
private lemma isEquivalent_lowerParameterDensity (a c z : ℝ) :
    lowerParameterDensity a c z ~[atTop] (fun t => Real.exp (-z * t) * t ^ (c - 1)) := by
  apply isEquivalent_of_tendsto_one
  have hlim : Tendsto (fun t : ℝ => 1 - t⁻¹) atTop (𝓝 1) := by
    have hInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [sub_zero] using hInv.const_sub 1
  have hcont : ContinuousAt (fun x : ℝ => x ^ (a - 1)) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  have h := hcont.tendsto.comp hlim
  simp only [Real.one_rpow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans ht
  simp only [Function.comp_apply, lowerParameterDensity, indicator_of_mem (show t ∈ Ioi 1 from ht),
    Pi.div_apply]
  rw [show 1 - t⁻¹ = (t - 1) / t by field_simp,
    Real.div_rpow (sub_nonneg.mpr ht.le) ht₀.le,
    show c - 1 = (c - a) + (a - 1) by ring, Real.rpow_add ht₀]
  have _h₁ := (Real.exp_pos (-z * t)).ne'
  have h₂ := (Real.rpow_pos_of_pos ht₀ (c - a)).ne'
  have h₃ := (Real.rpow_pos_of_pos ht₀ (a - 1)).ne'
  field_simp

/-- The lower-parameter Tricomi dominant solution, including the factor `exp z`,
as the lower parameter tends to infinity through positive integer shifts
(Temme, §13.3, Example 8). -/
theorem Real.isEquivalent_kummerU_lower_parameter {a c z : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : 0 < z) :
    (fun n : ℕ => kummerU a (c + n) z) ~[atTop]
      (fun n : ℕ => Complex.exp z * (z : ℂ) ^ (1 - c - n : ℂ) *
        Complex.Gamma (c + n - 1) / Complex.Gamma a) := by
  let G (t : ℝ) := Real.exp (-z * t) * t ^ (c - 1)
  have hpos (t : ℝ) (ht : 0 < t) : 0 < G t :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)
  have hpow (n : ℕ) (t : ℝ) (ht : 0 < t) :
      G t * t ^ n = t ^ (c + (n : ℝ) - 1) * Real.exp (-(z * t)) := by
    dsimp only [G]
    rw [show c + (n : ℝ) - 1 = (c - 1) + n by ring,
      Real.rpow_add ht, Real.rpow_natCast, neg_mul]
    ring
  have hcN (n : ℕ) : 0 < c + (n : ℝ) := by positivity
  have hG n : IntegrableOn (fun t => G t * t ^ n) (Ioi 0) := by
    have he := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := c + (n : ℝ) - 1)
      (by linarith [hcN n]) one_pos hz
    refine he.congr_fun (fun t ht => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_one, hpow n t ht, neg_mul]
  have hval (n : ℕ) : (∫ t in Ioi (0 : ℝ), G t * t ^ n) =
      (1 / z) ^ (c + (n : ℝ)) * Real.Gamma (c + (n : ℝ)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => hpow n t ht),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (hcN n) hz]
  have h := (isEquivalent_lowerParameterDensity a c z).integral_Ioi_mul_pow hpos
    (fun n => (lowerParameterDensity_moment ha hz n).1) hG
  let F : ℕ → ℝ := fun n => ∫ t in Ioi 0, lowerParameterDensity a c z t * t ^ n
  let M : ℕ → ℝ := fun n => ∫ t in Ioi 0, G t * t ^ n
  have hRatio : Tendsto (fun n => F n / M n) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => by
      dsimp only [M]
      rw [hval]
      exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
        (Real.Gamma_pos_of_pos (hcN n))).ne')).mp h
  have hC : Tendsto (fun n => ((F n / M n : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hRatio
    rw [ofReal_one] at h
    exact h
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine hC.congr fun n => ?_
  simp only [Pi.div_apply]
  rw [(lowerParameterDensity_moment (c := c) ha hz n).2, ofReal_div]
  have hM (n : ℕ) : (M n : ℂ) = (z : ℂ) ^ (1 - c - (n + 1 : ℕ) : ℂ) *
      Gamma (c + (n + 1 : ℕ) - 1) := by
    dsimp only [M]
    rw [hval, one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, ofReal_mul,
      ofReal_cpow hz.le, ← Gamma_ofReal]
    push_cast
    congr 2 <;> ring
  change (F n : ℂ) / (M n : ℂ) = _ / _
  rw [mul_assoc (cexp (z : ℂ)), ← hM n]
  have hGne := Gamma_ne_zero_of_re_pos (show 0 < (a : ℂ).re by simpa only [ofReal_re])
  have hMne : (M n : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    dsimp only [M]
    rw [hval]
    positivity
  field_simp [exp_ne_zero _, hGne, hMne]
  rfl

end DLMF.Confluent
