/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMFMathlib.Analysis.Complex.BoundarySquareRoot
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Puiseux coordinates for the Jacobi generating kernel

The local branch analysis underlying the interior Darboux expansions of DLMF §18.15(i).
The factored generating kernel is exactly an analytic numerator divided by a square-root
coordinate. Its leading local coefficient has an explicit principal-power formula and the
expected conjugation symmetry. At circular roots its real-parameter angular amplitude and
phase are explicit. Removing this coefficient leaves an integrable derivative
along the principal slit, by `AnalyticAt.isBigO_deriv_sub_div_cpow_half`.

The polynomial parameters may be complex. Analyticity is expressed through the actual
principal-cut conditions on the three root values, without extra parameter restrictions.
-/

public section

open Complex Set Filter Asymptotics
open scoped Topology ComplexConjugate

noncomputable section

namespace DLMF.OrthogonalPolynomials.JacobiDarboux
/-- The factored Jacobi generating kernel with selected root parameter `w`.
Both square roots and parameter powers are principal; the two divisions are totalized.
For nonzero `w`, the two algebraic branch points are `w` and `w⁻¹`. -/
def generatingKernel (w a b z : ℂ) : ℂ :=
  let R := (1 - z / w) ^ (1 / 2 : ℂ) * (1 - w * z) ^ (1 / 2 : ℂ)
  (2 : ℂ) ^ (a + b) / (R * (1 - z + R) ^ a * (1 + z + R) ^ b)

/-- The defining principal-power quotient of the factored Jacobi kernel. -/
theorem generatingKernel_def (w a b z : ℂ) : generatingKernel w a b z =
    let R := (1 - z / w) ^ (1 / 2 : ℂ) * (1 - w * z) ^ (1 / 2 : ℂ)
    (2 : ℂ) ^ (a + b) / (R * (1 - z + R) ^ a * (1 + z + R) ^ b) := by
  simp only [generatingKernel]

/-- The local Jacobi numerator in the coordinate `u = (1-z/w)^(1/2)`.
The factor `V = (1-w²(1-u²))^(1/2)` is principal, as are the two parameter powers.
The normalization is `2^(a+b)`, and division is totalized. -/
def localKernel (w a b u : ℂ) : ℂ :=
  let Z := w * (1 - u ^ 2)
  let V := (1 - w ^ 2 * (1 - u ^ 2)) ^ (1 / 2 : ℂ)
  (2 : ℂ) ^ (a + b) / (V * (1 - Z + u * V) ^ a * (1 + Z + u * V) ^ b)

/-- The defining analytic-coordinate quotient of the local Jacobi numerator. -/
theorem localKernel_def (w a b u : ℂ) : localKernel w a b u =
    let Z := w * (1 - u ^ 2)
    let V := (1 - w ^ 2 * (1 - u ^ 2)) ^ (1 / 2 : ℂ)
    (2 : ℂ) ^ (a + b) / (V * (1 - Z + u * V) ^ a * (1 + Z + u * V) ^ b) := by
  simp only [localKernel]

/-- The factored generator is an analytic numerator divided by its square-root coordinate. -/
theorem generatingKernel_eq_localKernel_div_cpow {w : ℂ} (hw : w ≠ 0) (a b z : ℂ) :
    generatingKernel w a b z =
      localKernel w a b ((1 - z / w) ^ (1 / 2 : ℂ)) /
        (1 - z / w) ^ (1 / 2 : ℂ) := by
  have hs : ((1 - z / w) ^ (1 / 2 : ℂ)) ^ 2 = 1 - z / w := by
    rw [← cpow_nat_mul]
    norm_num
  have hZ : w * (1 - ((1 - z / w) ^ (1 / 2 : ℂ)) ^ 2) = z := by
    rw [hs]
    field_simp [hw]
    ring
  have hV : (1 - w ^ 2 * (1 - ((1 - z / w) ^ (1 / 2 : ℂ)) ^ 2)) ^ (1 / 2 : ℂ) =
      (1 - w * z) ^ (1 / 2 : ℂ) := by
    rw [hs]
    congr 1
    field_simp [hw]
    ring
  dsimp only [localKernel, generatingKernel]
  rw [hZ, hV]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The local numerator is analytic when its three root values avoid the principal cuts. -/
theorem analyticAt_localKernel {w : ℂ} (h₁ : 1 - w ∈ slitPlane) (h₂ : 1 + w ∈ slitPlane)
    (h₃ : 1 - w ^ 2 ∈ slitPlane) (a b : ℂ) : AnalyticAt ℂ (localKernel w a b) 0 := by
  let Z (u : ℂ) := w * (1 - u ^ 2)
  let V (u : ℂ) := (1 - w ^ 2 * (1 - u ^ 2)) ^ (1 / 2 : ℂ)
  have hZ : AnalyticAt ℂ Z 0 := by fun_prop
  have hV : AnalyticAt ℂ V 0 := by
    have hbase : AnalyticAt ℂ (fun u : ℂ => 1 - w ^ 2 * (1 - u ^ 2)) 0 := by fun_prop
    exact hbase.cpow analyticAt_const (by
      simpa only [zero_pow two_ne_zero, sub_zero, mul_one] using h₃)
  have hAbase : AnalyticAt ℂ (fun u : ℂ => 1 - Z u + u * V u) 0 :=
    ((analyticAt_const (v := (1 : ℂ))).fun_sub hZ).fun_add (analyticAt_id.fun_mul hV)
  have hBbase : AnalyticAt ℂ (fun u : ℂ => 1 + Z u + u * V u) 0 :=
    ((analyticAt_const (v := (1 : ℂ))).fun_add hZ).fun_add (analyticAt_id.fun_mul hV)
  have hA : AnalyticAt ℂ (fun u : ℂ => (1 - Z u + u * V u) ^ a) 0 := by
    exact hAbase.cpow analyticAt_const (by
      simpa only [Z, zero_pow two_ne_zero, sub_zero, mul_one, zero_mul, add_zero] using h₁)
  have hB : AnalyticAt ℂ (fun u : ℂ => (1 + Z u + u * V u) ^ b) 0 := by
    exact hBbase.cpow analyticAt_const (by
      simpa only [Z, zero_pow two_ne_zero, sub_zero, mul_one, zero_mul, add_zero] using h₂)
  have hd : V 0 * (1 - Z 0 + (0 : ℂ) * V 0) ^ a *
      (1 + Z 0 + (0 : ℂ) * V 0) ^ b ≠ 0 := by
    dsimp only [Z, V]
    simp only [zero_pow two_ne_zero, sub_zero, mul_one, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h₃)))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h₁))))
        (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero h₂)))
  have hden : AnalyticAt ℂ (fun u : ℂ => V u * (1 - Z u + u * V u) ^ a *
      (1 + Z u + u * V u) ^ b) 0 := (hV.fun_mul hA).fun_mul hB
  have hquot : AnalyticAt ℂ (fun u : ℂ => (2 : ℂ) ^ (a + b) /
      (V u * (1 - Z u + u * V u) ^ a * (1 + Z u + u * V u) ^ b)) 0 :=
    analyticAt_const.fun_div hden hd
  exact hquot
/-- The local leading root term leaves an integrable derivative along the principal slit. -/
theorem isBigO_deriv_generatingKernel_sub_leading {w : ℂ} (hw : w ≠ 0)
    (h₁ : 1 - w ∈ slitPlane) (h₂ : 1 + w ∈ slitPlane) (h₃ : 1 - w ^ 2 ∈ slitPlane)
    (a b : ℂ) :
    deriv (fun z : ℂ => generatingKernel w a b z -
      localKernel w a b 0 / (1 - z / w) ^ (1 / 2 : ℂ))
      =O[𝓝[{z : ℂ | 1 - z / w ∈ slitPlane}] w]
        fun z : ℂ => ‖z - w‖ ^ (-(1 / 2 : ℝ)) := by
  have he : (fun z : ℂ => generatingKernel w a b z -
      localKernel w a b 0 / (1 - z / w) ^ (1 / 2 : ℂ)) =
      fun z : ℂ => (localKernel w a b ((1 - z / w) ^ (1 / 2 : ℂ)) -
        localKernel w a b 0) / (1 - z / w) ^ (1 / 2 : ℂ) := by
    funext z
    rw [generatingKernel_eq_localKernel_div_cpow hw]
    ring
  rw [he]
  exact (analyticAt_localKernel h₁ h₂ h₃ a b).isBigO_deriv_sub_div_cpow_half w
/-- Interchanging the two roots does not change the factored generating kernel. -/
theorem generatingKernel_inv (w a b z : ℂ) :
    generatingKernel w⁻¹ a b z = generatingKernel w a b z := by
  have hr : (1 - z / w⁻¹) ^ (1 / 2 : ℂ) * (1 - w⁻¹ * z) ^ (1 / 2 : ℂ) =
      (1 - z / w) ^ (1 / 2 : ℂ) * (1 - w * z) ^ (1 / 2 : ℂ) := by
    rw [div_inv_eq_mul, mul_comm z w,
      show w⁻¹ * z = z / w by rw [div_eq_mul_inv, mul_comm]]
    ring
  dsimp only [generatingKernel]
  rw [hr]
/-- The local leading coefficient is an explicit product of principal root powers. -/
theorem localKernel_zero (w a b : ℂ) :
    localKernel w a b 0 = (2 : ℂ) ^ (a + b) /
      ((1 - w ^ 2) ^ (1 / 2 : ℂ) * (1 - w) ^ a * (1 + w) ^ b) := by
  simp only [localKernel, zero_pow two_ne_zero, sub_zero, mul_one, zero_mul, add_zero]
/-- Principal conjugation exchanges the local coefficients at conjugate roots. -/
theorem conj_localKernel_zero {w : ℂ} (h₁ : 1 - w ∈ slitPlane)
    (h₂ : 1 + w ∈ slitPlane) (h₃ : 1 - w ^ 2 ∈ slitPlane) (a b : ℂ) :
    conj (localKernel w a b 0) = localKernel (conj w) (conj a) (conj b) 0 := by
  have hp (x r : ℂ) (hx : x ∈ slitPlane) : conj (x ^ r) = conj x ^ conj r := by
    simpa only [conj_conj] using (conj_cpow x (conj r) (slitPlane_arg_ne_pi hx)).symm
  rw [localKernel_zero, localKernel_zero, map_div₀, map_mul, map_mul,
    hp 2 (a + b) (by norm_num), hp (1 - w ^ 2) (1 / 2) h₃,
    hp (1 - w) a h₁, hp (1 + w) b h₂]
  simp only [map_ofNat, map_add, map_sub, map_one, map_pow, map_div₀]
/-- The factored Jacobi kernel is analytic on the closed unit disk away from its roots. -/
theorem analyticAt_generatingKernel {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ ≤ 1)
    (hzw : z ≠ w) (hzi : z ≠ w⁻¹) (a b : ℂ) :
    AnalyticAt ℂ (generatingKernel w a b) z := by
  /- The real part is strictly below one on the closed unit disk away from one. -/
  have hRealPartLtOne {z : ℂ} (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) : z.re < 1 := by
    by_cases hi : z.im = 0
    · have hr : z.re ≠ 1 := fun h => hne (Complex.ext h hi)
      exact lt_of_le_of_ne ((re_le_norm z).trans hz) hr
    · exact (le_abs_self z.re).trans_lt ((abs_re_lt_norm.mpr hi).trans_le hz)
  /- A principal square root of a point in the right half plane has strictly positive real part. -/
  have hSquareRootRealPartPos {z : ℂ} (hz : 0 < z.re) :
      0 < (z ^ (1 / 2 : ℂ)).re := by
    rw [one_div, cpow_inv_two_re]
    exact Real.sqrt_pos.mpr (by nlinarith [norm_nonneg z])
  /- Products of the two principal roots stay in the right half plane. -/
  have hProductSquareRootRealPartPos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
      0 < ((a ^ (1 / 2 : ℂ)) * b ^ (1 / 2 : ℂ)).re := by
    let u : ℂ := a ^ (1 / 2 : ℂ)
    let v : ℂ := b ^ (1 / 2 : ℂ)
    have hu : 0 < u.re := hSquareRootRealPartPos ha
    have hv : 0 < v.re := hSquareRootRealPartPos hb
    have hu₂ : u ^ 2 = a := by dsimp only [u]; rw [← cpow_nat_mul]; norm_num
    have hv₂ : v ^ 2 = b := by dsimp only [v]; rw [← cpow_nat_mul]; norm_num
    have huSq : u.re ^ 2 - u.im ^ 2 = a.re := by
      simpa only [pow_two, mul_re] using congrArg Complex.re hu₂
    have hvSq : v.re ^ 2 - v.im ^ 2 = b.re := by
      simpa only [pow_two, mul_re] using congrArg Complex.re hv₂
    have huAbs : |u.im| < u.re := (sq_lt_sq₀ (abs_nonneg _) hu.le).mp (by
      rw [sq_abs]
      linarith)
    have hvAbs : |v.im| < v.re := (sq_lt_sq₀ (abs_nonneg _) hv.le).mp (by
      rw [sq_abs]
      linarith)
    have hprod : |u.im * v.im| < u.re * v.re := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hvAbs.le (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right huAbs hv)
    simpa only [u, v, mul_re] using
      sub_pos.mpr ((le_abs_self (u.im * v.im)).trans_lt hprod)
  let U (u : ℂ) := (1 - u / w) ^ (1 / 2 : ℂ)
  let V (u : ℂ) := (1 - w * u) ^ (1 / 2 : ℂ)
  let R (u : ℂ) := U u * V u
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hnorm₁ : ‖z / w‖ ≤ 1 := by rwa [norm_div, hw, div_one]
  have hnorm₂ : ‖w * z‖ ≤ 1 := by rwa [norm_mul, hw, one_mul]
  have hne₁ : z / w ≠ 1 := by
    intro he
    apply hzw
    simpa only [one_mul] using (div_eq_iff hw0).mp he
  have hne₂ : w * z ≠ 1 := by
    intro he
    apply hzi
    apply mul_left_cancel₀ hw0
    rw [he, mul_inv_cancel₀ hw0]
  have hpos₁ : 0 < (1 - z / w).re := by
    simp only [sub_re, one_re]
    linarith [hRealPartLtOne hnorm₁ hne₁]
  have hpos₂ : 0 < (1 - w * z).re := by
    simp only [sub_re, one_re]
    linarith [hRealPartLtOne hnorm₂ hne₂]
  have hU : AnalyticAt ℂ U z := by
    have hb : AnalyticAt ℂ (fun u : ℂ => 1 - u / w) z := by fun_prop
    exact hb.cpow analyticAt_const (Or.inl hpos₁)
  have hV : AnalyticAt ℂ V z := by
    have hb : AnalyticAt ℂ (fun u : ℂ => 1 - w * u) z := by fun_prop
    exact hb.cpow analyticAt_const (Or.inl hpos₂)
  have hR : AnalyticAt ℂ R z := hU.fun_mul hV
  have hposR : 0 < (R z).re := hProductSquareRootRealPartPos hpos₁ hpos₂
  have hre := abs_le.mp ((abs_re_le_norm z).trans hz)
  have hposA : 0 < (1 - z + R z).re := by
    simp only [add_re, sub_re, one_re]
    linarith [hre.2]
  have hposB : 0 < (1 + z + R z).re := by
    simp only [add_re, one_re]
    linarith [hre.1]
  have hAbase : AnalyticAt ℂ (fun u : ℂ => 1 - u + R u) z :=
    ((analyticAt_const (v := (1 : ℂ))).fun_sub analyticAt_id).fun_add hR
  have hBbase : AnalyticAt ℂ (fun u : ℂ => 1 + u + R u) z :=
    ((analyticAt_const (v := (1 : ℂ))).fun_add analyticAt_id).fun_add hR
  have hA : AnalyticAt ℂ (fun u : ℂ => (1 - u + R u) ^ a) z :=
    hAbase.cpow analyticAt_const (Or.inl hposA)
  have hB : AnalyticAt ℂ (fun u : ℂ => (1 + u + R u) ^ b) z :=
    hBbase.cpow analyticAt_const (Or.inl hposB)
  have hR0 : R z ≠ 0 := ne_of_apply_ne Complex.re (by simpa only [zero_re] using hposR.ne')
  have hA0 : (1 - z + R z) ^ a ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl hposA)))
  have hB0 : (1 + z + R z) ^ b ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (Or.inl hposB)))
  have hd : AnalyticAt ℂ (fun u : ℂ => R u * (1 - u + R u) ^ a * (1 + u + R u) ^ b) z :=
    (hR.fun_mul hA).fun_mul hB
  have hq : AnalyticAt ℂ (fun u : ℂ => (2 : ℂ) ^ (a + b) /
      (R u * (1 - u + R u) ^ a * (1 + u + R u) ^ b)) z :=
    analyticAt_const.fun_div hd (mul_ne_zero (mul_ne_zero hR0 hA0) hB0)
  exact hq

/-- Polar form of `1 ∓ e^{iθ}`: `1 - e^{iθ} = 2 sin(θ/2) e^{i(θ/2 - π/2)}` and
`1 + e^{iθ} = 2 cos(θ/2) e^{iθ/2}`. -/
theorem one_sub_exp_and_one_add_exp_polar (θ : ℝ) :
    (1 - exp ((θ : ℂ) * I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * I)) ∧
    (1 + exp ((θ : ℂ) * I) =
      ((2 * Real.cos (θ / 2) : ℝ) : ℂ) * exp (((θ / 2 : ℝ) : ℂ) * I)) := by
  let E : ℂ := exp (((θ / 2 : ℝ) : ℂ) * I)
  let Em : ℂ := exp (-((θ / 2 : ℝ) : ℂ) * I)
  have hEm : Em * E = 1 := by
    dsimp only [Em, E]
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hE : E ^ 2 = exp ((θ : ℂ) * I) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) = (Em - E) * I := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_sin, Complex.two_sin]
  have hcos : ((2 * Real.cos (θ / 2) : ℝ) : ℂ) = E + Em := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_cos, Complex.two_cos]
  have hphase : exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * I) = E * (-I) := by
    rw [ofReal_sub, sub_mul, sub_eq_add_neg, exp_add]
    congr 1
    have he : -(((Real.pi / 2 : ℝ) : ℂ) * I) = -(Real.pi : ℂ) / 2 * I := by
      push_cast
      ring
    rw [he, exp_neg_pi_div_two_mul_I]
  constructor
  · rw [hsin, hphase]
    symm
    calc
      _ = (Em - E) * E * (I * (-I)) := by ring
      _ = (Em - E) * E := by simp only [mul_neg, I_mul_I, neg_neg, mul_one]
      _ = _ := by rw [sub_mul, hEm, ← pow_two, hE]
  · rw [hcos]
    rw [add_mul, hEm, ← pow_two, hE]
    ring

/-- A principal real power of a polar point `r e^{iχ}` with `χ ∈ (-π, π]`. -/
theorem ofReal_mul_exp_cpow_ofReal {r χ : ℝ} (hr : 0 < r) (hχ : χ ∈ Ioc (-Real.pi) Real.pi)
    (γ : ℝ) :
    ((r : ℂ) * exp ((χ : ℂ) * I)) ^ (γ : ℂ) =
      ((r ^ γ : ℝ) : ℂ) * exp (((χ * γ : ℝ) : ℂ) * I) := by
  have hPower : ((r : ℂ) * exp ((χ : ℂ) * I)) ^ (γ : ℂ) =
      (r : ℂ) ^ (γ : ℂ) * exp (((χ : ℂ) * I) * γ) := by
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hrC (exp_ne_zero _)), log_ofReal_mul hr (exp_ne_zero _),
      log_exp (by simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero,
        add_zero] using hχ.1) (by simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re,
        mul_one, mul_zero, add_zero] using hχ.2), add_mul, exp_add,
      cpow_def_of_ne_zero hrC, ← ofReal_log hr.le]
  rw [hPower, ← ofReal_cpow hr.le γ]
  congr 1
  congr 1
  push_cast
  ring

/-- The positive angular Jacobi amplitude cancels the three polar moduli. -/
private theorem jacobi_polar_amplitude {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) (a b : ℝ) :
    (2 * Real.sin θ) ^ (1 / 2 : ℝ) * (2 * Real.sin (θ / 2)) ^ a *
      (2 * Real.cos (θ / 2)) ^ b =
    2 * (2 : ℝ) ^ (a + b) *
      (Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2)) := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd : 2 * Real.sin θ = 4 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h]
    ring
  have hfour : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [hd, Real.mul_rpow (mul_nonneg (by norm_num) hs.le) hc.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hs.le, hfour,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hs.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hc.le,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hs, Real.rpow_add hc]
  ring

/-- The local leading coefficient has the normalized real angular modulus and phase. -/
theorem localKernel_zero_exp {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi)
    (a b : ℝ) :
    localKernel (exp ((θ : ℂ) * I)) a b 0 =
      exp (-(((a + b + 1) / 2 * θ - (a + 1 / 2) * Real.pi / 2 : ℝ) : ℂ) * I) /
        ((2 * (Real.sin (θ / 2) ^ (a + 1 / 2) *
          Real.cos (θ / 2) ^ (b + 1 / 2)) : ℝ) : ℂ) := by
  let r₀ : ℝ := 2 * Real.sin θ
  let r₁ : ℝ := 2 * Real.sin (θ / 2)
  let r₂ : ℝ := 2 * Real.cos (θ / 2)
  let χ₀ : ℝ := θ - Real.pi / 2
  let χ₁ : ℝ := θ / 2 - Real.pi / 2
  let χ₂ : ℝ := θ / 2
  let ψ : ℝ := (a + b + 1) / 2 * θ - (a + 1 / 2) * Real.pi / 2
  let W : ℝ := Real.sin (θ / 2) ^ (a + 1 / 2) * Real.cos (θ / 2) ^ (b + 1 / 2)
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hr₀ : 0 < r₀ := mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)
  have hr₁ : 0 < r₁ := mul_pos (by norm_num) hs
  have hr₂ : 0 < r₂ := mul_pos (by norm_num) hc
  have hχ₀ : χ₀ ∈ Ioc (-Real.pi) Real.pi := by
    dsimp only [χ₀]
    constructor <;> linarith [Real.pi_pos]
  have hχ₁ : χ₁ ∈ Ioc (-Real.pi) Real.pi := by
    dsimp only [χ₁]
    constructor <;> linarith [Real.pi_pos]
  have hχ₂ : χ₂ ∈ Ioc (-Real.pi) Real.pi := by
    dsimp only [χ₂]
    constructor <;> linarith [Real.pi_pos]
  have hp (r χ γ : ℝ) (hr : 0 < r) (hχ : χ ∈ Ioc (-Real.pi) Real.pi) :=
    ofReal_mul_exp_cpow_ofReal hr hχ γ
  have hw₂ : exp ((θ : ℂ) * I) ^ 2 = exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpol₀ : 1 - exp ((θ : ℂ) * I) ^ 2 = (r₀ : ℂ) * exp ((χ₀ : ℂ) * I) := by
    rw [hw₂]
    simpa only [show 2 * θ / 2 = θ by ring] using (one_sub_exp_and_one_add_exp_polar (2 * θ)).1
  have hpol₁ : 1 - exp ((θ : ℂ) * I) = (r₁ : ℂ) * exp ((χ₁ : ℂ) * I) :=
    (one_sub_exp_and_one_add_exp_polar θ).1
  have hpol₂ : 1 + exp ((θ : ℂ) * I) = (r₂ : ℂ) * exp ((χ₂ : ℂ) * I) :=
    (one_sub_exp_and_one_add_exp_polar θ).2
  have hpow₀ : (1 - exp ((θ : ℂ) * I) ^ 2) ^ (1 / 2 : ℂ) =
      ((r₀ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * exp (((χ₀ * (1 / 2 : ℝ) : ℝ) : ℂ) * I) := by
    rw [hpol₀]
    convert hp r₀ χ₀ (1 / 2) hr₀ hχ₀ using 1
    norm_num
  have hpow₁ := hp r₁ χ₁ a hr₁ hχ₁
  have hpow₂ := hp r₂ χ₂ b hr₂ hχ₂
  rw [← hpol₁] at hpow₁
  rw [← hpol₂] at hpow₂
  have hE : exp (((χ₀ * (1 / 2 : ℝ) : ℝ) : ℂ) * I) *
      exp (((χ₁ * a : ℝ) : ℂ) * I) * exp (((χ₂ * b : ℝ) : ℂ) * I) =
      exp ((ψ : ℂ) * I) := by
    rw [← exp_add, ← exp_add]
    congr 1
    dsimp only [χ₀, χ₁, χ₂, ψ]
    push_cast
    ring
  have hDen : (1 - exp ((θ : ℂ) * I) ^ 2) ^ (1 / 2 : ℂ) *
      (1 - exp ((θ : ℂ) * I)) ^ (a : ℂ) *
      (1 + exp ((θ : ℂ) * I)) ^ (b : ℂ) =
      ((r₀ ^ (1 / 2 : ℝ) * r₁ ^ a * r₂ ^ b : ℝ) : ℂ) * exp ((ψ : ℂ) * I) := by
    rw [hpow₀, hpow₁, hpow₂]
    push_cast at hE ⊢
    linear_combination (((r₀ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((r₁ ^ a : ℝ) : ℂ) *
      ((r₂ ^ b : ℝ) : ℂ)) * hE
  have hAmp : r₀ ^ (1 / 2 : ℝ) * r₁ ^ a * r₂ ^ b = 2 * (2 : ℝ) ^ (a + b) * W :=
    jacobi_polar_amplitude hθ hθπ a b
  have hNum : (2 : ℂ) ^ ((a : ℂ) + b) = (((2 : ℝ) ^ (a + b) : ℝ) : ℂ) := by
    rw [← ofReal_add, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ofReal_ofNat]
  have hW : W ≠ 0 := ne_of_gt (mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hc _))
  have hN : ((2 : ℝ) ^ (a + b)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have halg (N V E : ℂ) (hN : N ≠ 0) (hV : V ≠ 0) (hE : E ≠ 0) :
      N / (2 * N * V * E) = E⁻¹ / (2 * V) := by field_simp [hN, hV, hE]
  rw [localKernel_zero, hDen, hAmp, hNum]
  simp only [ofReal_mul, ofReal_ofNat]
  rw [halg _ _ _ (ofReal_ne_zero.mpr hN) (ofReal_ne_zero.mpr hW) (exp_ne_zero _),
    ← exp_neg, neg_mul]
  simp only [ψ, W, ofReal_mul]

/-- Real parameters give conjugate leading coefficients at reciprocal unit roots. -/
theorem localKernel_inv_zero {w : ℂ} (hw : ‖w‖ = 1) (hwi : w ≠ w⁻¹) (a b : ℝ) :
    localKernel w⁻¹ a b 0 = conj (localKernel w a b 0) := by
  have hCut {u : ℂ} (hn : ‖u‖ ≤ 1) (hne : u ≠ 1) : 1 - u ∈ slitPlane := by
    simpa only [div_one] using one_sub_div_mem_slitPlane_of_norm_le
      (w := 1) (by simpa only [norm_one] using hn) hne
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have h₁ : 1 - w ∈ slitPlane := hCut hw.le (by
    intro he
    apply hwi
    simp only [he, inv_one])
  have h₂ : 1 + w ∈ slitPlane := by
    convert hCut (u := -w) (by simpa only [norm_neg] using hw.le) (by
      intro he
      have he' : w = -1 := neg_eq_iff_eq_neg.mp he
      apply hwi
      simp only [he', inv_neg, inv_one]) using 1
    ring
  have h₃ : 1 - w ^ 2 ∈ slitPlane := hCut (by rw [norm_pow, hw, one_pow]) (by
    intro he
    apply hwi
    apply mul_right_cancel₀ hw0
    rw [← pow_two, he, inv_mul_cancel₀ hw0])
  simpa only [conj_ofReal, ← inv_eq_conj hw] using
    (conj_localKernel_zero h₁ h₂ h₃ a b).symm

end DLMF.OrthogonalPolynomials.JacobiDarboux
