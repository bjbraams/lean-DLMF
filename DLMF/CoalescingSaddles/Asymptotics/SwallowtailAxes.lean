/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import DLMF.Core.Basic
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMFMathlib.Analysis.Asymptotics.QuadraticStationaryPhase
import DLMFMathlib.Analysis.Asymptotics.NonstationaryPhaseEndpoints
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Stationary-phase asymptotics of the swallowtail integral on the `x`- and `y`-axes

DLMF 36.11.4 for `x → -∞` and 36.11.5 for `y → +∞`. After the scalings `t = q s` with
`x = -5q⁴`, respectively `y = 5q³/2`, the swallowtail integral `Ψ₃` is `q` times the improper
integral of `exp(iq⁵φ(s))` with `φ(s) = s⁵ - 5s`, respectively `s⁵ + 5s²/2`, whose real
stationary points are `s = ±1`, respectively `s = 0, -1`, all nondegenerate. The symmetric partial
integrals (36.2.4, `hasIntegralWholeLine_cuspoidIntegral`) are split into two tails, bounded by
`O(q⁻⁵)` by one integration by parts (`norm_integral_exp_phase_tail_le`), and finite pieces with
one stationary point each, treated by `Asymptotics.isBigO_integral_exp_mul_phase_of_maximum`
(Duverney, Theorem 7.4). The remainder is `O(q⁻⁴)`, against a leading term of exact order
`q^{-3/2}`.

For `x = 20a⁴ > 0`, scale `t = a s` and shift the real line up to the horizontal line
through `s = ±1 + i`. The real part of the exponent on that line gives a Gaussian bound
near each saddle, so dominated convergence gives the two leading contributions.

## Main results

* `cuspoidIntegral_three_x_atTop_shifted_contour`: DLMF 36.11.4 for `x → +∞`.
* `cuspoidIntegral_three_xAxis_atBot_isLittleO`: DLMF 36.11.4 for `x → -∞`.
* `cuspoidIntegral_three_yAxis_atTop_isLittleO`: DLMF 36.11.5 for `y → +∞`.
-/

public noncomputable section

open Complex Filter Asymptotics MeasureTheory Set DLMF.Core
open scoped Real Topology ComplexConjugate

namespace DLMF.CoalescingSaddles

/-- A convergent improper integral over `ℝ` is the limit of the symmetric integrals `∫_{-R}^R`. -/
theorem tendsto_integral_symm_of_hasIntegralWholeLine {f : ℝ → ℂ} {v : ℂ}
    (h : HasIntegralWholeLine f v) :
    Tendsto (fun R : ℝ => ∫ t in -R..R, f t) atTop (𝓝 v) := by
  obtain ⟨u, w, hu, hw, rfl⟩ := h
  have h1 := hu.tendsto.comp tendsto_neg_atTop_atBot
  refine (h1.add hw.tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply]
  exact intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable (by linarith))
    (hw.intervalIntegrable hR)

/-- Scaling `t = c s`, `c > 0`, in the symmetric integrals: if `∫_{-R}^R f → v`, then
`∫_{-S}^S f(c s) ds → c⁻¹ v`. -/
theorem tendsto_integral_symm_comp_mul {f : ℝ → ℂ} {v : ℂ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun R : ℝ => ∫ t in -R..R, f t) atTop (𝓝 v)) :
    Tendsto (fun S : ℝ => ∫ s in -S..S, f (c * s)) atTop (𝓝 ((c⁻¹ : ℝ) • v)) := by
  have h2 := (h.comp (tendsto_id.const_mul_atTop hc)).const_smul (c⁻¹ : ℝ)
  refine h2.congr' (Eventually.of_forall fun S => ?_)
  simp only [Function.comp_apply, id]
  rw [intervalIntegral.integral_comp_mul_left _ hc.ne', mul_neg]

/-- For `φ' > 0`, `φ'' ≥ 0` on `[B, S]`: `‖∫_B^S exp(iλφ) (-φ''/φ'²)‖ ≤ 1/φ'(B) - 1/φ'(S)`. -/
theorem norm_integral_exp_mul_neg_deriv_inv_le {φ φ' φ'' : ℝ → ℝ} {B S lam : ℝ} (hBS : B ≤ S)
    (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s) (hc'' : Continuous φ'') (hpos : ∀ s, B ≤ s → 0 < φ' s)
    (hconv : ∀ s, B ≤ s → 0 ≤ φ'' s) :
    ‖∫ s in B..S, exp (I * lam * φ s) * ((-(φ'' s / φ' s ^ 2) : ℝ) : ℂ)‖ ≤
      (φ' B)⁻¹ - (φ' S)⁻¹ := by
  have hc' : Continuous φ' := continuous_iff_continuousAt.2 fun s => (hφ' s).continuousAt
  have hne : ∀ s ∈ Icc B S, φ' s ≠ 0 := fun s hs => (hpos s hs.1).ne'
  have hkc : ContinuousOn (fun s => φ'' s / φ' s ^ 2) (Icc B S) :=
    hc''.continuousOn.div (hc'.pow 2).continuousOn fun s hs => pow_ne_zero 2 (hne s hs)
  have hk : ∫ s in B..S, φ'' s / φ' s ^ 2 = (φ' B)⁻¹ - (φ' S)⁻¹ := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -(φ' s)⁻¹) (a := B)
      (b := S) (f' := fun s => φ'' s / φ' s ^ 2) (fun s hs => by
        rw [uIcc_of_le hBS] at hs
        refine ((hφ' s).inv (hne s hs)).neg.congr_deriv ?_
        ring) (hkc.intervalIntegrable_of_Icc hBS)
    rw [this]; ring
  refine (intervalIntegral.norm_integral_le_integral_norm hBS).trans (le_of_eq ?_)
  rw [← hk]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hBS] at hs
  rw [norm_mul, Asymptotics.norm_exp_I_mul_phase, one_mul, norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (div_nonneg (hconv s hs.1) (sq_nonneg _))]

/-- The first-derivative (van der Corput) bound for an oscillatory integral: if `φ' > 0` and
`φ'' ≥ 0` on `[B, ∞)`, then `‖∫_B^S exp(iλφ)‖ ≤ 2/(λφ'(B))` for all `S ≥ B`, `λ > 0`. -/
theorem norm_integral_exp_phase_tail_le {φ φ' φ'' : ℝ → ℝ} {B S lam : ℝ} (hBS : B ≤ S)
    (hlam : 0 < lam) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hc'' : Continuous φ'') (hpos : ∀ s, B ≤ s → 0 < φ' s)
    (hconv : ∀ s, B ≤ s → 0 ≤ φ'' s) :
    ‖∫ s in B..S, exp (I * lam * φ s)‖ ≤ 2 / (lam * φ' B) := by
  have hc' : Continuous φ' := continuous_iff_continuousAt.2 fun s => (hφ' s).continuousAt
  have hne : ∀ s ∈ Icc B S, φ' s ≠ 0 := fun s hs => (hpos s hs.1).ne'
  set g : ℝ → ℂ := fun s => (((φ' s)⁻¹ : ℝ) : ℂ)
  set k : ℝ → ℝ := fun s => φ'' s / φ' s ^ 2
  have hg : ∀ s ∈ Icc B S, HasDerivWithinAt g (((-k s : ℝ)) : ℂ) (Icc B S) s := by
    intro s hs
    have := ((hφ' s).inv (hne s hs)).ofReal_comp
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp only [k]; push_cast; ring
  have hkc : ContinuousOn k (Icc B S) :=
    hc''.continuousOn.div (hc'.pow 2).continuousOn fun s hs => pow_ne_zero 2 (hne s hs)
  have hibp := Asymptotics.integral_exp_mul_phase_eq_ibp hBS hlam.ne' (p := φ) (p' := φ')
    (g := g) (g' := fun s => ((-k s : ℝ) : ℂ)) (fun s _ => (hφ s).hasDerivWithinAt) hg
    hc'.continuousOn (continuous_ofReal.comp_continuousOn hkc.neg)
  have heq : ∫ s in B..S, exp (I * lam * φ s) =
      ∫ s in B..S, exp (I * lam * φ s) * (φ' s * g s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hBS] at hs
    simp only [g]
    rw [← ofReal_mul, mul_inv_cancel₀ (hne s hs), ofReal_one, mul_one]
  have hint : ‖∫ s in B..S, exp (I * lam * φ s) * ((-k s : ℝ) : ℂ)‖ ≤ (φ' B)⁻¹ - (φ' S)⁻¹ :=
    norm_integral_exp_mul_neg_deriv_inv_le hBS hφ' hc'' hpos hconv
  have hIx : ‖I * (lam : ℂ)‖ = lam := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hlam.le]
  rw [heq, hibp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, hIx, norm_mul, norm_div, norm_one, hIx]
  have h1 : ‖exp (I * lam * φ S) * g S - exp (I * lam * φ B) * g B‖ ≤
      (φ' S)⁻¹ + (φ' B)⁻¹ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Asymptotics.norm_exp_I_mul_phase,
      Asymptotics.norm_exp_I_mul_phase, one_mul, one_mul]
    simp only [g, norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (hpos S hBS)), abs_of_pos (inv_pos.2 (hpos B le_rfl))]
  calc ‖exp (I * lam * φ S) * g S - exp (I * lam * φ B) * g B‖ / lam +
        1 / lam * ‖∫ s in B..S, exp (I * lam * φ s) * ((-k s : ℝ) : ℂ)‖
      ≤ ((φ' S)⁻¹ + (φ' B)⁻¹) / lam + 1 / lam * ((φ' B)⁻¹ - (φ' S)⁻¹) := by gcongr
    _ = 2 / (lam * φ' B) := by field_simp; ring

/-- The swallowtail potential on the `x`-axis after `t = q s`, `x = -5q⁴`. -/
private theorem cuspoidPotential_three_xAxis_scale (q s : ℝ) :
    cuspoidPotential 3 ((q * s : ℝ) : ℂ) ![-5 * q ^ 4, 0, 0] =
      ((q ^ 5 * (s ^ 5 - 5 * s) : ℝ) : ℂ) := by
  simp [cuspoidPotential, Fin.sum_univ_three]; ring

/-- `Ψ₃(-5q⁴, 0, 0)/q` as the limit of `∫_{-S}^S exp(iq⁵(s⁵ - 5s)) ds`. -/
private theorem tendsto_integral_swallowtailXAxis {q : ℝ} (hq : 0 < q) :
    Tendsto (fun S : ℝ => ∫ s in -S..S, exp (I * (q ^ 5 : ℝ) * ((s ^ 5 - 5 * s : ℝ) : ℂ)))
      atTop (𝓝 ((q⁻¹ : ℝ) • cuspoidIntegral 3 ![-5 * q ^ 4, 0, 0])) := by
  have h := tendsto_integral_symm_comp_mul hq
    (tendsto_integral_symm_of_hasIntegralWholeLine
      (hasIntegralWholeLine_cuspoidIntegral 3 ![-5 * q ^ 4, 0, 0]))
  refine h.congr fun S => intervalIntegral.integral_congr fun s _ => ?_
  rw [cuspoidPotential_three_xAxis_scale, ofReal_mul, mul_assoc]

/-- `exp(iλ(-y)) = conj(exp(iλy))` for real `λ`, `y`. -/
theorem exp_I_mul_neg_eq_conj (lam y : ℝ) :
    exp (I * lam * ((-y : ℝ) : ℂ)) = conj (exp (I * lam * (y : ℂ))) := by
  rw [← exp_conj]; congr 1; simp [map_mul, conj_ofReal]

/-- Splitting `∫_{-S}^S exp(iλ(s⁵ - 5s)) ds` at `0, ±2` and using the oddness of the phase. -/
private theorem integral_swallowtailXAxis_split (lam S : ℝ) :
    ∫ s in -S..S, exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ)) =
      ((∫ s in (0 : ℝ)..2, exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ))) +
        conj (∫ s in (0 : ℝ)..2, exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ)))) +
      ((∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ))) +
        conj (∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ)))) := by
  set f : ℝ → ℂ := fun s => exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ))
  have hf : Continuous f := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hneg : ∀ s : ℝ, f (-s) = conj (f s) := fun s => by
    simp only [f]; rw [← exp_I_mul_neg_eq_conj]; congr 3; ring
  have h1 : ∫ s in -S..-2, f s = conj (∫ s in (2 : ℝ)..S, f s) := by
    rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun s _ => hneg s
  have h2 : ∫ s in (-2 : ℝ)..0, f s = ∫ s in (0 : ℝ)..2,
      exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ)) := by
    rw [show (0 : ℝ) = -0 by norm_num, ← intervalIntegral.integral_comp_neg, neg_zero]
    exact intervalIntegral.integral_congr fun s _ => by simp only [f]; congr 3; ring
  have h3 : ∫ s in (0 : ℝ)..2, f s = conj (∫ s in (0 : ℝ)..2,
      exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [f]; rw [← exp_I_mul_neg_eq_conj]; congr 3; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-2)) (hi _ S),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-2) 0) (hi _ S),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 2) (hi _ S), h1, h2, h3]
  ring

/-- The derivative of `5s - s⁵`. -/
private theorem hasDerivAt_five_mul_sub_pow_five (s : ℝ) :
    HasDerivAt (fun s : ℝ => 5 * s - s ^ 5) (5 - 5 * s ^ 4) s := by
  convert ((hasDerivAt_id' s).const_mul (5 : ℝ)).sub (hasDerivAt_pow 5 s) using 1; norm_num

/-- Stationary phase at the maximum `s = 1` of `5s - s⁵` on `[0, 2]`. -/
private theorem swallowtailXAxis_stationary :
    (fun lam : ℝ => (∫ s in (0 : ℝ)..2, exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ))) -
      exp (I * (lam * 4 - π / 4)) * (Real.sqrt (π / (10 * lam)) : ℂ)) =O[atTop]
        (fun lam : ℝ => (lam : ℂ)⁻¹) := by
  set h : ℝ → ℝ := fun s => 5 * s - s ^ 5
  have hd : deriv h = fun s => 5 - 5 * s ^ 4 :=
    funext fun s => (hasDerivAt_five_mul_sub_pow_five s).deriv
  have hdd : iteratedDeriv 2 h 1 = -20 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd]
    have := ((hasDerivAt_pow 4 (1 : ℝ)).const_mul 5).const_sub 5
    rw [this.deriv]; norm_num
  have H := Asymptotics.isBigO_integral_exp_mul_phase_of_maximum (a := 0) (b := 2) (t₀ := 1)
    (by norm_num) ⟨by norm_num, by norm_num⟩ (g := fun _ => (1 : ℂ)) (h := h)
    contDiffOn_const (by fun_prop)
    (fun t ht => by
      rw [hd]; have := ht.1; have := ht.2
      nlinarith [pow_lt_one₀ ht.1 ht.2 (by norm_num : (4 : ℕ) ≠ 0)])
    (fun t ht => by
      rw [hd]; have := ht.1
      nlinarith [one_lt_pow₀ ht.1 (by norm_num : (4 : ℕ) ≠ 0)])
    (by rw [hdd]; norm_num)
  refine H.congr' (Eventually.of_forall fun lam => ?_) EventuallyEq.rfl
  simp only [one_mul, hdd, h]
  congr 3
  · norm_num
  · congr 1; field_simp; ring

/-- The tail bound for the phase `s⁵ - 5s` on `[2, S]`. -/
private theorem norm_integral_swallowtailXAxis_tail_le {lam S : ℝ} (hlam : 0 < lam) (hS : 2 ≤ S) :
    ‖∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ))‖ ≤ 2 / (lam * 75) := by
  have h := norm_integral_exp_phase_tail_le (φ := fun s => s ^ 5 - 5 * s)
    (φ' := fun s => 5 * s ^ 4 - 5) (φ'' := fun s => 20 * s ^ 3) hS hlam
    (fun s => by
      convert (hasDerivAt_pow 5 s).sub ((hasDerivAt_id' s).const_mul (5 : ℝ)) using 1
      norm_num)
    (fun s => by
      convert ((hasDerivAt_pow 4 s).const_mul (5 : ℝ)).sub_const 5 using 1
      norm_num; ring)
    (by fun_prop)
    (fun s hs => by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4])
    (fun s hs => by positivity)
  norm_num at h ⊢
  exact h

/-- `Re(exp(iθ) r) = r cos θ` for real `θ`, `r`. -/
theorem re_exp_I_mul_ofReal (θ r : ℝ) :
    (exp (I * (θ : ℂ)) * (r : ℂ)).re = r * Real.cos θ := by
  rw [re_mul_ofReal, mul_comm I, exp_ofReal_mul_I_re, mul_comm]

/-- `‖Ψ - qL‖ = q ‖q⁻¹Ψ - L‖` for `q > 0`. -/
theorem norm_sub_ofReal_mul_eq {Ψ L : ℂ} {q : ℝ} (hq : 0 < q) :
    ‖Ψ - (q : ℂ) * L‖ = q * ‖(q⁻¹ : ℝ) • Ψ - L‖ := by
  have e : Ψ - (q : ℂ) * L = (q : ℂ) * ((q⁻¹ : ℝ) • Ψ - L) := by
    rw [real_smul, mul_sub, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hq.ne', ofReal_one,
      one_mul]
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg hq.le]

/-- 36.11.4 for `x → -∞` in the variable `q = (|x|/5)^{1/4}`, with an `O(q⁻⁴)` remainder. -/
private theorem swallowtailXAxis_isBigO :
    (fun q : ℝ => cuspoidIntegral 3 ![-5 * q ^ 4, 0, 0] -
      ((2 * q * Real.sqrt (π / (10 * q ^ 5)) * Real.cos (4 * q ^ 5 - π / 4) : ℝ) : ℂ))
      =O[atTop] (fun q : ℝ => (q ^ 4)⁻¹) := by
  obtain ⟨C, hC⟩ := swallowtailXAxis_stationary.bound
  have hC' := (tendsto_pow_atTop (n := 5) (by norm_num)).eventually hC
  refine IsBigO.of_bound (2 * C + 4 / 75) ?_
  filter_upwards [hC', eventually_gt_atTop 0] with q hCq hq
  set lam : ℝ := q ^ 5 with hlam_def
  have hlam : 0 < lam := by positivity
  set J := ∫ s in (0 : ℝ)..2, exp (I * lam * ((5 * s - s ^ 5 : ℝ) : ℂ))
  set M : ℂ := exp (I * ((lam * 4 - π / 4 : ℝ) : ℂ)) * (Real.sqrt (π / (10 * lam)) : ℂ)
  have hJM : ‖J - M‖ ≤ C / lam := by
    have : ‖J - M‖ ≤ C * ‖((lam : ℂ))⁻¹‖ := by
      convert hCq using 3; simp only [M]; push_cast; ring_nf
    rwa [norm_inv, norm_real, Real.norm_of_nonneg hlam.le, ← div_eq_mul_inv] at this
  have hkey : ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![-5 * q ^ 4, 0, 0] - (M + conj M)‖ ≤
      2 * (C / lam) + 4 / (lam * 75) := by
    refine le_of_tendsto (((tendsto_integral_swallowtailXAxis hq).sub_const
      (M + conj M)).norm) ?_
    filter_upwards [eventually_ge_atTop 2] with S hS
    rw [integral_swallowtailXAxis_split]
    set T := ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 * s : ℝ) : ℂ))
    have hT : ‖T‖ ≤ 2 / (lam * 75) := norm_integral_swallowtailXAxis_tail_le hlam hS
    have e : J + conj J + (T + conj T) - (M + conj M) = (J - M) + conj (J - M) + T + conj T := by
      rw [map_sub]; ring
    rw [e]
    have h1 := norm_add_le (J - M + conj (J - M) + T) (conj T)
    have h2 := norm_add_le (J - M + conj (J - M)) T
    have h3 := norm_add_le (J - M) (conj (J - M))
    rw [Complex.norm_conj] at h1 h3
    have h4 : 4 / (lam * 75) = 2 * (2 / (lam * 75)) := by ring
    rw [h4]
    calc _ ≤ ‖J - M‖ + ‖J - M‖ + ‖T‖ + ‖T‖ := by linarith
      _ ≤ _ := by linarith
  have htgt : ((2 * q * Real.sqrt (π / (10 * q ^ 5)) * Real.cos (4 * q ^ 5 - π / 4) : ℝ) : ℂ) =
      (q : ℂ) * (M + conj M) := by
    rw [add_conj, re_exp_I_mul_ofReal, hlam_def]; push_cast; ring_nf
  rw [htgt, norm_sub_ofReal_mul_eq hq, norm_inv, Real.norm_of_nonneg (by positivity)]
  calc q * ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![-5 * q ^ 4, 0, 0] - (M + conj M)‖
      ≤ q * (2 * (C / lam) + 4 / (lam * 75)) := by gcongr
    _ = (2 * C + 4 / 75) * (q ^ 4)⁻¹ := by rw [hlam_def]; field_simp

/-- `|-5q⁴|/5 = q⁴`. -/
private theorem abs_neg_five_mul_pow_four_div {q : ℝ} : |-5 * q ^ 4| / 5 = q ^ 4 := by
  rw [abs_of_nonpos (by nlinarith [pow_two_nonneg (q ^ 2)])]; ring

/-- `(q⁴)^e = q^{4e}` for `q ≥ 0`. -/
private theorem pow_four_rpow_eq {q : ℝ} (hq : 0 ≤ q) (e : ℝ) : (q ^ 4) ^ e = q ^ (4 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-- The amplitude of 36.11.4 in the variable `q`. -/
private theorem swallowtailXAxis_amplitude {q : ℝ} (hq : 0 < q) :
    Real.sqrt (2 * π) / (5 * |-5 * q ^ 4| ^ 3) ^ (1 / 8 : ℝ) =
      2 * q * Real.sqrt (π / (10 * q ^ 5)) := by
  have h1 : 5 * |-5 * q ^ 4| ^ 3 = (5 * q ^ 3) ^ 4 := by
    rw [show |-5 * q ^ 4| = 5 * (|-5 * q ^ 4| / 5) by ring, abs_neg_five_mul_pow_four_div]; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((4 : ℕ) : ℝ) * (1 / 8) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_div' _ (by positivity),
    ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * q), ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- `q⁻⁴ = o(2q(π/(10q⁵))^{1/2})` as `q → ∞`. -/
private theorem isLittleO_inv_pow_four_swallowtailXAxis :
    (fun q : ℝ => (q ^ 4)⁻¹) =o[atTop] (fun q : ℝ => 2 * q * Real.sqrt (π / (10 * q ^ 5))) := by
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [(tendsto_pow_atTop (n := 5) (by norm_num)).eventually_ge_atTop
    (5 / (2 * π * ε ^ 2)), eventually_gt_atTop 0] with q hq5 hq
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_assoc, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε * (2 * q)),
    ← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity),
    ← sub_nonneg]
  have h5 : 0 ≤ 2 * π * ε ^ 2 * q ^ 5 - 5 := by
    rw [div_le_iff₀ (by positivity)] at hq5; linarith
  have e : (ε * (2 * q)) ^ 2 * (π / (10 * q ^ 5)) - ((q ^ 4)⁻¹) ^ 2 =
      (2 * π * ε ^ 2 * q ^ 5 - 5) / (5 * q ^ 8) := by
    field_simp; ring
  rw [e]; positivity

/-- The swallowtail integral on the `x`-axis, `x → -∞` (DLMF 36.11.4):
`Ψ₃(x, 0, 0) = (√(2π)/(5|x|³)^{1/8})(cos(4(|x|/5)^{5/4} - π/4) + o(1))`. -/
theorem cuspoidIntegral_three_xAxis_atBot_isLittleO :
    (fun x : ℝ => cuspoidIntegral 3 ![x, 0, 0] -
        ((Real.sqrt (2 * π) / (5 * |x| ^ 3) ^ (1 / 8 : ℝ) *
          Real.cos (4 * (|x| / 5) ^ (5 / 4 : ℝ) - π / 4) : ℝ) : ℂ)) =o[atBot]
      (fun x : ℝ => Real.sqrt (2 * π) / (5 * |x| ^ 3) ^ (1 / 8 : ℝ)) := by
  set qf : ℝ → ℝ := fun x => (|x| / 5) ^ (1 / 4 : ℝ) with hqf
  have hq : Tendsto qf atBot atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_abs_atBot_atTop.atTop_div_const (by norm_num))
  have H := (swallowtailXAxis_isBigO.trans_isLittleO
    isLittleO_inv_pow_four_swallowtailXAxis).comp_tendsto hq
  have hrep : ∀ x : ℝ, x < 0 → ∃ q, 0 < q ∧ x = -5 * q ^ 4 ∧ qf x = q := by
    intro x hx
    have hax : 0 < |x| / 5 := by have := abs_pos.2 hx.ne; positivity
    refine ⟨qf x, Real.rpow_pos_of_pos hax _, ?_, rfl⟩
    rw [hqf]; dsimp only
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow hax.le
      (by norm_num), abs_of_neg hx]
    ring
  refine H.congr' ?_ ?_
  · filter_upwards [eventually_lt_atBot 0] with x hx
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep x hx
    simp only [Function.comp_apply, hqx]
    rw [swallowtailXAxis_amplitude hq0, abs_neg_five_mul_pow_four_div,
      pow_four_rpow_eq hq0.le]
    norm_num
  · filter_upwards [eventually_lt_atBot 0] with x hx
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep x hx
    simp only [Function.comp_apply, hqx]
    rw [swallowtailXAxis_amplitude hq0]

/-- The swallowtail potential on the `y`-axis after `t = q s`, `y = 5q³/2`. -/
private theorem cuspoidPotential_three_yAxis_scale (q s : ℝ) :
    cuspoidPotential 3 ((q * s : ℝ) : ℂ) ![0, 5 / 2 * q ^ 3, 0] =
      ((q ^ 5 * (s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ) := by
  simp [cuspoidPotential, Fin.sum_univ_three]; ring

/-- `Ψ₃(0, 5q³/2, 0)/q` as the limit of `∫_{-S}^S exp(iq⁵(s⁵ + 5s²/2)) ds`. -/
private theorem tendsto_integral_swallowtailYAxis {q : ℝ} (hq : 0 < q) :
    Tendsto (fun S : ℝ => ∫ s in -S..S,
      exp (I * (q ^ 5 : ℝ) * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ)))
      atTop (𝓝 ((q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 5 / 2 * q ^ 3, 0])) := by
  have h := tendsto_integral_symm_comp_mul hq
    (tendsto_integral_symm_of_hasIntegralWholeLine
      (hasIntegralWholeLine_cuspoidIntegral 3 ![0, 5 / 2 * q ^ 3, 0]))
  refine h.congr fun S => intervalIntegral.integral_congr fun s _ => ?_
  rw [cuspoidPotential_three_yAxis_scale, ofReal_mul, mul_assoc]

/-- Splitting `∫_{-S}^S exp(iλ(s⁵ + 5s²/2)) ds` at `-2, -1/2, 2`. -/
private theorem integral_swallowtailYAxis_split (lam S : ℝ) :
    ∫ s in -S..S, exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ)) =
      conj (∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 2 * s ^ 2 : ℝ) : ℂ))) +
      (∫ s in (-2 : ℝ)..(-1 / 2), exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))) +
      conj (∫ s in (-1 / 2 : ℝ)..2, exp (I * lam * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))) +
      ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ)) := by
  set f : ℝ → ℂ := fun s => exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))
  have hf : Continuous f := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 : ∫ s in -S..-2, f s =
      conj (∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 2 * s ^ 2 : ℝ) : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [f]; rw [← exp_I_mul_neg_eq_conj]; congr 3; ring
  have h3 : ∫ s in (-1 / 2 : ℝ)..2, f s = conj (∫ s in (-1 / 2 : ℝ)..2,
      exp (I * lam * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))) := by
    rw [← intervalIntegral.intervalIntegral_conj]
    exact intervalIntegral.integral_congr fun s _ => by
      simp only [f]; rw [← exp_I_mul_neg_eq_conj, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-2)) (hi _ S),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-2) (-1 / 2)) (hi _ S),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-1 / 2) 2) (hi _ S), h1, h3]
  ring

/-- The derivative of `s⁵ + 5s²/2`. -/
private theorem hasDerivAt_swallowtailYAxis_phase (s : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 5 + 5 / 2 * s ^ 2) (5 * s ^ 4 + 5 * s) s := by
  convert (hasDerivAt_pow 5 s).add ((hasDerivAt_pow 2 s).const_mul (5 / 2 : ℝ)) using 1
  norm_num; ring

/-- `5t⁴ + 5t = 5t(t + 1)(t² - t + 1)`. -/
private theorem swallowtailYAxis_deriv_factor (t : ℝ) :
    5 * t ^ 4 + 5 * t = 5 * t * ((t + 1) * (t ^ 2 - t + 1)) := by
  ring

/-- Stationary phase at the maximum `s = -1` of `s⁵ + 5s²/2` on `[-2, -1/2]`. -/
private theorem swallowtailYAxis_stationary_max :
    (fun lam : ℝ => (∫ s in (-2 : ℝ)..(-1 / 2),
        exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))) -
      exp (I * (lam * (3 / 2) - π / 4)) * (Real.sqrt (2 * π / (15 * lam)) : ℂ)) =O[atTop]
        (fun lam : ℝ => (lam : ℂ)⁻¹) := by
  set h : ℝ → ℝ := fun s => s ^ 5 + 5 / 2 * s ^ 2
  have hd : deriv h = fun s => 5 * s ^ 4 + 5 * s :=
    funext fun s => (hasDerivAt_swallowtailYAxis_phase s).deriv
  have hdd : iteratedDeriv 2 h (-1) = -15 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd]
    have : HasDerivAt (fun s : ℝ => 5 * s ^ 4 + 5 * s) (-15) (-1) := by
      convert ((hasDerivAt_pow 4 (-1 : ℝ)).const_mul 5).add
        ((hasDerivAt_id' (-1 : ℝ)).const_mul (5 : ℝ)) using 1; norm_num
    rw [this.deriv]
  have H := Asymptotics.isBigO_integral_exp_mul_phase_of_maximum (a := -2) (b := -1 / 2)
    (t₀ := -1) (by norm_num) ⟨by norm_num, by norm_num⟩ (g := fun _ => (1 : ℂ)) (h := h)
    contDiffOn_const (by fun_prop)
    (fun t ht => by
      rw [hd]; dsimp only
      rw [swallowtailYAxis_deriv_factor]
      have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      exact mul_pos_of_neg_of_neg (by linarith [ht.2])
        (mul_neg_of_neg_of_pos (by linarith [ht.2]) hq))
    (fun t ht => by
      rw [hd]; dsimp only
      rw [swallowtailYAxis_deriv_factor]
      have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (mul_pos (by linarith [ht.1]) hq))
    (by rw [hdd]; norm_num)
  refine H.congr' (Eventually.of_forall fun lam => ?_) EventuallyEq.rfl
  simp only [one_mul, hdd, h]
  congr 3
  · norm_num
  · congr 1; field_simp

/-- Stationary phase at the minimum `s = 0` of `s⁵ + 5s²/2` on `[-1/2, 2]`. -/
private theorem swallowtailYAxis_stationary_min :
    (fun lam : ℝ => (∫ s in (-1 / 2 : ℝ)..2,
        exp (I * lam * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))) -
      exp (I * (-(π / 4) : ℝ)) * (Real.sqrt (2 * π / (5 * lam)) : ℂ)) =O[atTop]
        (fun lam : ℝ => (lam : ℂ)⁻¹) := by
  set h : ℝ → ℝ := fun s => -(s ^ 5 + 5 / 2 * s ^ 2)
  have hd : deriv h = fun s => -(5 * s ^ 4 + 5 * s) :=
    funext fun s => (hasDerivAt_swallowtailYAxis_phase s).neg.deriv
  have hdd : iteratedDeriv 2 h 0 = -5 := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd]
    have : HasDerivAt (fun s : ℝ => -(5 * s ^ 4 + 5 * s)) (-5) 0 := by
      convert (((hasDerivAt_pow 4 (0 : ℝ)).const_mul 5).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul (5 : ℝ))).neg using 1; norm_num
    rw [this.deriv]
  have H := Asymptotics.isBigO_integral_exp_mul_phase_of_maximum (a := -1 / 2) (b := 2)
    (t₀ := 0) (by norm_num) ⟨by norm_num, by norm_num⟩ (g := fun _ => (1 : ℂ)) (h := h)
    contDiffOn_const (by fun_prop)
    (fun t ht => by
      rw [hd]; dsimp only
      rw [swallowtailYAxis_deriv_factor, neg_pos]
      have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (mul_pos (by linarith [ht.1]) hq))
    (fun t ht => by
      rw [hd]; dsimp only
      rw [swallowtailYAxis_deriv_factor, neg_lt_zero]
      have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      exact mul_pos (by linarith [ht.1]) (mul_pos (by linarith [ht.1]) hq))
    (by rw [hdd]; norm_num)
  refine H.congr' (Eventually.of_forall fun lam => ?_) EventuallyEq.rfl
  simp only [one_mul, hdd, h]
  congr 3
  · push_cast; ring
  · congr 1; field_simp

/-- The tail bound for the phase `s⁵ + 5s²/2` on `[2, S]`. -/
private theorem norm_integral_swallowtailYAxis_tail_le {lam S : ℝ} (hlam : 0 < lam) (hS : 2 ≤ S) :
    ‖∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))‖ ≤
      2 / (lam * 90) := by
  have h := norm_integral_exp_phase_tail_le (φ := fun s => s ^ 5 + 5 / 2 * s ^ 2)
    (φ' := fun s => 5 * s ^ 4 + 5 * s) (φ'' := fun s => 20 * s ^ 3 + 5) hS hlam
    hasDerivAt_swallowtailYAxis_phase
    (fun s => by
      convert ((hasDerivAt_pow 4 s).const_mul (5 : ℝ)).add
        ((hasDerivAt_id' s).const_mul (5 : ℝ)) using 1
      norm_num; ring)
    (by fun_prop)
    (fun s hs => by nlinarith [pow_le_pow_left₀ (by norm_num) hs 4])
    (fun s hs => by have : 0 ≤ s := by linarith
                    positivity)
  norm_num at h ⊢
  exact h

/-- The tail bound for the reflected phase `s⁵ - 5s²/2` on `[2, S]`. -/
private theorem norm_integral_swallowtailYAxis_tail_left_le {lam S : ℝ} (hlam : 0 < lam)
    (hS : 2 ≤ S) :
    ‖∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 2 * s ^ 2 : ℝ) : ℂ))‖ ≤
      2 / (lam * 70) := by
  have h := norm_integral_exp_phase_tail_le (φ := fun s => s ^ 5 - 5 / 2 * s ^ 2)
    (φ' := fun s => 5 * s ^ 4 - 5 * s) (φ'' := fun s => 20 * s ^ 3 - 5) hS hlam
    (fun s => by
      convert (hasDerivAt_pow 5 s).sub ((hasDerivAt_pow 2 s).const_mul (5 / 2 : ℝ)) using 1
      norm_num; ring)
    (fun s => by
      convert ((hasDerivAt_pow 4 s).const_mul (5 : ℝ)).sub
        ((hasDerivAt_id' s).const_mul (5 : ℝ)) using 1
      norm_num; ring)
    (by fun_prop)
    (fun s hs => by
      have h3 : 8 ≤ s ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hs 3]
      nlinarith)
    (fun s hs => by nlinarith [pow_le_pow_left₀ (by norm_num) hs 3])
  norm_num at h ⊢
  exact h

/-- The decomposition bound behind 36.11.5: the distance of `Ψ₃(0, 5q³/2, 0)/q` from
`conj M₂ + M₁` is bounded by the errors of the two stationary pieces and the two tails. -/
private theorem norm_swallowtailYAxis_sub_le {q : ℝ} (hq : 0 < q) (M₁ M₂ : ℂ) :
    ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 5 / 2 * q ^ 3, 0] - (conj M₂ + M₁)‖ ≤
      ‖(∫ s in (-2 : ℝ)..(-1 / 2), exp (I * (q ^ 5 : ℝ) * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))) -
          M₁‖ +
        ‖(∫ s in (-1 / 2 : ℝ)..2,
          exp (I * (q ^ 5 : ℝ) * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))) - M₂‖ +
        2 / (q ^ 5 * 90) + 2 / (q ^ 5 * 70) := by
  set lam : ℝ := q ^ 5
  have hlam : 0 < lam := by positivity
  set J₁ := ∫ s in (-2 : ℝ)..(-1 / 2), exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))
  set J₂ := ∫ s in (-1 / 2 : ℝ)..2, exp (I * lam * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))
  refine le_of_tendsto (((tendsto_integral_swallowtailYAxis hq).sub_const
    (conj M₂ + M₁)).norm) ?_
  filter_upwards [eventually_ge_atTop 2] with S hS
  rw [integral_swallowtailYAxis_split]
  set T := ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))
  set T' := ∫ s in (2 : ℝ)..S, exp (I * lam * ((s ^ 5 - 5 / 2 * s ^ 2 : ℝ) : ℂ))
  have hT : ‖T‖ ≤ 2 / (lam * 90) := norm_integral_swallowtailYAxis_tail_le hlam hS
  have hT' : ‖T'‖ ≤ 2 / (lam * 70) := norm_integral_swallowtailYAxis_tail_left_le hlam hS
  have e : conj T' + J₁ + conj J₂ + T - (conj M₂ + M₁) =
      conj T' + (J₁ - M₁) + conj (J₂ - M₂) + T := by
    rw [map_sub]; ring
  rw [e]
  have h1 := norm_add_le (conj T' + (J₁ - M₁) + conj (J₂ - M₂)) T
  have h2 := norm_add_le (conj T' + (J₁ - M₁)) (conj (J₂ - M₂))
  have h3 := norm_add_le (conj T') (J₁ - M₁)
  rw [Complex.norm_conj] at h2 h3
  linarith

/-- 36.11.5 in the variable `q = (2y/5)^{1/3}`, with an `O(q⁻⁴)` remainder. -/
private theorem swallowtailYAxis_isBigO :
    (fun q : ℝ => cuspoidIntegral 3 ![0, 5 / 2 * q ^ 3, 0] - (q : ℂ) *
      (conj (exp (I * (-(π / 4) : ℝ)) * (Real.sqrt (2 * π / (5 * q ^ 5)) : ℂ)) +
        exp (I * ((q ^ 5 * (3 / 2) - π / 4 : ℝ) : ℂ)) *
          (Real.sqrt (2 * π / (15 * q ^ 5)) : ℂ)))
      =O[atTop] (fun q : ℝ => (q ^ 4)⁻¹) := by
  obtain ⟨C₁, hC₁⟩ := swallowtailYAxis_stationary_max.bound
  obtain ⟨C₂, hC₂⟩ := swallowtailYAxis_stationary_min.bound
  have h5 := tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)
  refine IsBigO.of_bound (C₁ + C₂ + 2 / 90 + 2 / 70) ?_
  filter_upwards [h5.eventually hC₁, h5.eventually hC₂, eventually_gt_atTop 0]
    with q hq1 hq2 hq
  set lam : ℝ := q ^ 5 with hlam_def
  have hlam : 0 < lam := by positivity
  set J₁ := ∫ s in (-2 : ℝ)..(-1 / 2), exp (I * lam * ((s ^ 5 + 5 / 2 * s ^ 2 : ℝ) : ℂ))
  set J₂ := ∫ s in (-1 / 2 : ℝ)..2, exp (I * lam * ((-(s ^ 5 + 5 / 2 * s ^ 2) : ℝ) : ℂ))
  set M₁ : ℂ := exp (I * ((lam * (3 / 2) - π / 4 : ℝ) : ℂ)) *
    (Real.sqrt (2 * π / (15 * lam)) : ℂ)
  set M₂ : ℂ := exp (I * (-(π / 4) : ℝ)) * (Real.sqrt (2 * π / (5 * lam)) : ℂ)
  have hinv : ‖((lam : ℂ))⁻¹‖ = 1 / lam := by
    rw [norm_inv, norm_real, Real.norm_of_nonneg hlam.le, one_div]
  have hJ₁ : ‖J₁ - M₁‖ ≤ C₁ / lam := by
    have : ‖J₁ - M₁‖ ≤ C₁ * ‖((lam : ℂ))⁻¹‖ := by
      convert hq1 using 3; simp only [M₁]; push_cast; ring_nf
    rwa [hinv, mul_one_div] at this
  have hJ₂ : ‖J₂ - M₂‖ ≤ C₂ / lam := by
    have : ‖J₂ - M₂‖ ≤ C₂ * ‖((lam : ℂ))⁻¹‖ := hq2
    rwa [hinv, mul_one_div] at this
  have hkey := (norm_swallowtailYAxis_sub_le hq M₁ M₂).trans
    (by gcongr : _ ≤ C₁ / lam + C₂ / lam + 2 / (lam * 90) + 2 / (lam * 70))
  rw [norm_sub_ofReal_mul_eq hq, norm_inv, Real.norm_of_nonneg (by positivity)]
  calc q * ‖(q⁻¹ : ℝ) • cuspoidIntegral 3 ![0, 5 / 2 * q ^ 3, 0] - (conj M₂ + M₁)‖
      ≤ q * (C₁ / lam + C₂ / lam + 2 / (lam * 90) + 2 / (lam * 70)) := by gcongr
    _ = (C₁ + C₂ + 2 / 90 + 2 / 70) * (q ^ 4)⁻¹ := by rw [hlam_def]; field_simp

/-- The leading term of 36.11.5 in the variable `q`. -/
private theorem swallowtailYAxis_target {q : ℝ} (hq : 0 < q) :
    exp (I * π / 4) * (Real.sqrt (π / (5 / 2 * q ^ 3)) : ℂ) *
      (1 - I / Real.sqrt 3 *
        exp (3 / 2 * I * ((2 * (5 / 2 * q ^ 3) / 5) ^ (5 / 3 : ℝ) : ℝ))) =
    (q : ℂ) * (conj (exp (I * (-(π / 4) : ℝ)) * (Real.sqrt (2 * π / (5 * q ^ 5)) : ℂ)) +
      exp (I * ((q ^ 5 * (3 / 2) - π / 4 : ℝ) : ℂ)) *
        (Real.sqrt (2 * π / (15 * q ^ 5)) : ℂ)) := by
  have hp : (2 * (5 / 2 * q ^ 3) / 5) ^ (5 / 3 : ℝ) = q ^ 5 := by
    rw [show 2 * (5 / 2 * q ^ 3) / 5 = q ^ 3 by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul hq.le]
    norm_num
  have hsq : ∀ X : ℝ, q * Real.sqrt X = Real.sqrt (q ^ 2 * X) := fun X => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
  have hr : Real.sqrt (π / (5 / 2 * q ^ 3)) = q * Real.sqrt (2 * π / (5 * q ^ 5)) := by
    rw [hsq]; congr 1; field_simp
  have hr3 : Real.sqrt (π / (5 / 2 * q ^ 3)) / Real.sqrt 3 =
      q * Real.sqrt (2 * π / (15 * q ^ 5)) := by
    rw [← Real.sqrt_div' _ (by norm_num), hsq]
    congr 1; field_simp; ring
  have hC : conj (exp (I * (-(π / 4) : ℝ)) * (Real.sqrt (2 * π / (5 * q ^ 5)) : ℂ)) =
      exp (I * π / 4) * (Real.sqrt (2 * π / (5 * q ^ 5)) : ℂ) := by
    rw [map_mul, ← exp_conj, conj_ofReal]; congr 2
    rw [map_mul, conj_I, conj_ofReal]; push_cast; ring
  have hE : exp (I * ((q ^ 5 * (3 / 2) - π / 4 : ℝ) : ℂ)) =
      exp (I * π / 4) * (-I) * exp (3 / 2 * I * ((q ^ 5 : ℝ) : ℂ)) := by
    have hi : exp (-(π / 2 * I)) = -I := by
      rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [← hi, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  rw [hp]
  calc _ = exp (I * π / 4) * (Real.sqrt (π / (5 / 2 * q ^ 3)) : ℂ) -
        exp (I * π / 4) * I * exp (3 / 2 * I * ((q ^ 5 : ℝ) : ℂ)) *
          ((Real.sqrt (π / (5 / 2 * q ^ 3)) / Real.sqrt 3 : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hr3, hr, hC, hE]; push_cast; ring

/-- `(π/y)^{1/2}` in the variable `q`. -/
private theorem swallowtailYAxis_amplitude {q : ℝ} (hq : 0 < q) :
    Real.sqrt (π / (5 / 2 * q ^ 3)) = 2 * q * Real.sqrt (π / (10 * q ^ 5)) := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * q), ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp; ring

/-- The swallowtail integral on the `y`-axis, `y → +∞` (DLMF 36.11.5):
`Ψ₃(0, y, 0) = exp(iπ/4)√(π/y)(1 - (i/√3) exp(3i(2y/5)^{5/3}/2) + o(1))`. -/
theorem cuspoidIntegral_three_yAxis_atTop_isLittleO :
    (fun y : ℝ => cuspoidIntegral 3 ![0, y, 0] -
        exp (I * π / 4) * (Real.sqrt (π / y) : ℂ) *
          (1 - I / Real.sqrt 3 * exp (3 / 2 * I * ((2 * y / 5) ^ (5 / 3 : ℝ) : ℝ)))) =o[atTop]
      (fun y : ℝ => Real.sqrt (π / y)) := by
  set qf : ℝ → ℝ := fun y => (2 * y / 5) ^ (1 / 3 : ℝ) with hqf
  have hq : Tendsto qf atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      |>.atTop_div_const (by norm_num))
  have H := (swallowtailYAxis_isBigO.trans_isLittleO
    isLittleO_inv_pow_four_swallowtailXAxis).comp_tendsto hq
  have hrep : ∀ y : ℝ, 0 < y → ∃ q, 0 < q ∧ y = 5 / 2 * q ^ 3 ∧ qf y = q := by
    intro y hy
    have hay : 0 < 2 * y / 5 := by positivity
    refine ⟨qf y, Real.rpow_pos_of_pos hay _, ?_, rfl⟩
    rw [hqf]; dsimp only
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow hay.le
      (by norm_num)]
    ring
  refine H.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with y hy
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep y hy
    simp only [Function.comp_apply, hqx]
    rw [swallowtailYAxis_target hq0]
  · filter_upwards [eventually_gt_atTop 0] with y hy
    obtain ⟨q, hq0, rfl, hqx⟩ := hrep y hy
    simp only [Function.comp_apply, hqx]
    rw [swallowtailYAxis_amplitude hq0]

/-! ### The positive `x`-axis of the swallowtail -/

/-- The exponent after scaling `x = 20a⁴`, `t = a z`. -/
private def positiveSwallowtailPhase (z : ℂ) : ℂ := I * (z ^ 5 + 20 * z)

/-- The real part of the exponent on horizontal lines. -/
private lemma re_positiveSwallowtailPhase (s t : ℝ) :
    (positiveSwallowtailPhase (s + t * I)).re =
      -5 * t * (s ^ 2 - t ^ 2) ^ 2 + 4 * t ^ 5 - 20 * t := by
  simp [positiveSwallowtailPhase, pow_succ, mul_re, mul_im, add_re, add_im]
  ring

/-- On the line through the two saddles the real part is a negative square plus a constant. -/
private lemma re_positiveSwallowtailPhase_shift (s : ℝ) :
    (positiveSwallowtailPhase (s + I)).re = -5 * (s ^ 2 - 1) ^ 2 - 16 := by
  have h := re_positiveSwallowtailPhase s 1
  norm_num at h ⊢
  linarith

/-- The exponent on that line expanded about the right saddle `1 + i`. -/
private lemma positiveSwallowtailPhase_shift (s : ℂ) :
    positiveSwallowtailPhase (1 + s + I) =
      -16 + 16 * I - (20 + 20 * I) * s ^ 2 - 20 * s ^ 3 +
        (-5 + 5 * I) * s ^ 4 + I * s ^ 5 := by
  have hI₃ : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI₄ : I ^ 4 = 1 := by rw [pow_succ, hI₃]; linear_combination -I_sq
  have hI₅ : I ^ 5 = I := by rw [pow_succ, hI₄, one_mul]
  have hI₆ : I ^ 6 = -1 := by rw [pow_succ, hI₅, I_mul_I]
  unfold positiveSwallowtailPhase
  ring_nf
  simp only [I_sq, hI₃, hI₄, hI₅, hI₆]
  ring

/-- The shifted integrand is absolutely integrable for every positive scale. -/
private lemma integrable_positiveSwallowtail_shifted {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : ℝ => exp (lam * positiveSwallowtailPhase (s + I))) := by
  refine ((integrable_exp_neg_mul_sq (show 0 < 5 * lam by positivity)).const_mul
    (Real.exp (-6 * lam))).mono'
      (by unfold positiveSwallowtailPhase; fun_prop) (ae_of_all _ fun s => ?_)
  rw [norm_exp, re_ofReal_mul, re_positiveSwallowtailPhase_shift, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : s ^ 2 - 2 ≤ (s ^ 2 - 1) ^ 2 := by nlinarith [sq_nonneg (s ^ 2 - 3 / 2)]
  nlinarith [mul_le_mul_of_nonneg_left h hlam.le]

/-- Each vertical side of the contour rectangle has vanishing integral at large radius. -/
private lemma tendsto_integral_positiveSwallowtail_vertical {lam : ℝ} (hlam : 0 < lam)
    (side : Bool) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..1,
      exp (lam * positiveSwallowtailPhase (((if side then R else -R : ℝ) : ℂ) + t * I)))
      atTop (𝓝 0) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_zero (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (G := ℂ)]
  have hsq (R t : ℝ) (hR : 2 ≤ R) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      R ^ 4 ≤ (2 : ℝ) * (R ^ 2 - t ^ 2) ^ 2 := by
    have hR₀ : 0 ≤ R := by linarith
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hR₂ : 4 ≤ R ^ 2 := by nlinarith
    have hd : (3 / 4 : ℝ) * R ^ 2 ≤ R ^ 2 - t ^ 2 := by linarith
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (3 / 4 : ℝ) * R ^ 2) hd 2
    nlinarith [pow_nonneg hR₀ 4]
  have hnorm (R t : ℝ) (hR : 2 ≤ R) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      ‖exp (lam * positiveSwallowtailPhase (((if side then R else -R : ℝ) : ℂ) + t * I))‖ ≤
        Real.exp (-(lam * t) * R ^ 4) := by
    rw [norm_exp, re_ofReal_mul, re_positiveSwallowtailPhase]
    have he : (if side then R else -R) ^ 2 = R ^ 2 := by cases side <;> simp
    rw [he]
    apply Real.exp_le_exp.mpr
    have ht₅ : t ^ 5 ≤ t := by
      rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) ht.1.le
    have h := mul_le_mul_of_nonneg_left (hsq R t hR ht) ht.1.le
    have hre : -5 * t * (R ^ 2 - t ^ 2) ^ 2 + 4 * t ^ 5 - 20 * t ≤ -t * R ^ 4 := by
      nlinarith only [h, ht₅, ht.1.le, mul_nonneg ht.1.le (sq_nonneg (R ^ 2 - t ^ 2))]
    calc _ ≤ lam * (-t * R ^ 4) := mul_le_mul_of_nonneg_left hre hlam.le
      _ = _ := by ring
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (Eventually.of_forall fun R => by unfold positiveSwallowtailPhase; fun_prop)
      ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hexp : -(lam * t) * R ^ 4 ≤ 0 := by
      rw [neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam.le ht.1.le)
        (pow_nonneg (by linarith) _))
    exact (hnorm R t hR ht).trans (Real.exp_le_one_iff.mpr hexp)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hexp : Tendsto (fun R : ℝ => Real.exp (-(lam * t) * R ^ 4)) atTop (𝓝 0) := by
      have hp : Tendsto (fun R : ℝ => (lam * t) * R ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).const_mul_atTop (mul_pos hlam ht.1)
      simpa only [neg_mul, Function.comp_def] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp))
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop (2 : ℝ)).mono fun R hR => hnorm R t hR ht) hexp

/-- The normalized integrand for the right saddle, with inverse square-root scale `b`. -/
private def positiveSwallowtailSaddleIntegrand (b u : ℝ) : ℂ :=
  if 0 < 1 + b * u then
    exp (-(20 + 20 * I) * (u : ℂ) ^ 2 - 20 * b * (u : ℂ) ^ 3 +
      (-5 + 5 * I) * (b : ℂ) ^ 2 * (u : ℂ) ^ 4 + I * (b : ℂ) ^ 3 * (u : ℂ) ^ 5)
  else 0

/-- The normalized kernel is dominated by a fixed Gaussian. -/
private lemma norm_positiveSwallowtailSaddleIntegrand_le (b u : ℝ) :
    ‖positiveSwallowtailSaddleIntegrand b u‖ ≤ Real.exp (-5 * u ^ 2) := by
  unfold positiveSwallowtailSaddleIntegrand
  split_ifs with h
  · rw [norm_exp, Real.exp_le_exp]
    have he : (-(20 + 20 * I) * (u : ℂ) ^ 2 - 20 * b * (u : ℂ) ^ 3 +
        (-5 + 5 * I) * (b : ℂ) ^ 2 * (u : ℂ) ^ 4 + I * (b : ℂ) ^ 3 * (u : ℂ) ^ 5).re =
        -5 * u ^ 2 * (2 + b * u) ^ 2 := by
      simp [add_re, sub_re, neg_re, mul_re, mul_im, ← ofReal_pow]
      ring
    rw [he]
    have h₁ : 1 ≤ 2 + b * u := by linarith
    have h₂ : (1 : ℝ) ≤ (2 + b * u) ^ 2 := one_le_pow₀ h₁
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg u)]
  · simpa only [norm_zero] using Real.exp_nonneg (-5 * u ^ 2)

/-- In the right-saddle coordinates the integral tends to a complex Gaussian. -/
private lemma tendsto_integral_positiveSwallowtailSaddle :
    Tendsto (fun b : ℝ => ∫ u : ℝ, positiveSwallowtailSaddleIntegrand b u) (𝓝 0)
      (𝓝 (∫ u : ℝ, exp (-(20 + 20 * I) * (u : ℂ) ^ 2))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-5 * u ^ 2))
    (Eventually.of_forall fun b => ?_) (Eventually.of_forall fun b =>
      ae_of_all _ (norm_positiveSwallowtailSaddleIntegrand_le b))
    (integrable_exp_neg_mul_sq (by norm_num)) (ae_of_all _ fun u => ?_)
  · unfold positiveSwallowtailSaddleIntegrand
    exact ((by fun_prop : Measurable fun u : ℝ => exp (-(20 + 20 * I) * (u : ℂ) ^ 2 -
      20 * b * (u : ℂ) ^ 3 + (-5 + 5 * I) * (b : ℂ) ^ 2 * (u : ℂ) ^ 4 +
        I * (b : ℂ) ^ 3 * (u : ℂ) ^ 5)).ite (measurableSet_lt measurable_const (by fun_prop))
          measurable_const).aestronglyMeasurable
  · have hc : Continuous (fun b : ℝ => exp (-(20 + 20 * I) * (u : ℂ) ^ 2 -
        20 * b * (u : ℂ) ^ 3 + (-5 + 5 * I) * (b : ℂ) ^ 2 * (u : ℂ) ^ 4 +
          I * (b : ℂ) ^ 3 * (u : ℂ) ^ 5)) := by fun_prop
    have hp : ∀ᶠ b : ℝ in 𝓝 0, 0 < 1 + b * u := by
      have ho : IsOpen {b : ℝ | 0 < 1 + b * u} :=
        isOpen_lt continuous_const (by fun_prop)
      exact ho.mem_nhds (by simp : (0 : ℝ) ∈ {b : ℝ | 0 < 1 + b * u})
    refine (show Tendsto _ (𝓝 (0 : ℝ)) (𝓝 (exp (-(20 + 20 * I) * (u : ℂ) ^ 2))) by
      simpa using hc.tendsto 0).congr' ?_
    filter_upwards [hp] with b hb
    simp only [positiveSwallowtailSaddleIntegrand, ite_eq_left hb]
    congr 1
    ring

/-- The real-line integral may be shifted up to the horizontal line through the saddles. -/
private lemma positiveSwallowtail_eq_integral_shift {a : ℝ} (ha : 0 < a) :
    cuspoidIntegral 3 ![20 * a ^ 4, 0, 0] =
      (a : ℂ) * ∫ s : ℝ, exp ((a ^ 5 : ℝ) * positiveSwallowtailPhase (s + I)) := by
  let lam : ℝ := a ^ 5
  have hlam : 0 < lam := by positivity
  let f : ℂ → ℂ := fun z => exp (lam * positiveSwallowtailPhase z)
  have hf : Differentiable ℂ f := by unfold f positiveSwallowtailPhase; fun_prop
  have hreal : Tendsto (fun R : ℝ => ∫ s in -R..R, f s) atTop
      (𝓝 ((a⁻¹ : ℝ) • cuspoidIntegral 3 ![20 * a ^ 4, 0, 0])) := by
    have h := tendsto_integral_symm_comp_mul ha (tendsto_integral_symm_of_hasIntegralWholeLine
      (hasIntegralWholeLine_cuspoidIntegral 3 ![20 * a ^ 4, 0, 0]))
    refine h.congr fun R => intervalIntegral.integral_congr fun s _ => ?_
    simp [f, lam, positiveSwallowtailPhase, cuspoidPotential, Fin.sum_univ_three]
    congr 1
    ring
  have hrect (R : ℝ) :
      (∫ s in -R..R, f s) = (∫ s in -R..R, f (s + I)) -
        I • (∫ t in (0 : ℝ)..1, f ((R : ℂ) + t * I)) +
        I • (∫ t in (0 : ℝ)..1, f ((-R : ℝ) + t * I)) := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) : ℂ)
      ((R : ℂ) + I) hf.differentiableOn
    simp only [ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, add_zero, zero_add,
      ofReal_zero, ofReal_one, zero_mul, one_mul, smul_eq_mul] at h ⊢
    linear_combination h
  have hshift := intervalIntegral_tendsto_integral (integrable_positiveSwallowtail_shifted hlam)
    tendsto_neg_atTop_atBot (tendsto_id (α := ℝ))
  have hright := (tendsto_integral_positiveSwallowtail_vertical hlam true).const_smul I
  have hleft := (tendsto_integral_positiveSwallowtail_vertical hlam false).const_smul I
  have hfinal : Tendsto (fun R : ℝ => ∫ s in -R..R, f s) atTop
      (𝓝 (∫ s : ℝ, f (s + I))) := by
    have h := (hshift.sub hright).add hleft
    have hr : Tendsto (fun R : ℝ => (∫ s in -R..R, f (s + I)) -
        I • (∫ t in (0 : ℝ)..1, f ((R : ℂ) + t * I)) +
        I • (∫ t in (0 : ℝ)..1, f ((-R : ℝ) + t * I))) atTop
        (𝓝 (∫ s : ℝ, f (s + I))) := by
      simpa only [smul_zero, sub_zero, add_zero, id_eq, ite_true, Bool.false_eq_true, ite_false]
        using h
    exact hr.congr fun R => (hrect R).symm
  have he := tendsto_nhds_unique hreal hfinal
  rw [← he, real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha.ne', ofReal_one, one_mul]

/-- The left half of the shifted contour contributes the conjugate of the right half. -/
private lemma integral_positiveSwallowtail_shift_eq {lam : ℝ} (hlam : 0 < lam) :
    (∫ s : ℝ, exp (lam * positiveSwallowtailPhase (s + I))) =
      (2 * (∫ s in Ioi (0 : ℝ), exp (lam * positiveSwallowtailPhase (s + I))).re : ℝ) := by
  let f : ℝ → ℂ := fun s => exp (lam * positiveSwallowtailPhase (s + I))
  have hi : Integrable f := integrable_positiveSwallowtail_shifted hlam
  have hc : Continuous f := by unfold f positiveSwallowtailPhase; fun_prop
  have hconj (s : ℝ) : f (-s) = conj (f s) := by
    simp only [f, ← exp_conj, ofReal_neg, map_mul, conj_ofReal, positiveSwallowtailPhase,
      map_add, map_pow, conj_I, map_ofNat]
    congr 1
    rw [show -(s : ℂ) + I = -((s : ℂ) + -I) by ring]
    norm_num [neg_pow]
    ring
  have hsplit (R : ℝ) : ∫ s in -R..R, f s =
      conj (∫ s in (0 : ℝ)..R, f s) + ∫ s in (0 : ℝ)..R, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)]
    congr 1
    rw [← intervalIntegral.intervalIntegral_conj, show (0 : ℝ) = -0 by norm_num,
      ← intervalIntegral.integral_comp_neg, neg_zero]
    exact intervalIntegral.integral_congr fun s _ => hconj s
  have hl := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
    (tendsto_id (α := ℝ))
  have hr := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn (tendsto_id (α := ℝ))
  have h := (((continuous_conj.tendsto _).comp hr).add hr).congr fun R => (hsplit R).symm
  have he := tendsto_nhds_unique hl h
  change (∫ s, f s) = ((2 * (∫ s in Ioi (0 : ℝ), f s).re : ℝ) : ℂ)
  rw [he]
  apply Complex.ext <;> simp [two_mul]

/-- The factor left by the quadratic model after taking its phase out. -/
private def positiveSwallowtailGaussianMagnitude : ℝ := Real.sqrt (π / (20 * Real.sqrt 2))

/-- The limiting Gaussian has argument `-π/8`. -/
private lemma integral_positiveSwallowtailGaussian :
    ∫ u : ℝ, exp (-(20 + 20 * I) * (u : ℂ) ^ 2) =
      (positiveSwallowtailGaussianMagnitude : ℂ) * exp (-I * π / 8) := by
  let r : ℝ := π / (20 * Real.sqrt 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : (20 + 20 * I : ℂ) = ((20 * Real.sqrt 2 : ℝ) : ℂ) * exp ((π / 4 : ℝ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h₂ : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext <;> simp [mul_re, mul_im] <;> nlinarith
  have hp : (π : ℂ) / (20 + 20 * I) = exp (Real.log r - (π / 4 : ℝ) * I) := by
    rw [hb, sub_eq_add_neg, exp_add, ← ofReal_exp, Real.exp_log hr, exp_neg]
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [r, ofReal_div, ofReal_mul, ofReal_ofNat]
    field_simp [hs, exp_ne_zero]
  rw [integral_gaussian_complex (by norm_num : 0 < (20 + 20 * I : ℂ).re), hp,
    cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp; linarith [Real.pi_pos])
      (by simp; linarith [Real.pi_pos])]
  change _ = (Real.sqrt r : ℂ) * exp (-I * π / 8)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- Affine rescaling at the right saddle gives the normalized kernel. -/
private lemma integral_positiveSwallowtailSaddle_eq {lam : ℝ} (hlam : 0 < lam) :
    ∫ u : ℝ, positiveSwallowtailSaddleIntegrand (Real.sqrt lam)⁻¹ u =
      (Real.sqrt lam : ℂ) * exp (16 * lam - 16 * I * lam) *
        ∫ s in Ioi (0 : ℝ), exp (lam * positiveSwallowtailPhase (s + I)) := by
  let b := (Real.sqrt lam)⁻¹
  let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator
    (fun s : ℝ => exp (lam * positiveSwallowtailPhase (s + I)))
  let E : ℂ := exp (16 * lam - 16 * I * lam)
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hlam)
  have hb₂ : (lam : ℂ) * (b : ℂ) ^ 2 = 1 := by
    exact_mod_cast (show lam * b ^ 2 = 1 by
      rw [show b = (Real.sqrt lam)⁻¹ from rfl, inv_pow, Real.sq_sqrt hlam.le,
        mul_inv_cancel₀ hlam.ne'])
  have hf (u : ℝ) : positiveSwallowtailSaddleIntegrand b u = E * f (1 + b * u) := by
    by_cases h : 0 < 1 + b * u
    · rw [positiveSwallowtailSaddleIntegrand, ite_eq_left h]
      simp only [E, f, indicator_of_mem (show 1 + b * u ∈ Ioi (0 : ℝ) from h), ← exp_add]
      congr 1
      push_cast
      rw [show (1 : ℂ) + (b : ℂ) * u + I = 1 + ((b : ℂ) * u) + I from rfl,
        positiveSwallowtailPhase_shift]
      linear_combination ((20 + 20 * I) * (u : ℂ) ^ 2 + 20 * b * (u : ℂ) ^ 3 -
        (-5 + 5 * I) * (b : ℂ) ^ 2 * (u : ℂ) ^ 4 - I * (b : ℂ) ^ 3 * (u : ℂ) ^ 5) * hb₂
    · simp [positiveSwallowtailSaddleIntegrand, h, f]
  change (∫ u : ℝ, positiveSwallowtailSaddleIntegrand b u) = _
  rw [funext hf, integral_const_mul, Measure.integral_comp_mul_left (fun s : ℝ => f (1 + s)),
    integral_add_left_eq_self f 1, abs_of_pos (inv_pos.mpr hb), real_smul]
  rw [show b⁻¹ = Real.sqrt lam from inv_inv _]
  simp only [f, integral_indicator measurableSet_Ioi, E]
  ring

/-- The factor extracted from the two shifted saddle contributions. -/
private def positiveSwallowtailAmplitude (a : ℝ) : ℝ :=
  2 * a * (Real.sqrt (a ^ 5))⁻¹ * Real.exp (-16 * a ^ 5)

/-- The canonical integral in terms of the normalized right-saddle integral. -/
private lemma positiveSwallowtail_eq_re {a : ℝ} (ha : 0 < a) :
    cuspoidIntegral 3 ![20 * a ^ 4, 0, 0] =
      (positiveSwallowtailAmplitude a * (exp (16 * I * (a : ℂ) ^ 5) *
        ∫ u : ℝ, positiveSwallowtailSaddleIntegrand (Real.sqrt (a ^ 5))⁻¹ u).re : ℝ) := by
  let lam : ℝ := a ^ 5
  let b : ℝ := (Real.sqrt lam)⁻¹
  have hlam : 0 < lam := by positivity
  have hroot : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have he : (∫ s in Ioi (0 : ℝ), exp (lam * positiveSwallowtailPhase (s + I))) =
      (b : ℂ) * (exp (-16 * lam + 16 * I * lam) *
        ∫ u : ℝ, positiveSwallowtailSaddleIntegrand b u) := by
    change _ = (b : ℂ) * (exp (-16 * lam + 16 * I * lam) *
      ∫ u : ℝ, positiveSwallowtailSaddleIntegrand (Real.sqrt lam)⁻¹ u)
    rw [integral_positiveSwallowtailSaddle_eq hlam]
    have hb : (b : ℂ) * (Real.sqrt lam : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hroot
    have he : exp (-16 * (lam : ℂ) + 16 * I * lam) * exp (16 * lam - 16 * I * lam) = 1 := by
      rw [← exp_add, show -16 * (lam : ℂ) + 16 * I * lam + (16 * lam - 16 * I * lam) = 0 by
        ring, exp_zero]
    let J : ℂ := ∫ s in Ioi (0 : ℝ), exp (lam * positiveSwallowtailPhase (s + I))
    change J = (b : ℂ) * (exp (-16 * lam + 16 * I * lam) *
      (↑(Real.sqrt lam) * exp (16 * lam - 16 * I * lam) * J))
    calc
      J = ((b : ℂ) * ↑(Real.sqrt lam) *
          (exp (-16 * (lam : ℂ) + 16 * I * lam) * exp (16 * lam - 16 * I * lam))) * J := by
        rw [hb, he, mul_one, one_mul]
      _ = _ := by ring
  let J : ℂ := ∫ u : ℝ, positiveSwallowtailSaddleIntegrand b u
  have hpart : (b : ℂ) * (exp (-16 * lam + 16 * I * lam) * J) =
      ((b * Real.exp (-16 * lam) : ℝ) : ℂ) * (exp (16 * I * (a : ℂ) ^ 5) * J) := by
    rw [exp_add, show -16 * (lam : ℂ) = ((-16 * lam : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, ofReal_mul, show (lam : ℂ) = (a : ℂ) ^ 5 by simp [lam]]
    simp only [mul_assoc]
  rw [positiveSwallowtail_eq_integral_shift ha, integral_positiveSwallowtail_shift_eq hlam, he]
  change (a : ℂ) * ↑(2 * ((b : ℂ) * (exp (-16 * lam + 16 * I * lam) * J)).re) = _
  rw [hpart, re_ofReal_mul, ← ofReal_mul]
  congr 1
  unfold positiveSwallowtailAmplitude
  change a * (2 * ((b * Real.exp (-16 * lam)) * (exp (16 * I * (a : ℂ) ^ 5) * J).re)) =
    2 * a * b * Real.exp (-16 * lam) * (exp (16 * I * (a : ℂ) ^ 5) * J).re
  ring

/-- The real part of the rotated Gaussian gives the leading cosine. -/
private lemma positiveSwallowtailGaussian_re (a : ℝ) :
    (exp (16 * I * (a : ℂ) ^ 5) *
      ∫ u : ℝ, exp (-(20 + 20 * I) * (u : ℂ) ^ 2)).re =
        positiveSwallowtailGaussianMagnitude * Real.cos (16 * a ^ 5 - π / 8) := by
  rw [integral_positiveSwallowtailGaussian, ← mul_assoc, mul_comm (exp _), mul_assoc,
    re_ofReal_mul, ← exp_add,
    show 16 * I * (a : ℂ) ^ 5 + -I * π / 8 = ((16 * a ^ 5 - π / 8 : ℝ) : ℂ) * I by
      push_cast; ring,
    exp_ofReal_mul_I_re]

/-- Dominated convergence gives the positive-axis asymptotics in the scale `x = 20a⁴`. -/
private lemma positiveSwallowtail_sub_scaled_isLittleO :
    (fun a : ℝ => cuspoidIntegral 3 ![20 * a ^ 4, 0, 0] -
      ((positiveSwallowtailAmplitude a * positiveSwallowtailGaussianMagnitude *
        Real.cos (16 * a ^ 5 - π / 8) : ℝ) : ℂ)) =o[atTop]
      (fun a : ℝ => positiveSwallowtailAmplitude a * positiveSwallowtailGaussianMagnitude) := by
  have hb : Tendsto (fun a : ℝ => (Real.sqrt (a ^ 5))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop (by decide : (5 : ℕ) ≠ 0))).inv_tendsto_atTop
  have hlim := tendsto_integral_positiveSwallowtailSaddle.comp hb
  have hpos : 0 < positiveSwallowtailGaussianMagnitude := by
    unfold positiveSwallowtailGaussianMagnitude
    positivity
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hlim) _ (mul_pos hε hpos)] with a ha hd
  let G : ℂ := ∫ u : ℝ, exp (-(20 + 20 * I) * (u : ℂ) ^ 2)
  let H : ℂ := ∫ u : ℝ, positiveSwallowtailSaddleIntegrand (Real.sqrt (a ^ 5))⁻¹ u
  let E : ℂ := exp (16 * I * (a : ℂ) ^ 5)
  let B : ℝ := positiveSwallowtailAmplitude a
  have hB : 0 ≤ B := by unfold B positiveSwallowtailAmplitude; positivity
  have hE : ‖E‖ = 1 := by
    simp [E, norm_exp, mul_re, mul_im, ← ofReal_pow]
  have hh : B * positiveSwallowtailGaussianMagnitude * Real.cos (16 * a ^ 5 - π / 8) =
      B * (E * G).re := by rw [mul_assoc, ← positiveSwallowtailGaussian_re]
  have hdiff : B * (E * H).re - B * (E * G).re = B * (E * (H - G)).re := by
    rw [mul_sub, sub_re, mul_sub]
  change ‖cuspoidIntegral 3 ![20 * a ^ 4, 0, 0] -
      ((B * positiveSwallowtailGaussianMagnitude * Real.cos (16 * a ^ 5 - π / 8) : ℝ) : ℂ)‖ ≤ _
  rw [positiveSwallowtail_eq_re ha, hh, ← ofReal_sub, norm_real, Real.norm_eq_abs, hdiff,
    abs_mul, abs_of_nonneg hB]
  have hdist : ‖H - G‖ ≤ ε * positiveSwallowtailGaussianMagnitude := by
    exact (by simpa only [dist_eq_norm, Function.comp_apply, H, G] using hd :
      ‖H - G‖ < ε * positiveSwallowtailGaussianMagnitude).le
  calc B * |(E * (H - G)).re| ≤ B * ‖E * (H - G)‖ :=
      mul_le_mul_of_nonneg_left (abs_re_le_norm _) hB
    _ = B * ‖H - G‖ := by rw [norm_mul, hE, one_mul]
    _ ≤ B * (ε * positiveSwallowtailGaussianMagnitude) := mul_le_mul_of_nonneg_left hdist hB
    _ = _ := by
      change _ = ε * ‖B * positiveSwallowtailGaussianMagnitude‖
      rw [Real.norm_of_nonneg (mul_nonneg hB hpos.le)]
      ring

/-- The exponential rate and argument after setting `x = 20a⁴`. -/
private lemma positiveSwallowtail_angle {a : ℝ} (ha : 0 < a) :
    2 * Real.sqrt 2 * (20 * a ^ 4 / 5) ^ (5 / 4 : ℝ) = 16 * a ^ 5 := by
  have h₄ : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    calc (4 : ℝ) ^ (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 4 : ℝ) := by norm_num
      _ = Real.sqrt 2 := by
        rw [← Real.rpow_natCast_mul (by norm_num),
          show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h₅ : (4 : ℝ) ^ (5 / 4 : ℝ) = 4 * Real.sqrt 2 := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, h₄]
  rw [show 20 * a ^ 4 / 5 = 4 * a ^ 4 by ring, Real.mul_rpow (by norm_num) (by positivity),
    pow_four_rpow_eq ha.le, h₅, show (4 * (5 / 4) : ℝ) = ↑(5 : ℕ) by norm_num,
    Real.rpow_natCast]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination 8 * a ^ 5 * hs

/-- The DLMF prefactor after scaling, including the Gaussian magnitude. -/
private lemma positiveSwallowtail_prefactor {a : ℝ} (ha : 0 < a) :
    Real.sqrt (2 * π) / (5 * |20 * a ^ 4| ^ 3) ^ (1 / 8 : ℝ) *
        Real.exp (-(2 * Real.sqrt 2 * (20 * a ^ 4 / 5) ^ (5 / 4 : ℝ))) =
      positiveSwallowtailAmplitude a * positiveSwallowtailGaussianMagnitude := by
  have hs : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hD : 5 * |20 * a ^ 4| ^ 3 = (10 * Real.sqrt 2 * a ^ 3) ^ 4 := by
    simp only [abs_of_nonneg (by positivity : 0 ≤ 20 * a ^ 4), mul_pow, hs]
    ring
  have hroot : Real.sqrt (2 * π) / Real.sqrt (10 * Real.sqrt 2 * a ^ 3) =
      2 * a * Real.sqrt (π / (20 * Real.sqrt 2 * a ^ 5)) := by
    rw [← Real.sqrt_div' _ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * a),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [hD, ← Real.rpow_natCast_mul (by positivity),
    show ((4 : ℕ) : ℝ) * (1 / 8) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    positiveSwallowtail_angle ha, hroot, ← div_div,
    Real.sqrt_div (by positivity : 0 ≤ π / (20 * Real.sqrt 2))]
  simp only [positiveSwallowtailAmplitude, positiveSwallowtailGaussianMagnitude,
    div_eq_mul_inv, neg_mul]
  ring

/-- The positive-axis swallowtail asymptotics from the exact contour shift and its two saddles. -/
theorem cuspoidIntegral_three_x_atTop_shifted_contour :
    (fun x : ℝ => cuspoidIntegral 3 ![x, 0, 0] -
        ((Real.sqrt (2 * π) / (5 * |x| ^ 3) ^ (1 / 8 : ℝ) *
          Real.exp (-(2 * Real.sqrt 2 * (x / 5) ^ (5 / 4 : ℝ))) *
          Real.cos (2 * Real.sqrt 2 * (x / 5) ^ (5 / 4 : ℝ) - π / 8) : ℝ) : ℂ)) =o[atTop]
      (fun x : ℝ => Real.sqrt (2 * π) / (5 * |x| ^ 3) ^ (1 / 8 : ℝ) *
          Real.exp (-(2 * Real.sqrt 2 * (x / 5) ^ (5 / 4 : ℝ)))) := by
  let a := fun x : ℝ => Real.sqrt (Real.sqrt (x / 20))
  have hTa : Tendsto a atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 20)))
  have hAX (x : ℝ) (hx : 0 < x) : 0 < a x ∧ 20 * (a x) ^ 4 = x := by
    have hx₂ : 0 < x / 20 := by positivity
    refine ⟨by dsimp [a]; positivity, ?_⟩
    rw [show a x = Real.sqrt (Real.sqrt (x / 20)) from rfl, show (4 : ℕ) = 2 * 2 by decide,
      pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx₂.le]
    ring
  refine (positiveSwallowtail_sub_scaled_isLittleO.comp_tendsto hTa).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    obtain ⟨ha, he⟩ := hAX x hx
    simp only [Function.comp_apply]
    rw [← positiveSwallowtail_prefactor ha, ← positiveSwallowtail_angle ha, he]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    obtain ⟨ha, he⟩ := hAX x hx
    simp only [Function.comp_apply]
    rw [← positiveSwallowtail_prefactor ha, he]

end DLMF.CoalescingSaddles
