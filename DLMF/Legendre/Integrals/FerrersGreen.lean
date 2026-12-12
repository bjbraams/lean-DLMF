/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.BoundaryAsymptotics
public import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Integrals.FerrersBarnes
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import DLMF.Legendre.Integrals.FerrersOrthogonality

/-!
# Green identities and Ferrers product integrals

This file prepares the off-diagonal integrals of products of order-zero Ferrers functions over
`(-1, 1)`. They use Green's identity together with the logarithmic expansions of `𝖯_α` and `𝖰_α`
at `±1` (DLMF 14.8.3) and the domination of Ferrers functions by `(1-x²)^{-1/4}`. Helper names
live in the namespace `FerrersGreen`. The Barnes-type integral DLMF 14.17.5 and the
orthogonality relations DLMF 14.17.6–14.17.9 live in
`DLMF.Legendre.Integrals.FerrersOrthogonality`.

## Main definitions

* `FerrersGreen.constPos`, `FerrersGreen.constNeg`: the constant terms of `𝖰_α` at `+1` and `-1`.

## Main results

* `FerrersGreen.ferrersQ_pos_isBigO`, `FerrersGreen.ferrersQ_neg_isBigO`: logarithmic
  expansions of `𝖰_α` at the endpoints.
* `FerrersGreen.ferrersQ_neg`: DLMF 14.9.10 solved for `𝖰_ν(-x)`, for every regular `ν`.
* `FerrersGreen.boundary_neg`, `FerrersGreen.boundary_pos`, `FerrersGreen.integral_green`: Green's
  identity on `[-1, 1]` with the limits of the boundary form at `±1`.
* `FerrersGreen.integral_PP`, `FerrersGreen.integral_QQ`,
  `FerrersGreen.integral_ferrersP_mul_ferrersQ`: the Green
  integrals of `𝖯_ν 𝖯_λ`, `𝖰_ν 𝖰_λ` and `𝖯_ν 𝖰_λ`.
* `FerrersGreen.boundary_const`: closed form of the boundary constant `K_ν C_λ - K_λ C_ν`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

/-- `E → 0` and `ln τ · E → 0` when `E = O(τ ln τ)`. -/
theorem FerrersGreen.error_limits {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝[>] 0)) {E : ℝ → ℂ}
    (hE : E =O[l] (fun x => τ x * Real.log (τ x))) :
    Tendsto E l (𝓝 0) ∧ Tendsto (fun x => ((Real.log (τ x) : ℝ) : ℂ) * E x) l (𝓝 0) := by
  obtain ⟨-, -, -, h1, h2⟩ := FerrersGreen.basic_limits hτ
  refine ⟨hE.trans_tendsto h1, ?_⟩
  have hU : (fun x => ((Real.log (τ x) : ℝ) : ℂ)) =O[l] (fun x => Real.log (τ x)) :=
    isBigO_ofReal_left.mpr (isBigO_refl _ _)
  exact (hU.mul hE).trans_tendsto h2

/-- Limit of the Green boundary form at an endpoint `x = -1 + 2τ`, `τ → 0⁺`, for functions with
expansions `f = -k_f ln τ + c_f + O(τ ln τ)` etc. whose degree-shifted partners satisfy
`k_{f₁} = -k_f`, `c_{f₁} = -c_f + r_f`, `(ν+1) r_f = 2 k_f`. -/
theorem FerrersGreen.boundary_neg {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝[>] 0))
    (hx : ∀ᶠ x : ℝ in l, (x:ℂ) = -1 + 2*τ x) {f g g1 f1 : ℝ → ℂ} {ν lam kf kg cf cg rf rg : ℂ}
    (hf : (fun x => f x + kf * Real.log (τ x) - cf) =O[l] (fun x => τ x * Real.log (τ x)))
    (hg : (fun x => g x + kg * Real.log (τ x) - cg) =O[l] (fun x => τ x * Real.log (τ x)))
    (hg1 : (fun x => g1 x - kg * Real.log (τ x) - (-cg + rg)) =O[l]
      (fun x => τ x * Real.log (τ x)))
    (hf1 : (fun x => f1 x - kf * Real.log (τ x) - (-cf + rf)) =O[l]
      (fun x => τ x * Real.log (τ x)))
    (hrg : (lam+1)*rg = 2*kg) (hrf : (ν+1)*rf = 2*kf) :
    Tendsto (fun x : ℝ => (lam+1)*f x*(x*g x - g1 x) - (ν+1)*g x*(x*f x - f1 x)) l
      (𝓝 (2*(kf*cg - kg*cf))) := by
  obtain ⟨cT, cTU, cTUU, -, -⟩ := FerrersGreen.basic_limits hτ
  obtain ⟨c1, d1⟩ := FerrersGreen.error_limits hτ hf
  obtain ⟨c2, d2⟩ := FerrersGreen.error_limits hτ hg
  obtain ⟨c3, d3⟩ := FerrersGreen.error_limits hτ hg1
  obtain ⟨c4, d4⟩ := FerrersGreen.error_limits hτ hf1
  set U : ℝ → ℂ := fun x => ((Real.log (τ x) : ℝ) : ℂ) with hU
  set V : ℝ → Fin 11 → ℂ := fun x => ![(τ x : ℂ), (τ x : ℂ) * U x, (τ x : ℂ) * U x * U x,
    f x + kf * U x - cf, g x + kg * U x - cg, g1 x - kg * U x - (-cg + rg),
    f1 x - kf * U x - (-cf + rf), U x * (f x + kf * U x - cf), U x * (g x + kg * U x - cg),
    U x * (g1 x - kg * U x - (-cg + rg)), U x * (f1 x - kf * U x - (-cf + rf))] with hV
  have cV : Tendsto V l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact cT
    · exact cTU
    · exact cTUU
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact d1
    · exact d2
    · exact d3
    · exact d4
  have cR := ((FerrersGreen.continuous_boundaryRemainder kf kg cf cg rf rg ν lam).tendsto 0).comp cV
  have hR0 : FerrersGreen.boundaryRemainder kf kg cf cg rf rg ν lam 0 = 0 := by
      simp [FerrersGreen.boundaryRemainder]
  rw [hR0] at cR
  have key := (tendsto_const_nhds (x := 2*(kf*cg - kg*cf))).add cR
  rw [add_zero] at key
  refine key.congr' ?_
  filter_upwards [hx] with x hx
  simp only [Function.comp_apply, hV, FerrersGreen.boundaryRemainder, Matrix.cons_val, hU]
  rw [hx]
  linear_combination (cf - kf*U x) * hrg - (cg - kg*U x) * hrf

/-- Limit of the Green boundary form at an endpoint `x = 1 - 2τ`, `τ → 0⁺`, for expansions with
`k_{f₁} = k_f`, `c_{f₁} = c_f + r_f`, `(ν+1) r_f = -2 k_f`. -/
theorem FerrersGreen.boundary_pos {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝[>] 0))
    (hx : ∀ᶠ x : ℝ in l, (x:ℂ) = 1 - 2*τ x) {f g g1 f1 : ℝ → ℂ} {ν lam kf kg cf cg rf rg : ℂ}
    (hf : (fun x => f x + kf * Real.log (τ x) - cf) =O[l] (fun x => τ x * Real.log (τ x)))
    (hg : (fun x => g x + kg * Real.log (τ x) - cg) =O[l] (fun x => τ x * Real.log (τ x)))
    (hg1 : (fun x => g1 x + kg * Real.log (τ x) - (cg + rg)) =O[l]
      (fun x => τ x * Real.log (τ x)))
    (hf1 : (fun x => f1 x + kf * Real.log (τ x) - (cf + rf)) =O[l]
      (fun x => τ x * Real.log (τ x)))
    (hrg : (lam+1)*rg = -2*kg) (hrf : (ν+1)*rf = -2*kf) :
    Tendsto (fun x : ℝ => (lam+1)*f x*(x*g x - g1 x) - (ν+1)*g x*(x*f x - f1 x)) l
      (𝓝 (2*(kg*cf - kf*cg))) := by
  obtain ⟨cT, cTU, cTUU, -, -⟩ := FerrersGreen.basic_limits hτ
  obtain ⟨c1, d1⟩ := FerrersGreen.error_limits hτ hf
  obtain ⟨c2, d2⟩ := FerrersGreen.error_limits hτ hg
  obtain ⟨c3, d3⟩ := FerrersGreen.error_limits hτ hg1
  obtain ⟨c4, d4⟩ := FerrersGreen.error_limits hτ hf1
  set U : ℝ → ℂ := fun x => ((Real.log (τ x) : ℝ) : ℂ) with hU
  set V : ℝ → Fin 11 → ℂ := fun x => ![(τ x : ℂ), (τ x : ℂ) * U x, (τ x : ℂ) * U x * U x,
    f x + kf * U x - cf, g x + kg * U x - cg, g1 x + kg * U x - (cg + rg),
    f1 x + kf * U x - (cf + rf), U x * (f x + kf * U x - cf), U x * (g x + kg * U x - cg),
    U x * (g1 x + kg * U x - (cg + rg)), U x * (f1 x + kf * U x - (cf + rf))] with hV
  have cV : Tendsto V l (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact cT
    · exact cTU
    · exact cTUU
    · exact c1
    · exact c2
    · exact c3
    · exact c4
    · exact d1
    · exact d2
    · exact d3
    · exact d4
  have cR := ((FerrersGreen.continuous_boundaryRemainderPos kf kg cf cg rf rg ν
      lam).tendsto 0).comp cV
  have hR0 : FerrersGreen.boundaryRemainderPos kf kg cf cg rf rg ν lam 0 = 0 := by
      simp [FerrersGreen.boundaryRemainderPos]
  rw [hR0] at cR
  have key := (tendsto_const_nhds (x := 2*(kg*cf - kf*cg))).add cR
  rw [add_zero] at key
  refine key.congr' ?_
  filter_upwards [hx] with x hx
  simp only [Function.comp_apply, hV, FerrersGreen.boundaryRemainderPos, Matrix.cons_val, hU]
  rw [hx]
  linear_combination (cf - kf*U x) * hrg - (cg - kg*U x) * hrf

/-- `𝖰_ν(-x) = -cos(νπ) 𝖰_ν(x) - (π/2) sin(νπ) 𝖯_ν(x)` (DLMF 14.9.10 solved for `𝖰_ν(-x)`), valid
for every regular `ν`, integers included. -/
theorem FerrersGreen.ferrersQ_neg {ν : ℂ} (h : LegendreQRegular ν 0) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersQ ν 0 (-x) = -cos (ν*π)*ferrersQ ν 0 x - π/2*sin (ν*π)*ferrersP ν 0 x := by
  have pyth := sin_sq_add_cos_sq (ν*π/2)
  rw [ferrersQ_even_odd, ferrersQ_even_odd, ferrersP_regular h hx, ferrersEven_neg, ferrersOdd_neg,
    sin_mul_pi_eq_two_mul_sin_mul_cos_half, cos_mul_pi_eq_two_mul_cos_half_sq_sub_one]
  simp only [add_zero, sub_zero, cpow_zero, one_mul]
  linear_combination (π:ℂ) * (Gamma ((ν+2)/2) * (Gamma ((ν+1)/2))⁻¹) * cos (ν*π/2) *
    ferrersOdd ν 0 x * pyth

/-- Any solution `f` of the Ferrers (Legendre, `μ = 0`) equation on `(-1,1)` is continuous on
`(-1,1)`. -/
theorem FerrersGreen.continuousOn_of_solution {α : ℂ} {f : ℝ → ℂ} (hf : IsFerrersSolution α 0 f) :
    ContinuousOn f (Ioo (-1) 1) :=
  fun y hy => (hf y hy).1.continuousAt.continuousWithinAt

/-- The map `x ↦ (1-x)/2` sends `x → 1⁻` to `τ → 0⁺`. -/
theorem FerrersGreen.tendsto_half_right :
    Tendsto (fun x : ℝ => (1-x)/2) (𝓝[<] (1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => (1-x)/2) (𝓝 1) (𝓝 ((1-1)/2)) :=
      (tendsto_const_nhds.sub tendsto_id).div_const 2
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
    simp only [mem_Ioi]; linarith

/-- `(1-x) ln(1-x) = O(τ ln τ)` with `τ = (1-x)/2`, as `x → 1⁻`. -/
theorem FerrersGreen.one_sub_log_isBigO :
    (fun x : ℝ => (1-x)*Real.log (1-x)) =O[𝓝[<] (1:ℝ)] (fun x => (1-x)/2 * Real.log ((1-x)/2)) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  have ht0 : 0 < (1-x)/2 := by linarith [hx.2]
  have ht1 : (1-x)/2 ≤ 1/2 := by linarith [hx.1]
  have hl2 : Real.log 2 ≤ |Real.log ((1-x)/2)| := by
    rw [abs_of_nonpos (Real.log_nonpos ht0.le (by linarith)), ← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [le_inv_comm₀ (by norm_num) ht0]; linarith)
  have hL : (1-x)*Real.log (1-x) = 2*((1-x)/2)*(Real.log 2 + Real.log ((1-x)/2)) := by
    rw [← Real.log_mul (by norm_num) ht0.ne']; ring_nf
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hL, abs_mul, abs_mul, abs_mul, abs_of_pos ht0, abs_two]
  have h2 : |Real.log 2 + Real.log ((1-x)/2)| ≤ 2 * |Real.log ((1-x)/2)| := by
    calc _ ≤ |Real.log 2| + |Real.log ((1-x)/2)| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos (Real.log_pos (by norm_num))]; linarith
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2*((1-x)/2))
  linarith

/-- DLMF 14.8.3 in the variable `τ = (1-x)/2`: `𝖰_α + ½ ln τ - (-γ - ψ(α+1)) = O(τ ln τ)`. -/
theorem FerrersGreen.ferrersQ_pos_isBigO {α : ℂ} (h : LegendreQRegular α 0) :
    (fun x : ℝ => ferrersQ α 0 x + (1/2:ℂ) * Real.log ((1-x)/2) -
      (-Real.eulerMascheroniConstant - digamma (α+1))) =O[𝓝[<] (1:ℝ)]
      (fun x => (1-x)/2 * Real.log ((1-x)/2)) := by
  refine ((BoundaryAsymptotics.ferrersQ_log_isBigO h).trans
      FerrersGreen.one_sub_log_isBigO).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
  have h1 : (0:ℝ) < 1 - x := by linarith [hx.2]
  have hl : log (2/(1-x):ℂ) = -(Real.log ((1-x)/2) : ℂ) := by
    rw [show (2/(1-x):ℂ) = ((2/(1-x):ℝ):ℂ) by push_cast; rfl, ← ofReal_log (by positivity),
      show 2/(1-x) = ((1-x)/2)⁻¹ by field_simp, Real.log_inv]
    push_cast; ring
  rw [hl]; ring

/-- Negation sends `x → -1⁺` to `x → 1⁻`. -/
theorem FerrersGreen.tendsto_neg_left : Tendsto (fun x : ℝ => -x) (𝓝[>] (-1:ℝ)) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => -x) (𝓝 (-1)) (𝓝 (-(-1))) := tendsto_id.neg
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x)
    simp only [mem_Iio]; linarith

/-- `𝖯_α - 1 = O(τ ln τ)` with `τ = (1-x)/2`, as `x → 1⁻`. -/
theorem FerrersGreen.ferrersP_pos_isBigO (α : ℂ) :
    (fun x : ℝ => ferrersP α 0 x + (0:ℂ) * Real.log ((1-x)/2) - 1) =O[𝓝[<] (1:ℝ)]
      (fun x => (1-x)/2 * Real.log ((1-x)/2)) := by
  have hfun : ferrersP α 0 = fun y : ℝ =>
      regularizedGaussHypergeometric (α+1) (-α) 1 ((1-(y:ℂ))/2) :=
    funext (FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric α)
  have hw := OrthogonalityIntegrals.half_mem_cutPlane (show (-1:ℝ) < 1 by norm_num)
  have hd : DifferentiableAt ℝ (ferrersP α 0) 1 := by
    rw [hfun]
    exact ((differentiableAt_regularizedGaussHypergeometric _ _ _ hw).restrictScalars ℝ).comp (1:ℝ)
      (by fun_prop)
  have h1 := hd.isBigO_sub.mono (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  rw [FerrersGreen.ferrersP_one] at h1
  have h2 : (fun x : ℝ => x - 1) =O[𝓝[<] (1:ℝ)] (fun x : ℝ => (((1-x)/2 : ℝ) : ℂ)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_two, abs_sub_comm]
    linarith [abs_nonneg (1-x)]
  have h3 := BoundaryAsymptotics.isBigO_self_mul_log.comp_tendsto FerrersGreen.tendsto_half_right
  refine (h1.trans (h2.trans h3)).congr_left fun x => ?_
  ring

/-- `𝖰_α` at `-1`: `𝖰_α - ½cos(απ) ln τ - c = O(τ ln τ)`, `τ = (1+x)/2`, with
`c = cos(απ)(γ + ψ(α+1)) - (π/2) sin(απ)`. -/
theorem FerrersGreen.ferrersQ_neg_isBigO {α : ℂ} (h : LegendreQRegular α 0) :
    (fun x : ℝ => ferrersQ α 0 x + (-(1/2)*cos (α*π)) * Real.log ((1+x)/2) -
      (-cos (α*π)*(-Real.eulerMascheroniConstant - digamma (α+1)) - π/2*sin (α*π))) =O[𝓝[>] (-1:ℝ)]
      (fun x => (1+x)/2 * Real.log ((1+x)/2)) := by
  have hQ := (FerrersGreen.ferrersQ_pos_isBigO h).comp_tendsto FerrersGreen.tendsto_neg_left
  have hP := (FerrersGreen.ferrersP_pos_isBigO α).comp_tendsto FerrersGreen.tendsto_neg_left
  have hc := (hQ.const_mul_left (-cos (α*π))).add (hP.const_mul_left (-(π/2*sin (α*π))))
  have hr : (fun x : ℝ => (1-(-x))/2 * Real.log ((1-(-x))/2)) =
      (fun x : ℝ => (1+x)/2 * Real.log ((1+x)/2)) := by
    funext x; ring_nf
  simp only [Function.comp_def] at hc
  rw [hr] at hc
  refine hc.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have hx' : -x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hq := FerrersGreen.ferrersQ_neg h hx'
  rw [neg_neg] at hq
  rw [hq, show (1-(-x))/2 = (1+x)/2 by ring]
  ring

/-- `τ ln τ = O((1-x²)^{-1/4})` along any filter on which `τ → 0⁺`. -/
theorem FerrersGreen.mul_log_isBigO_weight {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝[>] 0))
    (h1 : (fun _ : ℝ => (1:ℝ)) =O[l] FerrersGreen.weight) :
    (fun x => τ x * Real.log (τ x)) =O[l] FerrersGreen.weight :=
  (((FerrersGreen.basic_limits hτ).2.2.2.1).isBigO_one ℝ).trans h1

/-- `𝖰_α = O((1-x²)^{-1/4})` at `1`. -/
theorem FerrersGreen.ferrersQ_isBigO_right {α : ℂ} (h : LegendreQRegular α 0) :
    ferrersQ α 0 =O[𝓝[<] (1:ℝ)] FerrersGreen.weight := by
  have h1 := (FerrersGreen.ferrersQ_pos_isBigO h).trans
    (FerrersGreen.mul_log_isBigO_weight FerrersGreen.tendsto_half_right
        FerrersGreen.one_isBigO_right)
  have h2 := (isBigO_ofReal_left.mpr FerrersGreen.log_isBigO_right).const_mul_left (1/2:ℂ)
  have h3 := (isBigO_const_one ℝ (-Real.eulerMascheroniConstant - digamma (α+1) : ℂ)
    (𝓝[<] (1:ℝ))).trans FerrersGreen.one_isBigO_right
  exact ((h1.sub h2).add h3).congr_left fun _ => by ring

/-- `𝖰_α = O((1-x²)^{-1/4})` at `-1`. -/
theorem FerrersGreen.ferrersQ_isBigO_left {α : ℂ} (h : LegendreQRegular α 0) :
    ferrersQ α 0 =O[𝓝[>] (-1:ℝ)] FerrersGreen.weight := by
  have h1 := (FerrersGreen.ferrersQ_neg_isBigO h).trans FerrersGreen.mul_log_isBigO_left
  have h2 := (isBigO_ofReal_left.mpr FerrersGreen.log_isBigO_left).const_mul_left (-(1/2)*cos (α*π))
  have h3 := (isBigO_const_one ℝ (-cos (α*π)*(-Real.eulerMascheroniConstant - digamma (α+1)) -
    π/2*sin (α*π) : ℂ) (𝓝[>] (-1:ℝ))).trans FerrersGreen.one_isBigO_left
  exact ((h1.sub h2).add h3).congr_left fun _ => by ring

/-- Constant term of `𝖰_α` at `+1` (in the variable `τ = (1-x)/2`). -/
@[expose]
def FerrersGreen.constPos (α : ℂ) : ℂ := -Real.eulerMascheroniConstant - digamma (α+1)

/-- The defining equation of `constPos`. -/
theorem FerrersGreen.constPos_def (α : ℂ) :
    constPos α = -Real.eulerMascheroniConstant - digamma (α+1) := rfl

/-- Constant term of `𝖰_α` at `-1` (in the variable `τ = (1+x)/2`). -/
@[expose]
def FerrersGreen.constNeg (α : ℂ) : ℂ := -cos (α*π)*FerrersGreen.constPos α - π/2*sin (α*π)

/-- The defining equation of `constNeg`. -/
theorem FerrersGreen.constNeg_def (α : ℂ) :
    constNeg α = -cos (α*π)*FerrersGreen.constPos α - π/2*sin (α*π) := rfl

/-- If `LegendreQRegular α 0` (that is, `α ≠ -1, -2, …`), then also `LegendreQRegular (α+1) 0`. -/
theorem FerrersGreen.regular_succ {α : ℂ} (h : LegendreQRegular α 0) : LegendreQRegular (α+1) 0 :=
  fun n hn => h (n+1) (by push_cast; linear_combination hn)

/-- If `LegendreQRegular α 0`, then `α + 1 ≠ 0`. -/
theorem FerrersGreen.regular_ne {α : ℂ} (h : LegendreQRegular α 0) : α + 1 ≠ 0 :=
  fun h' => h 0 (by push_cast; linear_combination h')

/-- For `LegendreQRegular α 0`, the constant terms at `+1` satisfy
`(α+1)(FerrersGreen.constPos (α+1) - FerrersGreen.constPos α) = -1` (from
`ψ(α+2) = ψ(α+1) + 1/(α+1)`). -/
theorem FerrersGreen.constPos_succ {α : ℂ} (h : LegendreQRegular α 0) :
    (α+1)*(FerrersGreen.constPos (α+1) - FerrersGreen.constPos α) = -1 := by
  unfold FerrersGreen.constPos
  rw [Complex.digamma_apply_add_one (α+1) (DegreeDerivative.add_one_ne_neg_nat h)]
  have := FerrersGreen.regular_ne h
  field_simp; ring

/-- For `LegendreQRegular α 0`, the constant terms at `-1` satisfy
`(α+1)(FerrersGreen.constNeg (α+1) + FerrersGreen.constNeg α) = -cos(απ)`. -/
theorem FerrersGreen.constNeg_succ {α : ℂ} (h : LegendreQRegular α 0) :
    (α+1)*(FerrersGreen.constNeg (α+1) + FerrersGreen.constNeg α) = -cos (α*π) := by
  have hc := FerrersGreen.constPos_succ h
  unfold FerrersGreen.constNeg
  rw [show (α+1)*π = α*π + π by ring, cos_add_pi, sin_add_pi]
  linear_combination cos (α*π) * hc

/-- Green's identity on `[-1,1]` for two order-zero solutions obeying the recurrence 14.10.4, in
terms of the limits of the boundary form at `±1`. -/
theorem FerrersGreen.integral_green {f g f1 g1 : ℝ → ℂ} {ν lam Bm Bp : ℂ}
    (hf : IsFerrersSolution ν 0 f) (hg : IsFerrersSolution lam 0 g)
    (hrf : ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*deriv f x = (ν+1)*(x*f x - f1 x))
    (hrg : ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*deriv g x = (lam+1)*(x*g x - g1 x))
    (hint : IntervalIntegrable (fun x => f x * g x) volume (-1) 1)
    (hm : Tendsto (fun x : ℝ => (lam+1)*f x*(x*g x - g1 x) - (ν+1)*g x*(x*f x - f1 x))
      (𝓝[>] (-1)) (𝓝 Bm))
    (hp : Tendsto (fun x : ℝ => (lam+1)*f x*(x*g x - g1 x) - (ν+1)*g x*(x*f x - f1 x))
      (𝓝[<] 1) (𝓝 Bp))
    (hc : ν*(ν+1) - lam*(lam+1) ≠ 0) :
    (∫ x : ℝ in -1..1, f x * g x) = (Bp - Bm) / (ν*(ν+1) - lam*(lam+1)) := by
  set F : ℝ → ℂ := fun y => (1-(y:ℂ)^2)*(f y*deriv g y - g y*deriv f y) with hF
  have hd : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt F ((ν*(ν+1) - lam*(lam+1)) * (f y * g y)) y :=
    fun y hy => FerrersGreen.green hf hg hy
  have hint' := hint.const_mul (ν*(ν+1) - lam*(lam+1))
  have hB : ∀ y ∈ Ioo (-1:ℝ) 1,
      (lam+1)*f y*(y*g y - g1 y) - (ν+1)*g y*(y*f y - f1 y) = F y := by
    intro y hy
    simp only [hF]
    linear_combination -(f y * hrg y hy) + g y * hrf y hy
  have ha := hm.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with y hy using hB y hy)
  have hb := hp.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with y hy using hB y hy)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num) hd hint' ha hb
  rw [intervalIntegral.integral_const_mul] at hI
  rw [eq_div_iff hc, ← hI]; ring

/-- The identity `x = -1 + 2·((1+x)/2)` (as complex numbers), stated eventually as `x → -1⁺`. -/
theorem FerrersGreen.eventually_ofReal_eq_neg : ∀ᶠ x : ℝ in 𝓝[>] (-1:ℝ), (x:ℂ) = -1 +
    2*(((1+x)/2 : ℝ) : ℂ) :=
  Eventually.of_forall fun x => by push_cast; ring

/-- The identity `x = 1 - 2·((1-x)/2)` (as complex numbers), stated eventually as `x → 1⁻`. -/
theorem FerrersGreen.eventually_ofReal_eq_pos : ∀ᶠ x : ℝ in 𝓝[<] (1:ℝ), (x:ℂ) = 1 -
    2*(((1-x)/2 : ℝ) : ℂ) :=
  Eventually.of_forall fun x => by push_cast; ring

/-- Expansion of `𝖰_{α+1}` at `-1` in the shape required by `FerrersGreen.boundary_neg`. -/
theorem FerrersGreen.ferrersQ_neg_isBigO_succ {α : ℂ} (h : LegendreQRegular α 0) :
    (fun x : ℝ => ferrersQ (α+1) 0 x - (-(1/2)*cos (α*π)) * Real.log ((1+x)/2) -
      (-FerrersGreen.constNeg α + (FerrersGreen.constNeg (α+1) + FerrersGreen.constNeg α)))
          =O[𝓝[>] (-1:ℝ)]
      (fun x => (1+x)/2 * Real.log ((1+x)/2)) := by
  refine (FerrersGreen.ferrersQ_neg_isBigO (FerrersGreen.regular_succ h)).congr_left fun x => ?_
  unfold FerrersGreen.constNeg FerrersGreen.constPos
  rw [show (α+1)*π = α*π + π by ring, cos_add_pi, sin_add_pi]
  ring

/-- Expansion of `𝖰_{α+1}` at `+1` in the shape required by `FerrersGreen.boundary_pos`. -/
theorem FerrersGreen.ferrersQ_pos_isBigO_succ {α : ℂ} (h : LegendreQRegular α 0) :
    (fun x : ℝ => ferrersQ (α+1) 0 x + (1/2:ℂ) * Real.log ((1-x)/2) -
      (FerrersGreen.constPos α +
          (FerrersGreen.constPos (α+1) - FerrersGreen.constPos α))) =O[𝓝[<] (1:ℝ)]
      (fun x => (1-x)/2 * Real.log ((1-x)/2)) := by
  refine (FerrersGreen.ferrersQ_pos_isBigO (FerrersGreen.regular_succ h)).congr_left fun x => ?_
  unfold FerrersGreen.constPos; ring

/-- For `LegendreQRegular α 0` and `x ∈ (-1,1)`, `(1-x²) 𝖰_α'(x) = (α+1)(x 𝖰_α(x) - 𝖰_{α+1}(x))` (`μ
= 0` case of DLMF 14.10.5). -/
theorem FerrersGreen.ferrersQ_recurrence {α : ℂ} (h : LegendreQRegular α 0) :
    ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*deriv (ferrersQ α 0) x =
      (α+1)*(x*ferrersQ α 0 x - ferrersQ (α+1) 0 x) := fun x hx => by
  rw [deriv_ferrersQ_recurrence_degree_add_one α 0 h hx]; ring

/-- For `x ∈ (-1,1)`, `(1-x²) 𝖯_α'(x) = (α+1)(x 𝖯_α(x) - 𝖯_{α+1}(x))` (`μ = 0` case of DLMF
14.10.5). -/
theorem FerrersGreen.ferrersP_recurrence (α : ℂ) :
    ∀ x ∈ Ioo (-1:ℝ) 1, (1-(x:ℂ)^2)*deriv (ferrersP α 0) x =
      (α+1)*(x*ferrersP α 0 x - ferrersP (α+1) 0 x) := fun x hx => by
  rw [deriv_ferrersP_recurrence_degree_add_one α 0 hx]; ring

/-- For `ν`, `λ` with `LegendreQRegular ν 0` and `LegendreQRegular λ 0`, the product `𝖰_ν(x) 𝖰_λ(x)`
is interval integrable on `[-1,1]`. -/
theorem FerrersGreen.intervalIntegrable_QQ {ν lam : ℂ} (hν : LegendreQRegular ν 0)
    (hlam : LegendreQRegular lam 0) :
    IntervalIntegrable (fun x => ferrersQ ν 0 x * ferrersQ lam 0 x) volume (-1) 1 := by
  have c1 := FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution ν 0)
  have c2 := FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution lam 0)
  obtain ⟨M, hM⟩ := FerrersGreen.bound c1 (FerrersGreen.ferrersQ_isBigO_left hν)
      (FerrersGreen.ferrersQ_isBigO_right hν)
  obtain ⟨N, hN⟩ := FerrersGreen.bound c2 (FerrersGreen.ferrersQ_isBigO_left hlam)
    (FerrersGreen.ferrersQ_isBigO_right hlam)
  exact FerrersGreen.intervalIntegrable_mul c1 c2 hM hN

/-- For any `ν` and `λ` with `LegendreQRegular λ 0`, the product `𝖯_ν(x) 𝖰_λ(x)` is interval
integrable on `[-1,1]`. -/
theorem FerrersGreen.intervalIntegrable_ferrersP_mul_ferrersQ {lam : ℂ} (ν : ℂ)
    (hlam : LegendreQRegular lam 0) :
    IntervalIntegrable (fun x => ferrersP ν 0 x * ferrersQ lam 0 x) volume (-1) 1 := by
  have c2 := FerrersGreen.continuousOn_of_solution (ferrersQ_isFerrersSolution lam 0)
  obtain ⟨M, hM⟩ := FerrersGreen.bound (FerrersGreen.continuousOn_ferrersP ν)
      (FerrersGreen.ferrersP_isBigO_left ν)
    (FerrersGreen.ferrersP_isBigO_right ν)
  obtain ⟨N, hN⟩ := FerrersGreen.bound c2 (FerrersGreen.ferrersQ_isBigO_left hlam)
    (FerrersGreen.ferrersQ_isBigO_right hlam)
  exact FerrersGreen.intervalIntegrable_mul (FerrersGreen.continuousOn_ferrersP ν) c2 hM hN

/-- The Green integral of `𝖰_ν 𝖰_λ`. -/
theorem FerrersGreen.integral_QQ {ν lam : ℂ} (hν : LegendreQRegular ν 0)
    (hlam : LegendreQRegular lam 0)
    (hc : ν*(ν+1) - lam*(lam+1) ≠ 0) :
    (∫ x : ℝ in -1..1, ferrersQ ν 0 x * ferrersQ lam 0 x) =
      (2*((1/2)*FerrersGreen.constPos ν - (1/2)*FerrersGreen.constPos lam) -
        2*((-(1/2)*cos (ν*π))*FerrersGreen.constNeg lam -
            (-(1/2)*cos (lam*π))*FerrersGreen.constNeg ν)) /
        (ν*(ν+1) - lam*(lam+1)) := by
  refine FerrersGreen.integral_green (ferrersQ_isFerrersSolution ν 0)
    (ferrersQ_isFerrersSolution lam 0) (FerrersGreen.ferrersQ_recurrence hν)
        (FerrersGreen.ferrersQ_recurrence hlam)
    (FerrersGreen.intervalIntegrable_QQ hν hlam) ?_ ?_ hc
  · refine FerrersGreen.boundary_neg FerrersGreen.tendsto_half FerrersGreen.eventually_ofReal_eq_neg
        (FerrersGreen.ferrersQ_neg_isBigO hν)
      (FerrersGreen.ferrersQ_neg_isBigO hlam) (FerrersGreen.ferrersQ_neg_isBigO_succ hlam)
      (FerrersGreen.ferrersQ_neg_isBigO_succ hν) ?_ ?_
    · rw [FerrersGreen.constNeg_succ hlam]; ring
    · rw [FerrersGreen.constNeg_succ hν]; ring
  · refine FerrersGreen.boundary_pos FerrersGreen.tendsto_half_right
        FerrersGreen.eventually_ofReal_eq_pos (FerrersGreen.ferrersQ_pos_isBigO hν)
      (FerrersGreen.ferrersQ_pos_isBigO hlam) (FerrersGreen.ferrersQ_pos_isBigO_succ hlam)
      (FerrersGreen.ferrersQ_pos_isBigO_succ hν) ?_ ?_
    · rw [FerrersGreen.constPos_succ hlam]; ring
    · rw [FerrersGreen.constPos_succ hν]; ring

/-- Expansion of `𝖯_{α+1}` at `-1` in the shape required by `FerrersGreen.boundary_neg`. -/
theorem FerrersGreen.ferrersP_neg_one_isBigO_succ (α : ℂ) :
    (fun x : ℝ => ferrersP (α+1) 0 x - FerrersGreen.logCoeff α * Real.log ((1+x)/2) -
      (-FerrersGreen.constTerm α +
          (BoundaryAsymptotics.zeroBalancedConstDeriv (α+1+1) (-(α+1)) +
          BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α)))) =O[𝓝[>] (-1:ℝ)]
      (fun x => (1+x)/2 * Real.log ((1+x)/2)) := by
  refine (FerrersGreen.ferrersP_neg_one_isBigO (α+1)).congr_left fun x => ?_
  have hK := FerrersGreen.logCoeff_succ α
  unfold FerrersGreen.constTerm FerrersGreen.logCoeff
  rw [hK]; ring

/-- Expansion of `𝖯_{α+1}` at `+1` in the shape required by `FerrersGreen.boundary_pos`. -/
theorem FerrersGreen.ferrersP_pos_isBigO_succ (α : ℂ) :
    (fun x : ℝ => ferrersP (α+1) 0 x + (0:ℂ) * Real.log ((1-x)/2) - (1 + 0)) =O[𝓝[<] (1:ℝ)]
      (fun x => (1-x)/2 * Real.log ((1-x)/2)) :=
  (FerrersGreen.ferrersP_pos_isBigO (α+1)).congr_left fun x => by ring

/-- The Green integral of `𝖯_ν 𝖰_λ`. -/
theorem FerrersGreen.integral_ferrersP_mul_ferrersQ {ν lam : ℂ} (hlam : LegendreQRegular lam 0)
    (hc : ν*(ν+1) - lam*(lam+1) ≠ 0) :
    (∫ x : ℝ in -1..1, ferrersP ν 0 x * ferrersQ lam 0 x) =
      (2*((1/2)*1 - 0*FerrersGreen.constPos lam) -
        2*(FerrersGreen.logCoeff ν * FerrersGreen.constNeg lam - (-(1/2)*cos (lam*π)) *
            FerrersGreen.constTerm ν)) /
        (ν*(ν+1) - lam*(lam+1)) := by
  refine FerrersGreen.integral_green (ferrersP_isFerrersSolution ν 0)
    (ferrersQ_isFerrersSolution lam 0) (FerrersGreen.ferrersP_recurrence ν)
        (FerrersGreen.ferrersQ_recurrence hlam)
    (FerrersGreen.intervalIntegrable_ferrersP_mul_ferrersQ ν hlam) ?_ ?_ hc
  · refine FerrersGreen.boundary_neg FerrersGreen.tendsto_half FerrersGreen.eventually_ofReal_eq_neg
        (FerrersGreen.ferrersP_neg_one_isBigO ν)
      (FerrersGreen.ferrersQ_neg_isBigO hlam) (FerrersGreen.ferrersQ_neg_isBigO_succ hlam)
      (FerrersGreen.ferrersP_neg_one_isBigO_succ ν) ?_ (FerrersGreen.logCoeffDeriv_succ ν)
    rw [FerrersGreen.constNeg_succ hlam]; ring
  · refine FerrersGreen.boundary_pos FerrersGreen.tendsto_half_right
        FerrersGreen.eventually_ofReal_eq_pos (FerrersGreen.ferrersP_pos_isBigO ν)
      (FerrersGreen.ferrersQ_pos_isBigO hlam) (FerrersGreen.ferrersQ_pos_isBigO_succ hlam)
      (FerrersGreen.ferrersP_pos_isBigO_succ ν) ?_ ?_
    · rw [FerrersGreen.constPos_succ hlam]; ring
    · ring

/-- If `0 < re α`, then `LegendreQRegular α 0`. -/
theorem FerrersGreen.regular_of_re_pos {α : ℂ} (h : 0 < α.re) : LegendreQRegular α 0 := by
  intro n hn
  have := congrArg Complex.re hn
  simp at this
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

/-- The Green integral of `𝖯_ν 𝖯_λ` on `[-1,1]` in terms of the boundary constants, for all `ν, λ`
with `(ν-λ)(ν+λ+1) ≠ 0`. -/
theorem FerrersGreen.integral_PP (ν lam : ℂ) (h : (ν*(ν+1) - lam*(lam+1)) ≠ 0) :
    (∫ x : ℝ in -1..1, ferrersP ν 0 x*ferrersP lam 0 x) =
      -(2*(FerrersGreen.logCoeff ν * FerrersGreen.constTerm lam - FerrersGreen.logCoeff lam *
          FerrersGreen.constTerm ν)) / (ν*(ν+1) - lam*(lam+1)) := by
  rw [FerrersGreen.integral_green (ferrersP_isFerrersSolution ν 0)
    (ferrersP_isFerrersSolution lam 0) (FerrersGreen.ferrersP_recurrence ν)
        (FerrersGreen.ferrersP_recurrence lam)
    (FerrersGreen.intervalIntegrable_PP ν lam)
    (FerrersGreen.boundary_neg FerrersGreen.tendsto_half FerrersGreen.eventually_ofReal_eq_neg
        (FerrersGreen.ferrersP_neg_one_isBigO ν)
      (FerrersGreen.ferrersP_neg_one_isBigO lam) (FerrersGreen.ferrersP_neg_one_isBigO_succ lam)
      (FerrersGreen.ferrersP_neg_one_isBigO_succ ν) (FerrersGreen.logCoeffDeriv_succ lam)
          (FerrersGreen.logCoeffDeriv_succ ν))
    (FerrersGreen.boundary_pos FerrersGreen.tendsto_half_right FerrersGreen.eventually_ofReal_eq_pos
        (FerrersGreen.ferrersP_pos_isBigO ν)
      (FerrersGreen.ferrersP_pos_isBigO lam) (FerrersGreen.ferrersP_pos_isBigO_succ lam)
      (FerrersGreen.ferrersP_pos_isBigO_succ ν) (by ring) (by ring)) h]
  unfold FerrersGreen.constTerm FerrersGreen.logCoeff
  ring

/-- Closed form of the boundary constant `K_ν C_λ - K_λ C_ν`. -/
theorem FerrersGreen.boundary_const {ν lam : ℂ} (hν : LegendreQRegular ν 0)
    (hlam : LegendreQRegular lam 0) :
    (π:ℂ)^2 * (FerrersGreen.logCoeff ν * FerrersGreen.constTerm lam - FerrersGreen.logCoeff lam *
        FerrersGreen.constTerm ν) =
      π*sin ((lam-ν)*π) + 2*sin (ν*π)*sin (lam*π)*(digamma (ν+1)-digamma (lam+1)) := by
  have hr : ∀ {α : ℂ}, LegendreQRegular α 0 → ∀ m : ℕ, α+1 ≠ -(m:ℂ) := by
    intro α hα m hm
    exact hα m (by linear_combination hm)
  have e1 := FerrersGreen.logCoeffDeriv_eq (hr hν)
  have e2 := FerrersGreen.logCoeffDeriv_eq (hr hlam)
  have k1 := FerrersGreen.logCoeff_eq ν
  have k2 := FerrersGreen.logCoeff_eq lam
  unfold FerrersGreen.constTerm FerrersGreen.logCoeff
  rw [e1, e2]
  rw [show (lam-ν)*π = π*lam - π*ν by ring, sin_sub, mul_comm ν, mul_comm lam]
  linear_combination ((π:ℂ)*cos (π*lam) + 2*(digamma (ν+1) - digamma (lam+1))*π*
      BoundaryAsymptotics.zeroBalancedConst (lam+1) (-lam)) * k1 +
    (-(π:ℂ)*cos (π*ν) - 2*(digamma (ν+1) - digamma (lam+1))*sin (π*ν)) * k2

/-- `K'_α = cos(πα) + 2 (1/Γ)'(α+1)/Γ(-α)` for every `α`. -/
theorem FerrersGreen.logCoeffDeriv_eq_all (α : ℂ) :
    BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) = cos (π*α) +
        2*(DLMF.Gamma.recipGammaDeriv 1 (α+1) * (Gamma (-α))⁻¹) := by
  have hr := BoundaryAsymptotics.reflection_deriv (-α)
  rw [show (1:ℂ) - -α = α+1 by ring, mul_neg, cos_neg] at hr
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr' := mul_left_cancel₀ hpi hr
  unfold BoundaryAsymptotics.zeroBalancedConstDeriv
  rw [← hr']
  ring

/-- Closed form of the boundary constant for all degrees, with `S(α) = π (1/Γ)'(α+1)/Γ(-α)`
(the removable extension of `sin(πα) ψ(α+1)`). -/
theorem FerrersGreen.boundary_const_all (ν lam : ℂ) :
    (π:ℂ)^2 * (FerrersGreen.logCoeff ν * FerrersGreen.constTerm lam - FerrersGreen.logCoeff lam *
        FerrersGreen.constTerm ν) =
      π*sin ((lam-ν)*π) + 2*(sin (π*lam) *
          (π * DLMF.Gamma.recipGammaDeriv 1 (ν+1) * (Gamma (-ν))⁻¹) -
        sin (π*ν) * (π * DLMF.Gamma.recipGammaDeriv 1 (lam+1) * (Gamma (-lam))⁻¹)) := by
  have e1 := FerrersGreen.logCoeffDeriv_eq_all ν
  have e2 := FerrersGreen.logCoeffDeriv_eq_all lam
  have k1 := FerrersGreen.logCoeff_eq ν
  have k2 := FerrersGreen.logCoeff_eq lam
  unfold FerrersGreen.constTerm FerrersGreen.logCoeff
  rw [e1, e2]
  rw [show (lam-ν)*π = π*lam - π*ν by ring, sin_sub]
  linear_combination ((π:ℂ)*cos (π*lam) +
      2*π*(DLMF.Gamma.recipGammaDeriv 1 (lam+1) * (Gamma (-lam))⁻¹)) * k1 +
    (-(π:ℂ)*cos (π*ν) - 2*π*(DLMF.Gamma.recipGammaDeriv 1 (ν+1) * (Gamma (-ν))⁻¹)) * k2

end DLMF.Legendre
end
