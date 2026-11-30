/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import DLMFMathlib.Analysis.Calculus.SecondDerivative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Differential identities for logarithmic power pairs

On the principal slit plane, consider a pair consisting of `u ^ α * Y u` and
`u ^ β * B u + c * u ^ α * Y u * log u`, where the analytic factors extend to
zero and `α - β` is a natural number. `cpow_log_pair_residual` computes its
second-order differential residual and Wronskian.
`exp_log_mul_residual` gives the regularized residual for an arbitrary chosen
analytic logarithm, without fixing the principal branch.

`not_exists_cpow_log_pair_eq_const_mul` proves independence from the normalized
factor values. For a repeated exponent it requires logarithmic coefficient one.
The proofs use Mathlib's analytic composition, principal complex powers and
logarithm differentiation, and local differentiation of eventual equalities.
-/

public noncomputable section

namespace Complex
open Set Filter
open scoped Topology

/-- A chosen analytic logarithm converts a Frobenius factor to its regularized residual. -/
theorem exp_log_mul_residual {Y L : ℂ → ℂ} {U : Set ℂ} {α z P Q : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hY : AnalyticAt ℂ Y z)
    (hL : AnalyticOnNhd ℂ L U) (hexp : ∀ w ∈ U, exp (L w) = w) :
    let W := fun w => exp (α * L w) * Y w
    z ^ 2 * deriv (deriv W) z + z * P * deriv W z + Q * W z =
      exp (α * L z) * (z ^ 2 * deriv (deriv Y) z +
        z * (2 * α + P) * deriv Y z + (α * (α - 1) + α * P + Q) * Y z) := by
  intro W
  let A := fun w => exp (α * L w)
  have hAA : AnalyticOnNhd ℂ A U := fun w hw => (analyticAt_const.mul (hL w hw)).cexp
  have hne (w : ℂ) (hw : w ∈ U) : w ≠ 0 := by
    rw [← hexp w hw]
    exact exp_ne_zero _
  have hLd (w : ℂ) (hw : w ∈ U) : deriv L w = w⁻¹ := by
    have heq : (fun v => exp (L v)) =ᶠ[𝓝 w] id :=
      eventually_of_mem (hU.mem_nhds hw) hexp
    have he := heq.deriv_eq
    rw [((hL w hw).differentiableAt.hasDerivAt.cexp).deriv, deriv_id, hexp w hw] at he
    calc
      deriv L w = w⁻¹ * (w * deriv L w) := by field_simp [hne w hw]
      _ = w⁻¹ := by rw [he, mul_one]
  have hAd (w : ℂ) (hw : w ∈ U) : deriv A w = α / w * A w := by
    calc
      deriv A w = exp (α * L w) * (α * deriv L w) :=
        (((hL w hw).differentiableAt.hasDerivAt.const_mul α).cexp).deriv
      _ = α / w * A w := by rw [hLd w hw]; dsimp only [A]; ring
  have hAdd : deriv (deriv A) z = α * (α - 1) / z ^ 2 * A z := by
    have he : deriv A =ᶠ[𝓝 z] fun w => α / w * A w :=
      eventually_of_mem (hU.mem_nhds hz) hAd
    rw [he.deriv_eq]
    have hd := (((hasDerivAt_const z α).div (hasDerivAt_id z) (hne z hz)).mul
      (hAA z hz).differentiableAt.hasDerivAt)
    simp only [Pi.mul_def, Pi.div_def, id_eq] at hd
    rw [hd.deriv, hAd z hz]
    field_simp
    ring
  have hWd : deriv W z = deriv A z * Y z + A z * deriv Y z :=
    ((hAA z hz).differentiableAt.hasDerivAt.mul hY.differentiableAt.hasDerivAt).deriv
  have hWdd := iteratedDeriv_fun_mul (n := 2) (hAA z hz).contDiffAt hY.contDiffAt
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_succ, Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
    Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul] at hWdd
  rw [hWdd, hWd, hAd z hz, hAdd]
  dsimp only [W, A]
  field_simp [hne z hz]
  ring

/-- The exact differential residual and Wronskian of a logarithmic Frobenius pair
on the principal slit, without any differential-equation assumptions. -/
theorem cpow_log_pair_residual {Y B : ℂ → ℂ} {α β z₀ z c p q : ℂ} {N : ℕ}
    (hY : AnalyticAt ℂ Y (z - z₀)) (hB : AnalyticAt ℂ B (z - z₀))
    (hz : z - z₀ ∈ slitPlane) (hN : α - β = N) :
    let u := z - z₀
    let w₁ := fun t : ℂ => (t - z₀) ^ α * Y (t - z₀)
    let w₂ := fun t : ℂ => (t - z₀) ^ β * B (t - z₀) + c * w₁ t * log (t - z₀)
    deriv (deriv w₂) z + p * deriv w₂ z + q * w₂ z =
      u ^ β / u ^ 2 * (u ^ 2 * deriv (deriv B) u +
        u * (2 * β + u * p) * deriv B u + (β * (β - 1) + β * u * p + u ^ 2 * q) * B u) +
      c * (u ^ α / u ^ 2) *
        ((u ^ 2 * deriv (deriv Y) u + u * (2 * α + u * p) * deriv Y u +
          (α * (α - 1) + α * u * p + u ^ 2 * q) * Y u) * log u +
            2 * u * deriv Y u + (2 * α + u * p - 1) * Y u) ∧
    w₁ z * deriv w₂ z - deriv w₁ z * w₂ z =
      (u ^ α * u ^ β / u) * (u * (Y u * deriv B u - deriv Y u * B u) +
        (β - α) * Y u * B u + c * u ^ N * Y u ^ 2) := by
  intro u w₁ w₂
  let φ := fun t : ℂ => t - z₀
  let E := fun γ : ℂ => fun t : ℂ => (t - z₀) ^ γ
  let U := fun t => E β t * B (φ t)
  let T := fun t => w₁ t * log (φ t)
  have hune : u ≠ 0 := slitPlane_ne_zero hz
  have hφ : AnalyticAt ℂ φ z := analyticAt_id.sub analyticAt_const
  have hφd : deriv φ z = 1 := by
    simpa only [φ, id_eq, sub_zero] using ((hasDerivAt_id z).sub_const z₀).deriv
  have hφdd : deriv (deriv φ) z = 0 := by
    have he : deriv φ = fun _ => 1 := by
      funext t
      simpa only [φ, id_eq, sub_zero] using ((hasDerivAt_id t).sub_const z₀).deriv
    rw [he, deriv_const]
  have hEa (γ : ℂ) : AnalyticAt ℂ (E γ) z := hφ.cpow analyticAt_const hz
  have hEd (γ : ℂ) : deriv (E γ) z = γ / u * E γ z := by
    have hd := (((hasDerivAt_id z).sub_const z₀).cpow_const (c := γ) hz).deriv
    have he : u ^ γ = u ^ (γ - 1) * u := by
      calc
        u ^ γ = u ^ ((γ - 1) + 1) := by congr 1; ring
        _ = u ^ (γ - 1) * u ^ (1 : ℂ) := cpow_add _ _ hune
        _ = _ := by rw [cpow_one]
    simp only [id_eq] at hd
    dsimp only [E] at hd ⊢
    rw [hd]
    dsimp only [u] at he
    rw [he]
    dsimp only [u]
    field_simp [show z - z₀ ≠ 0 from hune]
  have hEdd (γ : ℂ) : deriv (deriv (E γ)) z = γ * (γ - 1) / u ^ 2 * E γ z := by
    have he : deriv (E γ) =ᶠ[𝓝 z] fun t => γ / φ t * E γ t := by
      filter_upwards [(isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hz]
        with t ht
      have htne := slitPlane_ne_zero ht
      have hd := (((hasDerivAt_id t).sub_const z₀).cpow_const (c := γ) ht).deriv
      have hp : (t - z₀) ^ γ = (t - z₀) ^ (γ - 1) * (t - z₀) := by
        calc
          (t - z₀) ^ γ = (t - z₀) ^ ((γ - 1) + 1) := by congr 1; ring
          _ = (t - z₀) ^ (γ - 1) * (t - z₀) ^ (1 : ℂ) := cpow_add _ _ htne
          _ = _ := by rw [cpow_one]
      simp only [id_eq] at hd
      dsimp only [E, φ] at hd ⊢
      rw [hd, hp]
      field_simp [show t - z₀ ≠ 0 from htne]
    rw [he.deriv_eq]
    have hd := (((hasDerivAt_const z γ).div ((hasDerivAt_id z).sub_const z₀) hune).mul
      (hEa γ).differentiableAt.hasDerivAt)
    simp only [Pi.mul_def, Pi.div_def, id_eq] at hd
    rw [hd.deriv, hEd]
    dsimp only [φ, u]
    field_simp
    ring
  have hYa : AnalyticAt ℂ (fun t => Y (φ t)) z := hY.comp (f := φ) hφ
  have hBa : AnalyticAt ℂ (fun t => B (φ t)) z := hB.comp (f := φ) hφ
  have hw₁ : AnalyticAt ℂ w₁ z := (hEa α).mul hYa
  have hUa : AnalyticAt ℂ U z := (hEa β).mul hBa
  have hLa : AnalyticAt ℂ (fun t => log (φ t)) z := hφ.clog hz
  have hTa : AnalyticAt ℂ T z := hw₁.mul hLa
  have hLd : deriv (fun t => log (φ t)) z = u⁻¹ := by
    exact ((((hasDerivAt_id z).sub_const z₀).clog hz).congr_deriv
      (by simp only [id_eq, u, one_div])).deriv
  have hLdd : deriv (deriv (fun t => log (φ t))) z = -(u ^ 2)⁻¹ := by
    have he : deriv (fun t => log (φ t)) =ᶠ[𝓝 z] fun t => (φ t)⁻¹ := by
      filter_upwards [(isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hz]
        with t ht
      exact ((((hasDerivAt_id t).sub_const z₀).clog ht).congr_deriv
        (by simp only [id_eq, φ, one_div])).deriv
    rw [he.deriv_eq]
    have hd := ((hasDerivAt_id z).sub_const z₀).inv hune
    simp only [id_eq] at hd
    exact hd.deriv.trans (by dsimp only [u]; ring)
  have hw₁d : deriv w₁ z = (α / u * E α z) * Y u + E α z * deriv Y u := by
    have hd := (hEa α).differentiableAt.hasDerivAt.mul
      (hY.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).sub_const z₀))
    simp only [Function.comp_def, mul_one, id_eq] at hd
    exact hd.deriv.trans (by rw [hEd])
  have hUd : deriv U z = (β / u * E β z) * B u + E β z * deriv B u := by
    have hd := (hEa β).differentiableAt.hasDerivAt.mul
      (hB.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).sub_const z₀))
    simp only [Function.comp_def, mul_one, id_eq] at hd
    exact hd.deriv.trans (by rw [hEd])
  have hTd : deriv T z = deriv w₁ z * log u + w₁ z * u⁻¹ := by
    have hd := hw₁.differentiableAt.hasDerivAt.mul hLa.differentiableAt.hasDerivAt
    exact hd.deriv.trans (by rw [hLd])
  have hw₂d : deriv w₂ z = deriv U z + c * deriv T z := by
    have hd := hUa.differentiableAt.hasDerivAt.add
      (hTa.differentiableAt.hasDerivAt.const_mul c)
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
      dsimp only [w₂, U, T, E, φ, Pi.add_apply]
      ring))).deriv
  have hw₁dd := deriv_deriv_smul_scomp (hEa α).contDiffAt hφ.contDiffAt hY.contDiffAt
  have hUdd := deriv_deriv_smul_scomp (hEa β).contDiffAt hφ.contDiffAt hB.contDiffAt
  have hTdd := deriv_deriv_smul_scomp hw₁.contDiffAt (analyticAt_id (𝕜 := ℂ) (z := z)).contDiffAt
    hLa.contDiffAt
  simp only [smul_eq_mul, id_eq, deriv_id', deriv_const, mul_one, one_pow, mul_zero,
    add_zero] at hTdd
  simp only [smul_eq_mul, hφd, hφdd, hEd, hEdd, mul_one, one_pow, mul_zero, add_zero]
    at hw₁dd hUdd
  have hw₂dd : deriv (deriv w₂) z = deriv (deriv U) z + c * deriv (deriv T) z := by
    have he : w₂ = U + fun t => c * T t := by
      funext t
      dsimp only [w₂, U, T, E, φ, Pi.add_apply]
      ring
    rw [he]
    have ht := (iteratedDeriv_add (n := 2) hUa.contDiffAt
      (((analyticAt_const (v := c)).mul hTa).contDiffAt))
    simp only [Pi.mul_def] at ht
    rw [iteratedDeriv_const_mul c hTa.contDiffAt] at ht
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using ht
  have hErel : E α z = E β z * u ^ N := by
    have he : α = β + (N : ℂ) := by linear_combination hN
    dsimp only [E]
    rw [he, cpow_add _ _ hune, cpow_natCast]
  constructor
  · rw [hw₂dd, hw₂d, hTd, hTdd, hw₁dd, hUdd, hw₁d, hUd, hLd, hLdd]
    dsimp only [w₂, U, T, E, φ, w₁, u]
    field_simp [show z - z₀ ≠ 0 from hune]
    ring
  · rw [hw₂d, hTd, hw₁d, hUd, hErel]
    dsimp only [w₂, U, T, E, φ, w₁, u] at *
    rw [hErel]
    field_simp [show z - z₀ ≠ 0 from hune]
    ring
end Complex

namespace Complex
open Set Filter
open scoped Topology

/-- The normalized logarithmic pair is linearly independent, including the
repeated-root case in which the logarithmic coefficient is one. -/
theorem not_exists_cpow_log_pair_eq_const_mul {Y B : ℂ → ℂ} {α β z₀ c : ℂ}
    {N : ℕ} {R : ℝ} (hR : 0 < R)
    (hY : AnalyticOnNhd ℂ Y (Metric.ball 0 R))
    (hB : AnalyticOnNhd ℂ B (Metric.ball 0 R)) (hY₀ : Y 0 = 1)
    (hB₀ : B 0 = if N = 0 then 0 else 1) (hc : N = 0 → c = 1)
    (hN : α - β = N) :
    let w₁ := fun z : ℂ => (z - z₀) ^ α * Y (z - z₀)
    let w₂ := fun z : ℂ => (z - z₀) ^ β * B (z - z₀) + c * w₁ z * log (z - z₀)
    ¬ ∃ d : ℂ, ∀ z : ℂ, z - z₀ ∈ slitPlane → ‖z - z₀‖ < R → w₂ z = d * w₁ z := by
  intro w₁ w₂
  let H := fun u : ℂ => u * (Y u * deriv B u - deriv Y u * B u) +
    (β - α) * Y u * B u + c * u ^ N * Y u ^ 2
  have hzero : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hHa : AnalyticAt ℂ H 0 := by
    have hy := hY 0 hzero
    have hb := hB 0 hzero
    exact ((analyticAt_id.mul ((hy.mul hb.deriv).sub (hy.deriv.mul hb))).add
      (((analyticAt_const (v := β - α)).mul hy).mul hb)).add
        (((analyticAt_const (v := c)).mul (analyticAt_id.pow N)).mul (hy.pow 2))
  have hH₀ : H 0 ≠ 0 := by
    by_cases hn : N = 0
    · simp only [H, zero_mul, zero_add, hn, pow_zero, hc hn, hY₀, one_mul, one_pow,
        hB₀, ite_true, mul_zero, add_zero]
      norm_num
    · have hncast : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hgap : β - α = -(N : ℂ) := by linear_combination -hN
      simpa only [H, zero_mul, zero_add, hgap, hY₀, hB₀, hn, ite_false, mul_one,
        zero_pow hn, mul_zero, add_zero, one_pow] using neg_ne_zero.mpr hncast
  have hnear : ∀ᶠ u in 𝓝 (0 : ℂ), H u ≠ 0 := hHa.continuousAt.eventually_ne hH₀
  obtain ⟨ε, hε, hεH⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min ε R / 2
  have hr : 0 < r := div_pos (lt_min hε hR) (by norm_num)
  have hrmin : r < min ε R := by dsimp only [r]; linarith [lt_min hε hR]
  have hrε : r < ε := hrmin.trans_le (min_le_left ε R)
  have hrR : r < R := hrmin.trans_le (min_le_right ε R)
  let z := z₀ + (r : ℂ)
  have hu : z - z₀ = (r : ℂ) := by dsimp only [z]; ring
  have hnorm : ‖z - z₀‖ = r := by
    rw [hu, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hslit : z - z₀ ∈ slitPlane := by rw [hu]; exact ofReal_mem_slitPlane.mpr hr
  have hball : z - z₀ ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hrR
  have hHz : H (z - z₀) ≠ 0 := hεH (by
    simpa only [dist_zero_right, hnorm] using hrε)
  have hφ : AnalyticAt ℂ (fun t : ℂ => t - z₀) z := analyticAt_id.sub analyticAt_const
  have hw₁ : AnalyticAt ℂ w₁ z :=
    (hφ.cpow analyticAt_const hslit).mul ((hY _ hball).comp (f := fun t => t - z₀) hφ)
  have hw₂ : AnalyticAt ℂ w₂ z :=
    ((hφ.cpow analyticAt_const hslit).mul ((hB _ hball).comp (f := fun t => t - z₀) hφ)).add
      ((analyticAt_const.mul hw₁).mul (hφ.clog hslit))
  rintro ⟨d, hd⟩
  have hS : IsOpen {t : ℂ | t - z₀ ∈ slitPlane ∧ ‖t - z₀‖ < R} :=
    (isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have heq : w₂ =ᶠ[𝓝 z] fun t => d * w₁ t := by
    filter_upwards [hS.mem_nhds ⟨hslit, by rw [hnorm]; exact hrR⟩] with t ht
    exact hd t ht.1 ht.2
  have hder : deriv w₂ z = d * deriv w₁ z :=
    (hw₂.differentiableAt.hasDerivAt.congr_of_eventuallyEq heq.symm).unique
      (hw₁.differentiableAt.hasDerivAt.const_mul d)
  have hwr := (cpow_log_pair_residual (c := c) (p := 0) (q := 0)
    (hY _ hball) (hB _ hball) hslit hN).2
  dsimp only at hwr
  have hwr₀ : w₁ z * deriv w₂ z - deriv w₁ z * w₂ z = 0 := by
    rw [heq.eq_of_nhds, hder]
    ring
  have hne : (z - z₀) ^ α * (z - z₀) ^ β / (z - z₀) * H (z - z₀) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hslit)))
      (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hslit))))
      (slitPlane_ne_zero hslit)) hHz
  exact hne (hwr.symm.trans hwr₀)
end Complex
