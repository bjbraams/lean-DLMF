/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Basic.Symmetric
public import DLMF.Weierstrass.Basic.Functions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMF.EllipticIntegrals.SymmetricBounds
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Weierstrass.InverseIntegral
import DLMF.Weierstrass.Addition.AdditionAndDuplication
import DLMF.Weierstrass.Basic.LatticesAndSigma
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The sigma form of the inverse Weierstrass integral (DLMF 19.25.40)

With `σ_j(z) = e^{-η_j z} σ(z + ω_j)/σ(ω_j)` one has `σ_j²(z) = σ²(z)(℘(z) - e_j)`
(DLMF 23.10.3 and 23.2.15). Along the ray `℘(z) + t/σ²(z)` the inverse Weierstrass integral
(DLMF 23.6.36) gives `σ(z) R_F(σ₁²(z), σ₂²(z), σ₃²(z))` as a preimage of `℘(z)`, which proves
DLMF 19.25.40 up to a period and a sign.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology

namespace DLMF.EllipticIntegrals.WeierstrassSigmaInverse

/-- The scaled square root `2 √(t + a₁) √(t + a₂) √(t + a₃)/S`, `aⱼ = S²(q - eⱼ)`. -/
def scaledRaySqrt (H : DLMF.Weierstrass.HalfPeriods) (S q : ℂ) (t : ℝ) : ℂ :=
  2 * carlsonRootProduct (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2)) (S ^ 2 * (q - H.e 3)) t / S

/-- The scaled nodes `aⱼ = S²(q - eⱼ)` in the slit plane. -/
def NodesInSlitPlane (H : DLMF.Weierstrass.HalfPeriods) (S q : ℂ) : Prop :=
  ∀ j ∈ ({1, 2, 3} : Finset ℕ), S ^ 2 * (q - H.e j) ∈ slitPlane

/-- Slit-plane nodes stay in the slit plane along the ray. -/
theorem ofReal_add_mem_slitPlane {x : ℂ} (hx : x ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + x ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hx ⊢
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
  rcases hx with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

/-- Shifting the base point by `a/S²` shifts the parameter by `a`. -/
theorem scaledRaySqrt_add (H : DLMF.Weierstrass.HalfPeriods) {S : ℂ} (hS : S ≠ 0) (q : ℂ)
    (a t : ℝ) : scaledRaySqrt H S (q + a / S ^ 2) t = scaledRaySqrt H S q (t + a) := by
  have e (j : ℕ) : (t : ℂ) + S ^ 2 * (q + a / S ^ 2 - H.e j) =
      ((t + a : ℝ) : ℂ) + S ^ 2 * (q - H.e j) := by
    push_cast; field_simp; ring
  simp only [scaledRaySqrt, carlsonRootProduct, e]

/-- The shifted base point keeps the nodes in the slit plane. -/
theorem nodesInSlitPlane_add (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ} (hS : S ≠ 0)
    (hq : NodesInSlitPlane H S q) {a : ℝ} (ha : 0 ≤ a) : NodesInSlitPlane H S (q + a / S ^ 2) :=
  fun j hj => by
    rw [show S ^ 2 * (q + a / S ^ 2 - H.e j) = (a : ℂ) + S ^ 2 * (q - H.e j) by
      field_simp; ring]
    exact ofReal_add_mem_slitPlane (hq j hj) ha

/-- The scaled ray square root is continuous on `[0, ∞)`. -/
theorem continuousOn_scaledRaySqrt (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ}
    (hq : NodesInSlitPlane H S q) : ContinuousOn (scaledRaySqrt H S q) (Ici 0) := by
  have hc : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ContinuousOn
      (fun t : ℝ => ((t : ℂ) + S ^ 2 * (q - H.e j)) ^ (1 / 2 : ℂ)) (Ici 0) :=
    fun j hj => (continuous_ofReal.add continuous_const).continuousOn.cpow_const
      fun t ht => ofReal_add_mem_slitPlane (hq j hj) ht
  exact (continuousOn_const.mul (((hc 1 (by simp)).mul (hc 2 (by simp))).mul
    (hc 3 (by simp)))).div_const S

/-- The scaled ray square root does not vanish on `[0, ∞)`. -/
theorem scaledRaySqrt_ne_zero (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ} (hS : S ≠ 0)
    (hq : NodesInSlitPlane H S q) {t : ℝ} (ht : 0 ≤ t) : scaledRaySqrt H S q t ≠ 0 := by
  have h : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ((t : ℂ) + S ^ 2 * (q - H.e j)) ^ (1 / 2 : ℂ) ≠ 0 :=
    fun j hj => cpow_ne_zero_iff.mpr
      (Or.inl (slitPlane_ne_zero (ofReal_add_mem_slitPlane (hq j hj) ht)))
  simp only [scaledRaySqrt, carlsonRootProduct]
  exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (h 1 (by simp))
    (h 2 (by simp))) (h 3 (by simp)))) hS

/-- `(scaledRaySqrt/S²)² = 4γ³ - g₂γ - g₃` along `γ(t) = q + t/S²`. -/
theorem scaledRaySqrt_sq (H : DLMF.Weierstrass.HalfPeriods) {S : ℂ} (hS : S ≠ 0) (q : ℂ)
    (t : ℝ) : (scaledRaySqrt H S q t / S ^ 2) ^ 2 =
      4 * (q + t / S ^ 2) ^ 3 - H.g₂ * (q + t / S ^ 2) - H.g₃ := by
  have h (x : ℂ) : (x ^ (1 / 2 : ℂ)) ^ 2 = x := by
    rw [one_div]; exact cpow_ofNat_inv_pow x 2
  rw [H.cubic_eq_mul]
  simp only [scaledRaySqrt, carlsonRootProduct, div_pow, mul_pow, h]
  field_simp
  ring

/-- DLMF 23.6.36 along the ray `q + t/S²`: the limit of `∫₀^T dt/(S² s(t))` exists and is a
preimage of `q` under `℘`. -/
theorem exists_tendsto_weierstrassP_eq (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ}
    (hS : S ≠ 0) (hq : NodesInSlitPlane H S q) :
    ∃ w : ℂ, Tendsto (fun T => ∫ t in (0 : ℝ)..T, (scaledRaySqrt H S q t)⁻¹) atTop (𝓝 w) ∧
      H.weierstrassP w = q := by
  have hγ : ContDiff ℝ 1 (fun t : ℝ => q + (t : ℂ) / S ^ 2) :=
    contDiff_const.add (ofRealCLM.contDiff.div_const _)
  have hd (t : ℝ) : deriv (fun t : ℝ => q + (t : ℂ) / S ^ 2) t = 1 / S ^ 2 := by
    simpa using (((hasDerivAt_id t).ofReal_comp.div_const (S ^ 2)).const_add q).deriv
  obtain ⟨w, hw, hP⟩ := DLMF.Weierstrass.weierstrassP_inverse_integral H
    (fun t : ℝ => q + (t : ℂ) / S ^ 2) (fun t => scaledRaySqrt H S q t / S ^ 2) hγ
    (fun t ht j hj h => slitPlane_ne_zero (ofReal_add_mem_slitPlane (hq j hj) ht)
      (by rw [show S ^ 2 * (q - H.e j) = S ^ 2 * (q + t / S ^ 2 - H.e j) - t by
        field_simp; ring, h]; ring))
    (by
      have hn : 0 < ‖S‖ ^ 2 := by positivity
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖q‖)
        ((tendsto_id.atTop_div_const hn)))
      have := norm_sub_norm_le ((t : ℂ) / S ^ 2) (-q)
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_div, norm_pow, norm_real,
        Real.norm_eq_abs] at this
      simp only [id]
      have : t / ‖S‖ ^ 2 ≤ |t| / ‖S‖ ^ 2 := div_le_div_of_nonneg_right (le_abs_self t) hn.le
      linarith)
    ((continuousOn_scaledRaySqrt H hq).div_const _) (fun t _ => scaledRaySqrt_sq H hS q t)
  refine ⟨w, ?_, by simpa using hP⟩
  refine hw.congr fun T => intervalIntegral.integral_congr fun t _ => ?_
  simp only [hd]
  field_simp

/-- The inverse of the scaled ray square root is interval integrable on `[0, b]`, `b ≥ 0`. -/
theorem intervalIntegrable_scaledRaySqrt_inv (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ}
    (hS : S ≠ 0) (hq : NodesInSlitPlane H S q) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => (scaledRaySqrt H S q t)⁻¹) volume 0 b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hb]
  exact ((continuousOn_scaledRaySqrt H hq).mono Icc_subset_Ici_self).inv₀
    fun t ht => scaledRaySqrt_ne_zero H hS hq ht.1

/-- The limit of `∫₀^T dt/(S² s(t))` is `S R_F(a₁, a₂, a₃)`, `aⱼ = S²(q - eⱼ)`. -/
theorem tendsto_integral_scaledRaySqrt_inv (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ}
    (hq : NodesInSlitPlane H S q) :
    Tendsto (fun T => ∫ t in (0 : ℝ)..T, (scaledRaySqrt H S q t)⁻¹) atTop
      (𝓝 (S * symmetricEllipticRF (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2))
        (S ^ 2 * (q - H.e 3)))) := by
  have he : (fun t => (scaledRaySqrt H S q t)⁻¹) = fun t => S * ((1 / 2 : ℂ) *
      (carlsonRootProduct (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2))
        (S ^ 2 * (q - H.e 3)) t)⁻¹) := by
    funext t; simp only [scaledRaySqrt, div_eq_mul_inv, mul_inv, inv_inv, one_mul]; ring
  have hi := ((integrableOn_symmetricEllipticRF_integrand (Or.inl (hq 1 (by simp)))
    (hq 2 (by simp)) (hq 3 (by simp))).const_mul (1 / 2 : ℂ)).const_mul S
  rw [he, symmetricEllipticRF_def, ← integral_const_mul, ← integral_const_mul]
  exact intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- `‖℘‖ → ∞` at a lattice point. -/
theorem tendsto_norm_weierstrassP_nhdsNE (H : DLMF.Weierstrass.HalfPeriods) {l : ℂ}
    (hl : l ∈ H.lattice) :
    Tendsto (fun u => ‖H.weierstrassP u‖) (𝓝[≠] l) atTop := by
  rw [tendsto_norm_atTop_iff_cobounded]
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [H.periodPair.order_weierstrassP _ hl]
  exact WithTop.coe_lt_coe.mpr (by decide : (-2 : ℤ) < 0)

/-- Along the ray the lift moves continuously: for `a ≥ 0` the point `w - ∫₀^a dt/(S² s(t))` is
a preimage of `q + a/S²`, where `w` is the limit of the full ray integral. -/
theorem weierstrassP_sub_integral (H : DLMF.Weierstrass.HalfPeriods) {S q w : ℂ} (hS : S ≠ 0)
    (hq : NodesInSlitPlane H S q)
    (hw : Tendsto (fun T => ∫ t in (0 : ℝ)..T, (scaledRaySqrt H S q t)⁻¹) atTop (𝓝 w))
    {a : ℝ} (ha : 0 ≤ a) :
    H.weierstrassP (w - ∫ t in (0 : ℝ)..a, (scaledRaySqrt H S q t)⁻¹) = q + a / S ^ 2 := by
  obtain ⟨w', hw', hP⟩ := exists_tendsto_weierstrassP_eq H hS (nodesInSlitPlane_add H hS hq ha)
  suffices w' = w - ∫ t in (0 : ℝ)..a, (scaledRaySqrt H S q t)⁻¹ by rw [← this, hP]
  refine tendsto_nhds_unique hw' ?_
  have hlim := (hw.comp (tendsto_atTop_add_const_right _ a tendsto_id)).sub_const
    (∫ t in (0 : ℝ)..a, (scaledRaySqrt H S q t)⁻¹)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply, id, scaledRaySqrt_add H hS]
  rw [intervalIntegral.integral_comp_add_right (fun t => (scaledRaySqrt H S q t)⁻¹), zero_add,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_scaledRaySqrt_inv H hS hq (by linarith))
      (intervalIntegrable_scaledRaySqrt_inv H hS hq ha)]

/-- The scaled ray integral `S R_F(S²(q - e₁), S²(q - e₂), S²(q - e₃))` is not a lattice point
and is a preimage of `q` under `℘`. -/
theorem weierstrassP_mul_symmetricEllipticRF_ray (H : DLMF.Weierstrass.HalfPeriods) {S q : ℂ}
    (hS : S ≠ 0) (hq : NodesInSlitPlane H S q) :
    S * symmetricEllipticRF (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2)) (S ^ 2 * (q - H.e 3)) ∉
        H.lattice ∧
      H.weierstrassP (S * symmetricEllipticRF (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2))
        (S ^ 2 * (q - H.e 3))) = q := by
  set w := S * symmetricEllipticRF (S ^ 2 * (q - H.e 1)) (S ^ 2 * (q - H.e 2))
    (S ^ 2 * (q - H.e 3))
  have hw := tendsto_integral_scaledRaySqrt_inv H hq
  set F : ℝ → ℂ := fun a => ∫ t in (0 : ℝ)..a, (scaledRaySqrt H S q t)⁻¹
  have hP (a : ℝ) (ha : 0 ≤ a) : H.weierstrassP (w - F a) = q + a / S ^ 2 :=
    weierstrassP_sub_integral H hS hq hw ha
  refine ⟨fun hl => ?_, by simpa [F] using hP 0 le_rfl⟩
  have hF : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_scaledRaySqrt_inv H hS hq zero_le_one) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at hc
    have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT one_pos)
    simpa [F] using h0.tendsto
  have hcont : Continuous (fun a : ℝ => q + (a : ℂ) / S ^ 2) :=
    continuous_const.add (continuous_ofReal.div_const _)
  have ht : Tendsto (fun a : ℝ => q + (a : ℂ) / S ^ 2) (𝓝[>] 0) (𝓝 q) := by
    simpa using (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hne : ∀ᶠ a : ℝ in 𝓝[>] 0, q + a / S ^ 2 ≠ H.weierstrassP 0 := by
    by_cases hc : q = H.weierstrassP 0
    · filter_upwards [self_mem_nhdsWithin] with a ha
      rw [hc]; intro h
      have h' := add_eq_left.mp h
      rw [div_eq_zero_iff, ofReal_eq_zero] at h'
      exact h'.elim (ne_of_gt (show (0 : ℝ) < a from ha)) (pow_ne_zero 2 hS)
    · exact ht.eventually_ne hc
  have hW : Tendsto (fun a => w - F a) (𝓝[>] 0) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (hF.const_sub w), ?_⟩
    filter_upwards [hne, self_mem_nhdsWithin] with a ha ha0 heq
    apply ha
    rw [← hP a (le_of_lt ha0), heq]
    simpa using H.periodPair.weierstrassP_add_coe 0 ⟨w, hl⟩
  refine not_tendsto_atTop_of_tendsto_nhds ht.norm
    (((tendsto_norm_weierstrassP_nhdsNE H hl).comp hW).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with a ha
  simp only [Function.comp_apply, hP a (le_of_lt ha)]

/-- `σ_j²(z) = σ²(z)(℘(z) - e_j)` for `z ∉ 𝕃`, `σ_j(z) = e^{-η_j z} σ(z + ω_j)/σ(ω_j)`
(from DLMF 23.10.3 and 23.2.15). -/
theorem sigmaAtIndex_sq (H : DLMF.Weierstrass.HalfPeriods) {z : ℂ} (hz : z ∉ H.lattice) {j : ℕ}
    (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
    (cexp (-(H.eta j * z)) * H.weierstrassSigma (z + H.halfPeriod j) /
        H.weierstrassSigma (H.halfPeriod j)) ^ 2 =
      H.weierstrassSigma z ^ 2 * (H.weierstrassP z - H.e j) := by
  have hω := H.halfPeriod_notMem hj
  have h3 := DLMF.Weierstrass.weierstrassSigma_add_mul_sub H.periodPair hz hω
  have h15 := H.weierstrassSigma_add_two_mul_halfPeriod (z - H.halfPeriod j) hj
  have hD : H.weierstrassSigma (H.halfPeriod j) ≠ 0 :=
    (DLMF.Weierstrass.weierstrassSigma_eq_zero_iff H.periodPair).not.mpr hω
  have hC : H.weierstrassSigma z ≠ 0 :=
    (DLMF.Weierstrass.weierstrassSigma_eq_zero_iff H.periodPair).not.mpr hz
  have hE : cexp (2 * H.eta j * (z - H.halfPeriod j + H.halfPeriod j)) =
      cexp (H.eta j * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [hE, show z - H.halfPeriod j + 2 * H.halfPeriod j = z + H.halfPeriod j by ring] at h15
  rw [Complex.exp_neg]
  have hE0 : cexp (H.eta j * z) ≠ 0 := Complex.exp_ne_zero _
  simp only [DLMF.Weierstrass.HalfPeriods.weierstrassSigma,
    DLMF.Weierstrass.HalfPeriods.weierstrassP, DLMF.Weierstrass.HalfPeriods.e] at *
  rw [div_eq_iff (by positivity)] at h3
  field_simp
  rw [h15] at h3 ⊢
  linear_combination (-(cexp (H.eta j * z)) ^ 2) * h3

/-- DLMF 19.25.40 with `σ_j` written out: for `z ∉ 𝕃` with `σ_j²(z) ∈ ℂ \ (-∞, 0]`,
`z + 2ω = ± σ(z) R_F(σ₁²(z), σ₂²(z), σ₃²(z))` for some `2ω ∈ 𝕃` and some sign. -/
theorem eq_weierstrassSigma_mul_symmetricEllipticRF_explicit (H : DLMF.Weierstrass.HalfPeriods)
    {z : ℂ} (hz : z ∉ H.lattice)
    (hσ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (cexp (-(H.eta j * z)) *
      H.weierstrassSigma (z + H.halfPeriod j) / H.weierstrassSigma (H.halfPeriod j)) ^ 2 ∈
        slitPlane) :
    ∃ w ∈ H.lattice, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      z + w = s * H.weierstrassSigma z * symmetricEllipticRF
        ((cexp (-(H.eta 1 * z)) * H.weierstrassSigma (z + H.halfPeriod 1) /
          H.weierstrassSigma (H.halfPeriod 1)) ^ 2)
        ((cexp (-(H.eta 2 * z)) * H.weierstrassSigma (z + H.halfPeriod 2) /
          H.weierstrassSigma (H.halfPeriod 2)) ^ 2)
        ((cexp (-(H.eta 3 * z)) * H.weierstrassSigma (z + H.halfPeriod 3) /
          H.weierstrassSigma (H.halfPeriod 3)) ^ 2) := by
  have hS : H.weierstrassSigma z ≠ 0 :=
    (DLMF.Weierstrass.weierstrassSigma_eq_zero_iff H.periodPair).not.mpr hz
  have hq : NodesInSlitPlane H (H.weierstrassSigma z) (H.weierstrassP z) := fun j hj =>
    sigmaAtIndex_sq H hz hj ▸ hσ j hj
  rw [sigmaAtIndex_sq H hz (by simp), sigmaAtIndex_sq H hz (by simp),
    sigmaAtIndex_sq H hz (by simp)]
  obtain ⟨hnot, hP⟩ := weierstrassP_mul_symmetricEllipticRF_ray H hS hq
  rcases (H.periodPair.weierstrassP_eq_weierstrassP_iff hnot hz).mp hP with h | h
  · exact ⟨_, h, 1, Or.inl rfl, by ring⟩
  · exact ⟨_, neg_mem h, -1, Or.inr rfl, by ring⟩

end DLMF.EllipticIntegrals.WeierstrassSigmaInverse
