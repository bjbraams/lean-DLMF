/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.EllipticIntegrals.SymmetricPrincipalValue
import DLMF.EllipticIntegrals.SymmetricRelations.SpecialFunctionConnections
import DLMF.Elliptic.SpecialValues
import DLMF.EllipticIntegrals.SpecialCases.ThirdKindAndPrincipalValues
import DLMFMathlib.Analysis.Integral.PrincipalValueExcision
import DLMF.EllipticIntegrals.SymmetricLegendreConnection
import DLMF.EllipticIntegrals.LegendreIdentities
import DLMF.EllipticIntegrals.SymmetricBounds
import Carlson.Elliptic.Addition
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import DLMF.EllipticIntegrals.SymmetricSpecialValues

/-!
# Symmetric elliptic integrals: special cases (DLMF §19.20)

Limits and principal values of `R_J` (§19.20(iii)); the special values, homogeneity and degenerate
cases of `R_F`, `R_G` and `R_J` (§19.20(i)–(iii)) live in
`DLMF.EllipticIntegrals.SymmetricSpecialValues`, and the cases of `R_D` and `R_{-a}(𝐛; 𝐳)`
(§19.20(iv)–(v)) are in `DLMF.EllipticIntegrals.SymmetricSpecialCasesRD`.

## Main results

* `symmetricEllipticRJ_zero_sqrt`: `R_J(0, y, z, ±√(yz))` in terms of `R_F(0, y, z)`
  (DLMF 19.20.9).
* `tendsto_mul_symmetricEllipticRJ`: `p R_J(x, y, z, p) → 3 R_F(x, y, z)` as `p → ±∞`
  (DLMF 19.20.12). The limits 19.20.7 and 19.20.10 are in
  `DLMF.EllipticIntegrals.SymmetricLimits`, and the logarithmic formula 19.20.11 is in
  `DLMF.EllipticIntegrals.SymmetricThirdKindAsymptotics`.
* `symmetricEllipticRJ_special_p`, `symmetricEllipticRJ_principalValue`,
  `symmetricEllipticRJ_principalValue_p`, `symmetricEllipticRJ_principalValue_complete`: DLMF
  19.20.13–19.20.17.

## Implementation notes

As DLMF says (19.20.i.p1), the variables satisfy the constraints of §19.16(i) unless stated
otherwise; we state them explicitly (slit-plane membership, admissible zeros, real variables
where DLMF uses real ones, e.g. for Cauchy principal values). "`→ +∞`" is formalized as
`Tendsto … atTop` of the (real) value.

## References

* NIST DLMF §19.20.
-/

public noncomputable section

open Complex Set Filter MeasureTheory Asymptotics
open scoped Real Topology

namespace DLMF.EllipticIntegrals

/-- DLMF 19.20.9: `R_J(0, y, z, ±√(yz)) = ±3/(2√(yz)) R_F(0, y, z)`, `y, z > 0` (the lower sign
is a Cauchy principal value). -/
@[dlmf 19.20.E9]
theorem symmetricEllipticRJ_zero_sqrt {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    symmetricEllipticRJ 0 y z (Real.sqrt (y * z) : ℝ) =
        3 / (2 * Real.sqrt (y * z) : ℝ) * symmetricEllipticRF 0 y z ∧
      symmetricEllipticRJ 0 y z (-Real.sqrt (y * z) : ℝ) =
        -(3 / (2 * Real.sqrt (y * z) : ℝ)) * symmetricEllipticRF 0 y z := by
  have hr : 0 < Real.sqrt (y * z) := Real.sqrt_pos.mpr (mul_pos hy hz)
  have hr2 : Real.sqrt (y * z) * Real.sqrt (y * z) = y * z := Real.mul_self_sqrt (by positivity)
  have h1 := mul_symmetricEllipticRJ_zero_add_mul hy hz hr.ne' hr2
  have h2 := mul_symmetricEllipticRJ_zero_add_mul hy hz (neg_ne_zero.mpr hr.ne')
    (by rw [neg_mul_neg]; exact hr2)
  have hr' : ((Real.sqrt (y * z) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  push_cast at h1 h2 ⊢
  constructor
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination -h2

/-- A lower bound `u / 2 ≤ ‖u + w‖` for real `u ≥ 2‖w‖`. -/
private theorem half_le_norm_ofReal_add {w : ℂ} {u : ℝ} (hu : 2 * ‖w‖ ≤ u) :
    u / 2 ≤ ‖(u : ℂ) + w‖ := by
  have h1 := norm_sub_norm_le (u : ℂ) (-w)
  rw [sub_neg_eq_add, norm_neg, norm_real,
    Real.norm_of_nonneg (by linarith [norm_nonneg w])] at h1
  linarith

/-- `u + w` lies in the slit plane when `u > 0` and `u ≥ 2‖w‖`. -/
private theorem ofReal_add_mem_slitPlane_of_le {w : ℂ} {u : ℝ} (hu : 2 * ‖w‖ ≤ u) (hu0 : 0 < u) :
    (u : ℂ) + w ∈ slitPlane := by
  left
  simp only [add_re, ofReal_re]
  have := neg_abs_le w.re
  have := abs_re_le_norm w
  linarith

/-- A bound for `‖(u + w)^r‖` with `r ≤ 0` when `u ≥ 2‖w‖`. -/
private theorem norm_ofReal_add_cpow_le {w : ℂ} {u : ℝ} (hu : 2 * ‖w‖ ≤ u) (hu0 : 0 < u) {r : ℝ}
    (hr : r ≤ 0) : ‖((u : ℂ) + w) ^ (r : ℂ)‖ ≤ (u / 2) ^ r := by
  rw [norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (half_le_norm_ofReal_add hu) hr

/-- A Lipschitz bound for `u ↦ (u + w)^(-1/2)` on `[T, ∞)` with `T ≥ 2‖w‖`. -/
private theorem norm_ofReal_add_cpow_neg_half_sub_le {w : ℂ} {T u v : ℝ} (hT : 0 < T)
    (hTw : 2 * ‖w‖ ≤ T) (hu : T ≤ u) (hv : T ≤ v) :
    ‖((u : ℂ) + w) ^ (-(1 / 2) : ℂ) - ((v : ℂ) + w) ^ (-(1 / 2) : ℂ)‖ ≤
      (1 / 2) * (T / 2) ^ (-(3 / 2) : ℝ) * |u - v| := by
  have hder : ∀ s ∈ Ici T, HasDerivWithinAt (fun s : ℝ => ((s : ℂ) + w) ^ (-(1 / 2) : ℂ))
      ((-(1 / 2) : ℂ) * ((s : ℂ) + w) ^ ((-(1 / 2) : ℂ) - 1) * 1) (Ici T) s := by
    intro s hs
    have hs' : T ≤ s := hs
    have hmem := ofReal_add_mem_slitPlane_of_le (w := w) (by linarith) (by linarith)
    have H := ((hasDerivAt_id (s : ℂ)).add_const w).cpow_const (c := (-(1 / 2) : ℂ)) hmem
    exact (H.comp_ofReal).hasDerivWithinAt
  have hb : ∀ s ∈ Ici T, ‖(-(1 / 2) : ℂ) * ((s : ℂ) + w) ^ ((-(1 / 2) : ℂ) - 1) * 1‖ ≤
      (1 / 2) * (T / 2) ^ (-(3 / 2) : ℝ) := by
    intro s hs
    have hs' : T ≤ s := hs
    rw [mul_one, norm_mul, show (-(1 / 2) : ℂ) - 1 = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring]
    simp only [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (norm_ofReal_add_cpow_le (by linarith) (by linarith) (by norm_num)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb (convex_Ici T)
    (show v ∈ Ici T from hv) (show u ∈ Ici T from hu)
  rwa [Real.norm_eq_abs] at this

/-- A bound for `‖(u + w)^(-1/2)‖` on `[T, ∞)` with `T ≥ 2‖w‖`. -/
private theorem norm_ofReal_add_cpow_neg_half_le_of_le {w : ℂ} {T u : ℝ} (hT : 0 < T)
    (hTw : 2 * ‖w‖ ≤ T) (hu : T ≤ u) :
    ‖((u : ℂ) + w) ^ (-(1 / 2) : ℂ)‖ ≤ (T / 2) ^ (-(1 / 2) : ℝ) := by
  have h := norm_ofReal_add_cpow_le (w := w) (u := u) (by linarith) (by linarith)
    (r := -(1 / 2)) (by norm_num)
  push_cast at h
  exact h.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num))

/-- The factor `s(t)⁻¹` of the `R_F` integrand as a product of three powers. -/
private theorem carlsonRootProduct_inv_eq_mul (x y z : ℂ) (t : ℝ) :
    (carlsonRootProduct x y z t)⁻¹ = ((t : ℂ) + x) ^ (-(1 / 2) : ℂ) *
        ((t : ℂ) + y) ^ (-(1 / 2) : ℂ) *
      ((t : ℂ) + z) ^ (-(1 / 2) : ℂ) := by
  simp only [carlsonRootProduct, mul_inv, cpow_neg]

/-- Telescoping bound for the difference of `s(t)⁻¹` at two large arguments. -/
private theorem norm_carlsonRootProduct_inv_sub_le {x y z : ℂ} {T t c : ℝ} (hT : 0 < T)
    (hx : 2 * ‖x‖ ≤ T)
    (hy : 2 * ‖y‖ ≤ T) (hz : 2 * ‖z‖ ≤ T) (ht : T ≤ t) (hc : T ≤ c) :
    ‖(carlsonRootProduct x y z t)⁻¹ - (carlsonRootProduct x y z c)⁻¹‖ ≤
      3 * ((T / 2) ^ (-(1 / 2) : ℝ)) ^ 2 * ((1 / 2) * (T / 2) ^ (-(3 / 2) : ℝ)) * |t - c| := by
  rw [carlsonRootProduct_inv_eq_mul, carlsonRootProduct_inv_eq_mul]
  set P := (T / 2) ^ (-(1 / 2) : ℝ)
  set D := (1 / 2) * (T / 2) ^ (-(3 / 2) : ℝ) * |t - c|
  have hP0 : 0 ≤ P := by positivity
  have ha1 := norm_ofReal_add_cpow_neg_half_le_of_le hT hx ht
  have ha2 := norm_ofReal_add_cpow_neg_half_le_of_le hT hy ht
  have ha3 := norm_ofReal_add_cpow_neg_half_le_of_le hT hz ht
  have hb1 := norm_ofReal_add_cpow_neg_half_le_of_le hT hx hc
  have hb2 := norm_ofReal_add_cpow_neg_half_le_of_le hT hy hc
  have hd1 := norm_ofReal_add_cpow_neg_half_sub_le hT hx ht hc
  have hd2 := norm_ofReal_add_cpow_neg_half_sub_le hT hy ht hc
  have hd3 := norm_ofReal_add_cpow_neg_half_sub_le hT hz ht hc
  set a1 := ((t : ℂ) + x) ^ (-(1 / 2) : ℂ)
  set a2 := ((t : ℂ) + y) ^ (-(1 / 2) : ℂ)
  set a3 := ((t : ℂ) + z) ^ (-(1 / 2) : ℂ)
  set b1 := ((c : ℂ) + x) ^ (-(1 / 2) : ℂ)
  set b2 := ((c : ℂ) + y) ^ (-(1 / 2) : ℂ)
  set b3 := ((c : ℂ) + z) ^ (-(1 / 2) : ℂ)
  have hid : a1 * a2 * a3 - b1 * b2 * b3 =
      (a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3) := by ring
  rw [hid]
  refine norm_add₃_le.trans ?_
  simp only [norm_mul]
  have e1 : ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ ≤ D * P * P := by
    gcongr
  have e2 : ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ ≤ P * D * P := by
    gcongr
  have e3 : ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ ≤ P * P * D := by
    gcongr
  have : D * P * P + P * D * P + P * P * D =
      3 * P ^ 2 * ((1 / 2) * (T / 2) ^ (-(3 / 2) : ℝ)) * |t - c| := by
    simp only [D]; ring
  linarith

/-- The principal value `(2/3) R_J(x, y, z, -c)` as the integral of the integrand minus
its singular part. -/
private theorem two_thirds_symmetricEllipticRJ_neg_eq {x y z : ℂ} (hx : x ∈ slitPlane ∨ x = 0)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) {c : ℝ} (hc : 0 < c) :
    (2 / 3) * symmetricEllipticRJ x y z (-c : ℝ) = ∫ t in Ioi 0,
        ((carlsonRootProduct x y z t * ((t : ℂ) - c))⁻¹ -
      (Icc (c / 2) (3 * c / 2)).indicator
        (fun t : ℝ => (carlsonRootProduct x y z c)⁻¹ / ((t : ℂ) - c)) t) := by
  have hG := integrableOn_carlsonRootProduct_mul_sub_inv_sub_indicator hx hy hz hc
  have hsub : Icc (c / 2) (3 * c / 2) ⊆ Ioi 0 := fun t ht => by
    simp only [mem_Ioi]; linarith [ht.1]
  have h1 := tendsto_setIntegral_diff_Icc_symm_of_integrableOn_sub _ (by linarith)
    (by linarith) measurableSet_Ioi hsub hG
  have h2 := tendsto_integral_symmetricEllipticRJ_of_neg_symm hx hy hz (p := -c) (by linarith)
  simp only [neg_neg, ofReal_neg, ← sub_eq_add_neg] at h2
  have h := tendsto_nhds_unique h2 h1
  rw [ofReal_neg, h, show (3 * c / 2 - c) / (c - c / 2) = 1 by field_simp; ring, Real.log_one,
    ofReal_zero, mul_zero, add_zero]

/-- `|t / (t - c)| ≤ 2` off the interval `[c/2, 3c/2]`. -/
private theorem abs_div_sub_le_two {c t : ℝ} (hc : 0 < c) (ht : t ∉ Icc (c / 2) (3 * c / 2)) :
    |c / (c - t)| ≤ 2 := by
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with ht | ht
  · rw [abs_of_pos (div_pos hc (by linarith)), div_le_iff₀ (by linarith)]; linarith
  · rw [abs_div, abs_of_pos hc, abs_of_neg (by linarith), div_le_iff₀ (by linarith)]; linarith

/-- `-c R_J(x, y, z, -c) → 3 R_F(x, y, z)` as `c → ∞` (principal value). -/
private theorem tendsto_neg_mul_symmetricEllipticRJ_neg {x y z : ℂ} (hx : x ∈ slitPlane ∨ x = 0)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    Tendsto (fun c : ℝ => ((-c : ℝ) : ℂ) * symmetricEllipticRJ x y z (-c : ℝ)) atTop
      (𝓝 (3 * symmetricEllipticRF x y z)) := by
  set f : ℝ → ℂ := fun t => (carlsonRootProduct x y z t)⁻¹ with hfdef
  have hf : IntegrableOn f (Ioi 0) := integrableOn_symmetricEllipticRF_integrand hx hy hz
  set I : ℝ → Set ℝ := fun c => Icc (c / 2) (3 * c / 2) with hI
  set H : ℝ → ℝ → ℂ := fun c t => (I c)ᶜ.indicator (fun t => f t * ((c : ℂ) / ((c : ℂ) - t))) t
    with hH
  set M : ℝ → ℝ → ℂ := fun c t =>
    (I c).indicator (fun t => -(c : ℂ) * ((f t - f c) / ((t : ℂ) - c))) t with hM
  have hHmeas : ∀ c, AEStronglyMeasurable (H c) (volume.restrict (Ioi 0)) := by
    intro c
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Icc.compl
    exact hf.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun t : ℝ => (c : ℂ) / ((c : ℂ) - t)).aestronglyMeasurable
  have hHbd : ∀ c, 0 < c → ∀ t, ‖H c t‖ ≤ 2 * ‖f t‖ := by
    intro c hc t
    by_cases ht : t ∈ I c
    · simp only [hH, indicator_of_notMem (notMem_compl_iff.mpr ht), norm_zero]; positivity
    · rw [hH]
      simp only [indicator_of_mem (mem_compl ht), norm_mul]
      rw [show (c : ℂ) / ((c : ℂ) - t) = ((c / (c - t) : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_div_sub_le_two hc ht) (norm_nonneg _)
  have hHint : ∀ c, 0 < c → IntegrableOn (H c) (Ioi 0) := fun c hc =>
    Integrable.mono' (hf.norm.const_mul 2) (hHmeas c)
      (Filter.Eventually.of_forall fun t => hHbd c hc t)
  have hpt : ∀ c : ℝ, 0 < c → ∀ t : ℝ, (-(c : ℂ)) *
      ((carlsonRootProduct x y z t * ((t : ℂ) - c))⁻¹ -
      (Icc (c / 2) (3 * c / 2)).indicator
        (fun t : ℝ => (carlsonRootProduct x y z c)⁻¹ / ((t : ℂ) - c)) t) = H c t + M c t := by
    intro c hc t
    by_cases ht : t ∈ I c
    · simp only [hH, hM, indicator_of_notMem (notMem_compl_iff.mpr ht),
        indicator_of_mem ht]
      rw [indicator_of_mem ht, mul_inv]
      simp only [hfdef]
      ring
    · simp only [hH, hM, indicator_of_mem (mem_compl ht), indicator_of_notMem ht, add_zero]
      rw [indicator_of_notMem ht, sub_zero, mul_inv, ← neg_sub (t : ℂ), div_neg]
      simp only [hfdef]
      ring
  have hdec : ∀ c : ℝ, 0 < c → ((-c : ℝ) : ℂ) * symmetricEllipticRJ x y z (-c : ℝ) =
      (3 / 2) * ((∫ t in Ioi 0, H c t) + ∫ t in Ioi 0, M c t) := by
    intro c hc
    have hG := integrableOn_carlsonRootProduct_mul_sub_inv_sub_indicator hx hy hz hc
    have hMint : IntegrableOn (M c) (Ioi 0) := by
      refine IntegrableOn.congr_fun ((hG.const_mul (-(c : ℂ))).sub (hHint c hc))
        (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply]
      rw [hpt c hc t]; ring
    have h23 := two_thirds_symmetricEllipticRJ_neg_eq hx hy hz hc
    rw [← integral_add (hHint c hc) hMint, ← setIntegral_congr_fun measurableSet_Ioi
      (fun t _ => hpt c hc t), MeasureTheory.integral_const_mul, ← h23]
    push_cast
    ring
  have hHlim : Tendsto (fun c => ∫ t in Ioi 0, H c t) atTop (𝓝 (∫ t in Ioi 0, f t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => 2 * ‖f t‖)
      (Filter.Eventually.of_forall hHmeas) ?_ (hf.norm.const_mul 2) ?_
    · filter_upwards [eventually_gt_atTop 0] with c hc
      exact Filter.Eventually.of_forall fun t => hHbd c hc t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hlim : Tendsto (fun c : ℝ => c / (c - t)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun c : ℝ => t / c) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h2 : Tendsto (fun c : ℝ => (1 - t / c)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub h1).inv₀ (by norm_num)
        rw [sub_zero, inv_one] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (2 * t)] with c hc
        have hc0 : 0 < c := by linarith
        field_simp
      have hlimC := ((continuous_ofReal.tendsto 1).comp hlim).const_mul (f t)
      rw [ofReal_one, mul_one] at hlimC
      refine hlimC.congr' ?_
      filter_upwards [eventually_gt_atTop (2 * t)] with c hc
      have hnot : t ∉ I c := fun h => by simp only [hI, mem_Icc] at h; linarith [h.1]
      simp only [hH, indicator_of_mem (mem_compl hnot), Function.comp_apply]
      push_cast
      rfl
  have hMlim : Tendsto (fun c => ∫ t in Ioi 0, M c t) atTop (𝓝 0) := by
    set R := max (max ‖x‖ ‖y‖) ‖z‖ with hR
    set B : ℝ → ℝ := fun c =>
      c * (3 * ((c / 4) ^ (-(1 / 2) : ℝ)) ^ 2 * ((1 / 2) * (c / 4) ^ (-(3 / 2) : ℝ))) * c
      with hB
    have hbd : ∀ c : ℝ, 4 * R + 1 ≤ c → ‖∫ t in Ioi 0, M c t‖ ≤ B c := by
      intro c hc
      have hR0 : 0 ≤ R := (norm_nonneg x).trans ((le_max_left _ _).trans (le_max_left _ _))
      have hc0 : 0 < c := by linarith
      have hT : 0 < c / 2 := by linarith
      have hxR : ‖x‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hyR : ‖y‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hzR : ‖z‖ ≤ R := le_max_right _ _
      have hsub : I c ⊆ Ioi 0 := fun t ht => by simp only [hI, mem_Icc] at ht; simp; linarith
      rw [hM, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
      set K := 3 * ((c / 2 / 2) ^ (-(1 / 2) : ℝ)) ^ 2 * ((1 / 2) * (c / 2 / 2) ^ (-(3 / 2) : ℝ))
      have hK0 : 0 ≤ K := by positivity
      have hpt' : ∀ t ∈ I c, ‖-(c : ℂ) * ((f t - f c) / ((t : ℂ) - c))‖ ≤ c * K := by
        intro t ht
        simp only [hI, mem_Icc] at ht
        by_cases htc : t = c
        · subst htc; simp only [sub_self, zero_div, mul_zero, norm_zero]; positivity
        · have hd := norm_carlsonRootProduct_inv_sub_le (x := x) (y := y) (z := z) hT (by linarith)
            (by linarith) (by linarith) ht.1 (by linarith : c / 2 ≤ c)
          have hne : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr htc)
          rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hc0.le, norm_div,
            show (t : ℂ) - c = ((t - c : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ hc0.le
          rw [div_le_iff₀ hne]
          exact hd
      refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hpt').trans (le_of_eq ?_)
      rw [Real.volume_real_Icc_of_le (by linarith)]
      simp only [hB, K]
      ring_nf
    have hBlim : Tendsto B atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul 24
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with c hc
      simp only [hB, Function.comp_apply, id]
      set u := c / 4 with hu
      have hu0 : 0 < u := by positivity
      have hcu : c = 4 * u := by rw [hu]; ring
      have e1 : (u ^ (-(1 / 2) : ℝ)) ^ 2 = u⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num [Real.rpow_neg_one]
      have e2 : u ^ (-(3 / 2) : ℝ) = u ^ (-(1 / 2) : ℝ) * u⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hu0]; norm_num
      rw [e1, e2, hcu]
      field_simp
      ring
    refine squeeze_zero_norm' ?_ hBlim
    filter_upwards [eventually_ge_atTop (4 * R + 1)] with c hc
    exact hbd c hc
  have hRF : 3 * symmetricEllipticRF x y z = (3 / 2) * ((∫ t in Ioi 0, f t) + 0) := by
    rw [symmetricEllipticRF, add_zero]; ring
  rw [hRF]
  refine ((hHlim.add hMlim).const_mul (3 / 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  exact (hdec c hc).symm

/-- DLMF 19.20.12 when `y, z` lie in the slit plane and `x` is in the slit plane or zero. -/
private theorem tendsto_mul_symmetricEllipticRJ_of_mem {x y z : ℂ} (hx : x ∈ slitPlane ∨ x = 0)
    (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    Tendsto (fun p : ℝ => (p : ℂ) * symmetricEllipticRJ x y z p) atTop
        (𝓝 (3 * symmetricEllipticRF x y z)) ∧
      Tendsto (fun p : ℝ => (p : ℂ) * symmetricEllipticRJ x y z p) atBot
        (𝓝 (3 * symmetricEllipticRF x y z)) := by
  constructor
  · set f : ℝ → ℂ := fun t => (carlsonRootProduct x y z t)⁻¹ with hfdef
    have hf : IntegrableOn f (Ioi 0) := integrableOn_symmetricEllipticRF_integrand hx hy hz
    have hRJ : ∀ p : ℝ, 0 < p → (p : ℂ) * symmetricEllipticRJ x y z p =
        (3 / 2) * ∫ t in Ioi 0, f t * ((p : ℂ) / ((t : ℂ) + p)) := by
      intro p hp
      have hn : ¬ IsNegReal (p : ℂ) := fun h => by have := h.2; simp at this; linarith
      simp only [symmetricEllipticRJ, hn, ↓reduceIte]
      rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [hfdef, mul_inv]
      ring
    have hlim : Tendsto (fun p : ℝ => ∫ t in Ioi 0, f t * ((p : ℂ) / ((t : ℂ) + p))) atTop
        (𝓝 (∫ t in Ioi 0, f t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
        (Filter.Eventually.of_forall fun p => hf.aestronglyMeasurable.mul
          (by fun_prop : Measurable fun t : ℝ => (p : ℂ) / ((t : ℂ) + p)).aestronglyMeasurable)
        ?_ hf.norm ?_
      · filter_upwards [eventually_gt_atTop 0] with p hp
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        rw [norm_mul, show (p : ℂ) / ((t : ℂ) + p) = ((p / (t + p) : ℝ) : ℂ) by push_cast; rfl,
          norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by linarith)).mpr (by linarith))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := ht
        have h1 : Tendsto (fun p : ℝ => p / (t + p)) atTop (𝓝 1) := by
          have h2 : Tendsto (fun p : ℝ => (1 + t / p)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀
              (by norm_num)
          rw [add_zero, inv_one] at h2
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with p hp
          field_simp
          ring
        have h3 := ((continuous_ofReal.tendsto 1).comp h1).const_mul (f t)
        rw [ofReal_one, mul_one] at h3
        refine h3.congr' (Filter.Eventually.of_forall fun p => ?_)
        simp only [Function.comp_apply]
        push_cast
        rfl
    have hRF : 3 * symmetricEllipticRF x y z = (3 / 2) * ∫ t in Ioi 0, f t := by
      rw [symmetricEllipticRF]; ring
    rw [hRF]
    refine (hlim.const_mul (3 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact (hRJ p hp).symm
  · refine ((tendsto_neg_mul_symmetricEllipticRJ_neg hx hy hz).comp
        tendsto_neg_atBot_atTop).congr ?_
    intro p
    simp only [Function.comp_apply, neg_neg]

/-- DLMF 19.20.12: `lim_{p→±∞} p R_J(x, y, z, p) = 3 R_F(x, y, z)` (real `p`; for `p < 0` the
principal value), `x, y, z` in the domain of §19.16(i). -/
@[dlmf 19.20.E12]
theorem tendsto_mul_symmetricEllipticRJ {x y z : ℂ} (h : CarlsonRFDomain x y z) :
    Tendsto (fun p : ℝ => (p : ℂ) * symmetricEllipticRJ x y z p) atTop
        (𝓝 (3 * symmetricEllipticRF x y z)) ∧
      Tendsto (fun p : ℝ => (p : ℂ) * symmetricEllipticRJ x y z p) atBot
          (𝓝 (3 * symmetricEllipticRF x y z)) := by
  obtain ⟨hx, hy, hz, hx0, hy0⟩ := h
  have mem : ∀ {w : ℂ}, IsCarlsonArgument w → w ≠ 0 → w ∈ slitPlane := fun hw hw0 =>
    hw.resolve_right hw0
  by_cases hxz : x = 0
  · obtain ⟨hy', hz'⟩ := hx0 hxz
    exact tendsto_mul_symmetricEllipticRJ_of_mem (Or.inr hxz) (mem hy hy') (mem hz hz')
  have hxs := mem hx hxz
  by_cases hyz : y = 0
  · have H := tendsto_mul_symmetricEllipticRJ_of_mem (Or.inr hyz) hxs (mem hz (hy0 hyz))
    have e1 : ∀ p : ℂ, symmetricEllipticRJ y x z p = symmetricEllipticRJ x y z p := fun p =>
      symmetricEllipticRJ_comm_left _ _ _ _
    simpa only [e1, symmetricEllipticRF_comm_left] using H
  have hys := mem hy hyz
  by_cases hzz : z = 0
  · have H := tendsto_mul_symmetricEllipticRJ_of_mem (x := z) (y := x) (z := y) (Or.inr hzz) hxs hys
    have e1 : ∀ p : ℂ, symmetricEllipticRJ z x y p = symmetricEllipticRJ x y z p := fun p => by
      rw [symmetricEllipticRJ_comm_left, symmetricEllipticRJ_comm_right]
    have e2 : symmetricEllipticRF z x y = symmetricEllipticRF x y z := by
      rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
    simpa only [e1, e2] using H
  exact tendsto_mul_symmetricEllipticRJ_of_mem (Or.inl hxs) hys (mem hz hzz)

/-- Positive real homogeneity of `R_C`, including a zero first argument. -/
private lemma symmetricEllipticRC_mul_ofReal_nonneg {l x y : ℝ} (hl : 0 < l)
    (hx : 0 ≤ x) (hy : 0 < y) :
    symmetricEllipticRC ((l * x : ℝ) : ℂ) ((l * y : ℝ) : ℂ) =
      (Real.sqrt l : ℂ)⁻¹ * symmetricEllipticRC x y := by
  have hpow (r : ℝ) (hr : 0 ≤ r) : (r : ℂ) ^ (-1 / 2 : ℂ) = (Real.sqrt r : ℂ)⁻¹ := by
    rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring, cpow_neg, Carlson.ofReal_cpow_half hr]
  have hy' := not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hy)
  have hly' := not_isNegReal_of_mem_slitPlane (ofReal_mem_slitPlane.mpr (mul_pos hl hy))
  rw [symmetricEllipticRC_eq_symmetricEllipticRF _ hly',
    symmetricEllipticRC_eq_symmetricEllipticRF _ hy']
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp only [mul_zero, ofReal_zero]
    rw [symmetricEllipticRF_zero_self (ofReal_mem_slitPlane.mpr (mul_pos hl hy)),
      symmetricEllipticRF_zero_self (ofReal_mem_slitPlane.mpr hy),
      hpow _ (mul_pos hl hy).le, hpow _ hy.le, Real.sqrt_mul hl.le, ofReal_mul, mul_inv]
    ring
  · have H := symmetricEllipticRF_smul hl (ofReal_mem_slitPlane.mpr hx)
      (ofReal_mem_slitPlane.mpr hy) (ofReal_mem_slitPlane.mpr hy)
    rw [hpow _ hl.le] at H
    simpa only [ofReal_mul] using H

/-- DLMF 19.20.13: `2(p - x) R_J(x, y, z, p) = 3 R_F(x, y, z) - 3√x R_C(yz, p²)` for
`p = x ± √((y - x)(z - x))`; real `x ≥ 0`, `y, z > 0` with `(y - x)(z - x) ≥ 0` and `p ≠ 0`
(principal value when `p < 0`; `x, y, z` may be permuted). -/
@[dlmf 19.20.E13]
theorem symmetricEllipticRJ_special_p {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : 0 ≤ (y - x) * (z - x)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : x + s * Real.sqrt ((y - x) * (z - x)) ≠ 0) :
    let p : ℝ := x + s * Real.sqrt ((y - x) * (z - x))
    2 * ((p : ℂ) - x) * symmetricEllipticRJ x y z p =
      3 * symmetricEllipticRF x y z - 3 * (x : ℂ) ^ (1 / 2 : ℂ) *
          symmetricEllipticRC (y * z) ((p : ℂ) ^ 2) := by
  intro p
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hrel : (p - x) * (p - x) = (y - x) * (z - x) := by
    rw [← pow_two]
    dsimp [p]
    rw [add_sub_cancel_left, mul_pow, hs2, Real.sq_sqrt hxyz, one_mul]
  rcases hx.eq_or_lt with hx0 | hx0
  · subst x
    have H := mul_symmetricEllipticRJ_zero_add_mul hy hz hp
      (show p * p = y * z by simpa only [sub_zero] using hrel)
    simp only [ofReal_zero, sub_zero, zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0),
      mul_zero, zero_mul, sub_zero]
    dsimp only [p] at H ⊢
    push_cast at H ⊢
    linear_combination H
  · have H := symmetricEllipticRJ_change_parameter' hx0 hy.le hz.le (fun h => (hy.ne' h).elim)
      hp hp hrel
    have Hscale := symmetricEllipticRC_mul_ofReal_nonneg (l := x) hx0
      (x := y * z / x) (by positivity) (y := p ^ 2 / x)
      (div_pos (sq_pos_of_ne_zero hp) hx0)
    have e1 : x * (y * z / x) = y * z := by field_simp [hx0.ne']
    have e2 : x * (p ^ 2 / x) = p ^ 2 := by field_simp [hx0.ne']
    rw [e1, e2] at Hscale
    have hroot : (Real.sqrt x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx0).ne'
    have hRC : symmetricEllipticRC (y * z / x : ℝ) (p * p / x : ℝ) =
        (Real.sqrt x : ℂ) * symmetricEllipticRC (y * z : ℝ) ((p : ℂ) ^ 2) := by
      rw [show p * p = p ^ 2 by ring]
      have e : symmetricEllipticRC (y * z / x : ℝ) (p ^ 2 / x : ℝ) =
          (Real.sqrt x : ℂ) * symmetricEllipticRC (y * z : ℝ) ((p ^ 2 : ℝ) : ℂ) := by
        calc
          _ = (Real.sqrt x : ℂ) * ((Real.sqrt x : ℂ)⁻¹ *
              symmetricEllipticRC (y * z / x : ℝ) (p ^ 2 / x : ℝ)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hroot, one_mul]
          _ = _ := congrArg (fun w : ℂ => (Real.sqrt x : ℂ) * w) Hscale.symm
      simpa only [ofReal_pow] using e
    rw [hRC] at H
    rw [Carlson.ofReal_cpow_half hx0.le]
    dsimp only [p] at H ⊢
    push_cast at H ⊢
    linear_combination H

/-- DLMF 19.20.14 with 19.20.15: the Cauchy principal value of `R_J`. For `0 ≤ x < y < z`,
`q > 0` and `p = (z(x + y + q) - xy)/(z + q)`,
`(q + z) R_J(x, y, z, -q) = (p - z) R_J(x, y, z, p) - 3 R_F(x, y, z)
  + 3 (xyz/(xy + pq))^{1/2} R_C(xy + pq, pq)`. -/
@[dlmf 19.20.E14, dlmf 19.20.E15]
theorem symmetricEllipticRJ_principalValue {x y z q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hq : 0 < q) :
    let p : ℝ := (z * (x + y + q) - x * y) / (z + q)
    ((q + z : ℝ) : ℂ) * symmetricEllipticRJ x y z (-q : ℝ) =
      ((p - z : ℝ) : ℂ) * symmetricEllipticRJ x y z p - 3 * symmetricEllipticRF x y z +
        3 * (Real.sqrt (x * y * z / (x * y + p * q)) : ℂ) *
          symmetricEllipticRC (x * y + p * q : ℝ) (p * q : ℝ) := by
  intro p
  have hy : 0 < y := lt_of_le_of_lt hx hxy
  have hz : 0 < z := hy.trans hyz
  have hzq : 0 < z + q := by positivity
  have hyp : y < p := by
    dsimp [p]
    rw [lt_div_iff₀ hzq]
    nlinarith [mul_pos (sub_pos.mpr hyz) (show 0 < x + q by positivity)]
  have hp : 0 < p := hy.trans hyp
  have hrel : (-q - z) * (p - z) = (x - z) * (y - z) := by
    dsimp [p]
    field_simp [hzq.ne']
    ring
  have H := symmetricEllipticRJ_change_parameter' hz hx hy.le (fun _ => hy.ne')
    (neg_ne_zero.mpr hq.ne') hp.ne' hrel
  have hJ (r : ℝ) : symmetricEllipticRJ z x y r = symmetricEllipticRJ x y z r := by
    rw [symmetricEllipticRJ_comm_left, symmetricEllipticRJ_comm_right]
  have hF : symmetricEllipticRF z x y = symmetricEllipticRF x y z := by
    rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  rw [hJ, hJ, hF] at H
  have hη : -q * p / z < 0 := by
    have hqn : -q < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hqn hp) hz
  have hB : 0 < x * y + p * q := by positivity
  have HRC := (symmetricEllipticRC_of_neg hη (by positivity : 0 ≤ x * y / z)).1
  have e1 : x * y / z - (-q * p / z) = (x * y + p * q) / z := by ring
  have e2 : -(-q * p / z) = p * q / z := by ring
  have e3 : (x * y / z) / ((x * y + p * q) / z) = x * y / (x * y + p * q) := by
    field_simp [hz.ne', hB.ne']
  simp only [← ofReal_sub, ← ofReal_neg] at HRC
  rw [e1, e2, e3] at HRC
  have Hscale := symmetricEllipticRC_mul_ofReal_nonneg (l := z) hz
    (x := (x * y + p * q) / z) (by positivity) (y := p * q / z) (by positivity)
  have e4 : z * ((x * y + p * q) / z) = x * y + p * q := by field_simp [hz.ne']
  have e5 : z * (p * q / z) = p * q := by field_simp [hz.ne']
  rw [e4, e5] at Hscale
  have hroot : (Real.sqrt z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz).ne'
  have hscale : symmetricEllipticRC ((x * y + p * q) / z : ℝ) (p * q / z : ℝ) =
      (Real.sqrt z : ℂ) * symmetricEllipticRC (x * y + p * q : ℝ) (p * q : ℝ) := by
    calc
      _ = (Real.sqrt z : ℂ) * ((Real.sqrt z : ℂ)⁻¹ *
          symmetricEllipticRC ((x * y + p * q) / z : ℝ) (p * q / z : ℝ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hroot, one_mul]
      _ = _ := congrArg (fun w : ℂ => (Real.sqrt z : ℂ) * w) Hscale.symm
  rw [hscale] at HRC
  have hcoef : (Real.sqrt (x * y / (x * y + p * q)) : ℂ) * (Real.sqrt z : ℂ) =
      (Real.sqrt (x * y * z / (x * y + p * q)) : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity : 0 ≤ x * y / (x * y + p * q))]
    congr 2
    ring
  rw [← mul_assoc, hcoef] at HRC
  rw [HRC] at H
  push_cast at H ⊢
  linear_combination -H

/-- DLMF 19.20.16: `p = w y + (1 - w) z` with `w = (z - x)/(z + q) ∈ (0, 1)`, so that
`x < y < p < z` (`p` in a hyperbolic region). -/
@[dlmf 19.20.E16]
theorem symmetricEllipticRJ_principalValue_p {x y z q : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hq : 0 < q) :
    (z * (x + y + q) - x * y) / (z + q) =
        (z - x) / (z + q) * y + (1 - (z - x) / (z + q)) * z ∧
      0 < (z - x) / (z + q) ∧ (z - x) / (z + q) < 1 := by
  have hzq : 0 < z + q := by linarith
  refine ⟨by field_simp; ring, div_pos (by linarith) hzq, (div_lt_one hzq).mpr (by linarith)⟩

/-- DLMF 19.20.17: the complete case `x = 0` of (19.20.14): for `0 < y < z`, `q > 0`,
`p = z(y + q)/(z + q)`, `(q + z) R_J(0, y, z, -q) = (p - z) R_J(0, y, z, p) - 3 R_F(0, y, z)`. -/
@[dlmf 19.20.E17]
theorem symmetricEllipticRJ_principalValue_complete {y z q : ℝ} (hy : 0 < y)
    (hyz : y < z) (hq : 0 < q) :
    let p : ℝ := z * (y + q) / (z + q)
    ((q + z : ℝ) : ℂ) * symmetricEllipticRJ 0 y z (-q : ℝ) =
      ((p - z : ℝ) : ℂ) * symmetricEllipticRJ 0 y z p - 3 * symmetricEllipticRF 0 y z := by
  intro p
  have hz : 0 < z := hy.trans hyz
  have hp : 0 < p := by dsimp [p]; positivity
  have hrel : (-q - z) * (p - z) = (0 - z) * (y - z) := by
    dsimp [p]
    field_simp [show z + q ≠ 0 by positivity]
    ring
  have H := symmetricEllipticRJ_change_parameter' hz (y := 0) le_rfl hy.le
    (fun _ => hy.ne') (neg_ne_zero.mpr hq.ne') hp.ne' hrel
  have hJ (r : ℝ) : symmetricEllipticRJ z 0 y r = symmetricEllipticRJ 0 y z r := by
    rw [symmetricEllipticRJ_comm_left, symmetricEllipticRJ_comm_right]
  have hF : symmetricEllipticRF z 0 y = symmetricEllipticRF 0 y z := by
    rw [symmetricEllipticRF_comm_left, symmetricEllipticRF_comm_right]
  simp only [ofReal_zero] at H
  rw [hJ, hJ, hF] at H
  have hη : -q * p / z < 0 := by
    have hqn : -q < 0 := by linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hqn hp) hz
  have hRC : symmetricEllipticRC 0 ((-q * p / z : ℝ) : ℂ) = 0 := by
    simpa only [zero_div, Real.sqrt_zero, ofReal_zero, zero_mul] using
      (symmetricEllipticRC_of_neg hη (x := 0) le_rfl).1
  simp only [zero_mul, zero_div, ofReal_zero, hRC, mul_zero, sub_zero] at H
  push_cast at H ⊢
  linear_combination -H

end DLMF.EllipticIntegrals
