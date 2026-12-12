/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.Reduction
import DLMF.EllipticIntegrals.Symmetric
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import Mathlib.Analysis.Calculus.Darboux

/-!
# The quadratic-pair reduction (19.29.20)

The substitution `u = U(t)` of (19.29.19) with base point `a > 0`, the boundary term
`t a / U(t)`, and the limit `a ↓ y`, giving `quadratic_second_reduction`, the statement of
DLMF 19.29.20.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals.SymmetricReduction.QuadraticSecond

/-- The derivative of `t ↦ U(t)` of (19.29.19) (`U = quadraticPairU a₁ b₁ a₂ b₂ t a`). -/
noncomputable def derivU (a₁ b₁ a₂ b₂ a t : ℝ) : ℝ :=
  ((√((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) +
      a * ((2 * b₁ * t * (a₂ + b₂ * t ^ 2) + 2 * b₂ * t * (a₁ + b₁ * t ^ 2)) /
        (2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))) * (t ^ 2 - a ^ 2) -
    (t * √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) +
      a * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) * (2 * t)) / (t ^ 2 - a ^ 2) ^ 2

/-- For `t² ≠ a²` and positive product of the two quadratics at `t`, the derivative of `U(t,a)` in
its first argument is `derivU`. -/
lemma hasDerivAt_quadraticPairU {a₁ b₁ a₂ b₂ a t : ℝ} (hd : t ^ 2 - a ^ 2 ≠ 0)
    (hR : 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) :
    HasDerivAt (fun s => quadraticPairU a₁ b₁ a₂ b₂ s a) (derivU a₁ b₁ a₂ b₂ a t) t := by
  have hRd : HasDerivAt (fun s => (a₁ + b₁ * s ^ 2) * (a₂ + b₂ * s ^ 2))
      (2 * b₁ * t * (a₂ + b₂ * t ^ 2) + 2 * b₂ * t * (a₁ + b₁ * t ^ 2)) t := by
    have h1 := ((hasDerivAt_pow 2 t).const_mul b₁).const_add a₁
    have h2 := ((hasDerivAt_pow 2 t).const_mul b₂).const_add a₂
    convert h1.mul h2 using 1
    simp; ring
  have hN := ((hasDerivAt_id t).mul_const (√((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)))).add
    ((hRd.sqrt hR.ne').const_mul a)
  have hD := (hasDerivAt_pow 2 t).sub_const (a ^ 2)
  convert hN.div hD hd using 1
  · funext s; simp [quadraticPairU]
  · simp only [derivU, id, Pi.add_apply]; ring

/-- `U'² Q₁ Q₂ = (U² + a₁ b₂)(U² + a₂ b₁)`. -/
lemma derivU_sq {a₁ b₁ a₂ b₂ a t : ℝ} (hd : t ^ 2 - a ^ 2 ≠ 0)
    (hR : 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))
    (hRa : 0 ≤ (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) :
    derivU a₁ b₁ a₂ b₂ a t ^ 2 * ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) =
      (quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2 + a₁ * b₂) *
        (quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2 + a₂ * b₁) := by
  have hP := Real.sq_sqrt hR.le
  have hp := Real.sq_sqrt hRa
  have hP0 := (Real.sqrt_pos.mpr hR).ne'
  unfold derivU quadraticPairU
  generalize √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) = P at *
  generalize √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) = p at *
  have e1 : P ^ 2 - (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) = 0 := by rw [hP]; ring
  have e2 : p ^ 2 - (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2) = 0 := by rw [hp]; ring
  rw [← hP, ← sub_eq_zero]
  have key : ((((p + a * ((2 * b₁ * t * (a₂ + b₂ * t ^ 2) + 2 * b₂ * t * (a₁ + b₁ * t ^ 2)) /
        (2 * P))) * (t ^ 2 - a ^ 2) - (t * p + a * P) * (2 * t)) / (t ^ 2 - a ^ 2) ^ 2) ^ 2 *
      P ^ 2 -
      (((t * p + a * P) / (t ^ 2 - a ^ 2)) ^ 2 + a₁ * b₂) *
        (((t * p + a * P) / (t ^ 2 - a ^ 2)) ^ 2 + a₂ * b₁)) =
      ((-P^2*a^4 + 4*P^2*a^2*t^2 + 4*P*a*p*t^3 - a^6*a₁*b₂ - a^6*a₂*b₁ - a^4*a₁*a₂ +
        5*a^4*a₁*b₂*t^2 + 5*a^4*a₂*b₁*t^2 + 7*a^4*b₁*b₂*t^4 + a^4*p^2 + 4*a^2*a₁*a₂*t^2 -
        a^2*a₁*b₂*t^4 - a^2*a₂*b₁*t^4 - 4*a^2*b₁*b₂*t^6 - 4*a^2*p^2*t^2 + p^2*t^4) *
          (P ^ 2 - (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) +
        (-4*P*a*p*t^3 + a^4*a₁*a₂ - 4*a^2*a₁*a₂*t^2 - 3*a^2*a₁*b₂*t^4 - 3*a^2*a₂*b₁*t^4 -
          4*a^2*b₁*b₂*t^6 + b₁*b₂*t^8 - p^2*t^4) *
          (p ^ 2 - (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2))) / (t ^ 2 - a ^ 2) ^ 4 := by
    field_simp
    ring
  rw [key, e1, e2]
  simp

/-- `B(t) = t a / U(t)` has derivative `(t² - a₁ a₂ / U²) / √(Q₁ Q₂)`. -/
lemma derivB_eq {a₁ b₁ a₂ b₂ a t : ℝ} (hd : t ^ 2 - a ^ 2 ≠ 0)
    (hR : 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))
    (hRa : 0 ≤ (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) (hq : quadraticPairU a₁ b₁ a₂ b₂ t a ≠ 0) :
    (1 * a * quadraticPairU a₁ b₁ a₂ b₂ t a - t * a * derivU a₁ b₁ a₂ b₂ a t) /
        quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2 =
      (t ^ 2 - a₁ * a₂ / quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2) /
        √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) := by
  have hP := Real.sq_sqrt hR.le
  have hp := Real.sq_sqrt hRa
  have hP0 := (Real.sqrt_pos.mpr hR).ne'
  unfold derivU quadraticPairU at *
  generalize √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) = P at *
  generalize √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) = p at *
  have hn : P * a + p * t ≠ 0 := by
    intro h; apply hq; rw [show t * p + a * P = P * a + p * t by ring, h, zero_div]
  have e1 : P ^ 2 - (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) = 0 := by rw [hP]; ring
  have e2 : p ^ 2 - (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2) = 0 := by rw [hp]; ring
  rw [← sub_eq_zero]
  have key : (1 * a * ((t * p + a * P) / (t ^ 2 - a ^ 2)) - t * a *
      (((p + a * ((2 * b₁ * t * (a₂ + b₂ * t ^ 2) + 2 * b₂ * t * (a₁ + b₁ * t ^ 2)) /
        (2 * P))) * (t ^ 2 - a ^ 2) - (t * p + a * P) * (2 * t)) / (t ^ 2 - a ^ 2) ^ 2)) /
        ((t * p + a * P) / (t ^ 2 - a ^ 2)) ^ 2 -
      (t ^ 2 - a₁ * a₂ / ((t * p + a * P) / (t ^ 2 - a ^ 2)) ^ 2) / P =
      (a ^ 2 * (2 * t ^ 2 - a ^ 2) * (P ^ 2 - (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) -
        t ^ 4 * (p ^ 2 - (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2))) / (P * (P * a + p * t) ^ 2) := by
    have : t * p + a * P ≠ 0 := by rwa [show t * p + a * P = P * a + p * t by ring]
    rw [eq_div_iff (mul_ne_zero hP0 (pow_ne_zero 2 hn))]
    field_simp
    ring
  rw [key, e1, e2]
  simp

/-- `t ↦ U(t)` (base point `a > 0`) is continuous on `(a, ∞)`. -/
lemma continuousOn_quadraticPairU (a₁ b₁ a₂ b₂ : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => quadraticPairU a₁ b₁ a₂ b₂ t a) (Ioi a) := by
  have hN : Continuous fun t => t * √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) +
      a * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) := by fun_prop
  have hD : Continuous fun t : ℝ => t ^ 2 - a ^ 2 := by fun_prop
  refine (hN.continuousOn.div hD.continuousOn fun t ht => ?_).congr fun t _ => rfl
  have : a < t := ht
  nlinarith

/-- `U(t) → ∞` as `t → a⁺` (base point `a > 0`, `Q₁ Q₂ > 0` at `a`). -/
lemma tendsto_quadraticPairU {a₁ b₁ a₂ b₂ a : ℝ} (ha : 0 < a)
    (hRa : 0 < (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) :
    Tendsto (fun t => quadraticPairU a₁ b₁ a₂ b₂ t a) (𝓝[>] a) atTop := by
  have := Real.sqrt_pos.mpr hRa
  have hN : Tendsto (fun t => t * √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) +
      a * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (𝓝[>] a)
      (𝓝 (a * √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) +
        a * √((a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) a
  have hD : Tendsto (fun t : ℝ => t ^ 2 - a ^ 2) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t ^ 2 - a ^ 2) (𝓝 a) (𝓝 (a ^ 2 - a ^ 2)) :=
        Continuous.tendsto (by fun_prop) a
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : a < t := ht
      show 0 < t ^ 2 - a ^ 2
      nlinarith
  have := Tendsto.pos_mul_atTop (by positivity) hN hD.inv_tendsto_nhdsGT_zero
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp only [quadraticPairU, div_eq_mul_inv, Pi.inv_apply]

/-- The substitution `u = U(t)` of (19.29.19) with base point `a > 0` (both quadratics positive
on `[a, x)`), with a weight `ψ`:
`∫_a^x ψ(U(t)) dt/√(Q₁Q₂) = ∫_{U(x)}^∞ ψ(u) du/√((u² + a₁b₂)(u² + a₂b₁))`.
-/
lemma integral_comp_quadraticPairU {a₁ b₁ a₂ b₂ a x : ℝ} (ha : 0 < a) (hax : a < x)
    (hQ : ∀ s ∈ Ico a x, 0 < a₁ + b₁ * s ^ 2 ∧ 0 < a₂ + b₂ * s ^ 2) (ψ : ℝ → ℝ) :
    (IntegrableOn (fun t => ψ (quadraticPairU a₁ b₁ a₂ b₂ t a) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))) (Ioo a x) ↔
      IntegrableOn (fun u => ψ u / √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁)))
        (Ioi (quadraticPairU a₁ b₁ a₂ b₂ x a))) ∧
    ∫ t in Ioo a x, ψ (quadraticPairU a₁ b₁ a₂ b₂ t a) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      ∫ u in Ioi (quadraticPairU a₁ b₁ a₂ b₂ x a),
        ψ u / √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁)) := by
  set q := fun t => quadraticPairU a₁ b₁ a₂ b₂ t a
  have hR : ∀ t ∈ Ico a x, 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := fun t ht =>
    mul_pos (hQ t ht).1 (hQ t ht).2
  have hd : ∀ t ∈ Ioo a x, t ^ 2 - a ^ 2 ≠ 0 := fun t ht => by nlinarith [ht.1]
  have hRa := hR a ⟨le_rfl, hax⟩
  have hderiv : ∀ t ∈ Ioo a x, HasDerivAt q (derivU a₁ b₁ a₂ b₂ a t) t := fun t ht =>
    hasDerivAt_quadraticPairU (hd t ht) (hR t ⟨ht.1.le, ht.2⟩)
  have hargs : ∀ t ∈ Ioo a x, 0 < q t ^ 2 + a₁ * b₂ ∧ 0 < q t ^ 2 + a₂ * b₁ ∧ 0 < q t ^ 2 :=
    fun t ht => quadraticPairU_args_pos ha ht.1 fun s hs => hQ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hsq : ∀ t ∈ Ioo a x, derivU a₁ b₁ a₂ b₂ a t ^ 2 * ((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) =
      (q t ^ 2 + a₁ * b₂) * (q t ^ 2 + a₂ * b₁) := fun t ht =>
    derivU_sq (hd t ht) (hR t ⟨ht.1.le, ht.2⟩) hRa.le
  have hne : ∀ t ∈ Ioo a x, derivU a₁ b₁ a₂ b₂ a t ≠ 0 := fun t ht h => by
    have := hsq t ht
    rw [h] at this
    nlinarith [(hargs t ht).1, (hargs t ht).2.1]
  have hneg : ∀ t ∈ Ioo a x, derivU a₁ b₁ a₂ b₂ a t < 0 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a x)
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hne with h | h
    · exact h
    · exfalso
      have hmono : StrictMonoOn q (Ioo a x) := strictMonoOn_of_deriv_pos (convex_Ioo a x)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) fun t ht => by
          rw [interior_Ioo] at ht; rw [(hderiv t ht).deriv]; exact h t ht
      set m := (a + x) / 2
      have hm : m ∈ Ioo a x := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
      obtain ⟨s, hs1, hs2⟩ := (((tendsto_quadraticPairU ha hRa).eventually
        (eventually_gt_atTop (q m))).and (Ioo_mem_nhdsGT hm.1)).exists
      exact absurd (hmono ⟨hs2.1, hs2.2.trans hm.2⟩ hm hs2.2) (not_lt.mpr hs1.le)
  have hcont : ContinuousOn q (Ioc a x) :=
    (continuousOn_quadraticPairU a₁ b₁ a₂ b₂ ha).mono Ioc_subset_Ioi_self
  have hanti : StrictAntiOn q (Ioc a x) :=
    strictAntiOn_of_deriv_neg (convex_Ioc a x) hcont fun t ht => by
      rw [interior_Ioc] at ht; rw [(hderiv t ht).deriv]; exact hneg t ht
  have himage : q '' Ioo a x = Ioi (q x) := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hanti (Ioo_subset_Ioc_self ht) (right_mem_Ioc.mpr hax) ht.2
    · intro hv
      obtain ⟨t₀, ht₀v, ht₀⟩ := (((tendsto_quadraticPairU ha hRa).eventually
        (eventually_gt_atTop v)).and (Ioo_mem_nhdsGT hax)).exists
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' ht₀.2.le
        (hcont.mono fun s hs => ⟨ht₀.1.trans_le hs.1, hs.2⟩) ⟨le_of_lt hv, ht₀v.le⟩
      refine ⟨t, ⟨ht₀.1.trans_le ht.1, lt_of_le_of_ne ht.2 ?_⟩, htv⟩
      rintro rfl
      exact (ne_of_gt hv) htv.symm
  have hinj : InjOn q (Ioo a x) := hanti.injOn.mono Ioo_subset_Ioc_self
  have hpt : EqOn (fun t => |derivU a₁ b₁ a₂ b₂ a t| •
      (ψ (q t) / √((q t ^ 2 + a₁ * b₂) * (q t ^ 2 + a₂ * b₁))))
      (fun t => ψ (q t) * (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))) (Ioo a x) := by
    intro t ht
    have h1 := Real.sqrt_pos.mpr (hR t ⟨ht.1.le, ht.2⟩)
    have h3 := hneg t ht
    simp only [smul_eq_mul]
    rw [← hsq t ht, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_neg h3]
    generalize √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) = P at *
    generalize derivU a₁ b₁ a₂ b₂ a t = u at *
    have := h3.ne
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hinj]
    exact (integrableOn_congr_fun hpt measurableSet_Ioo).symm
  · rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hderiv t ht).hasDerivWithinAt) hinj]
    exact (setIntegral_congr_fun measurableSet_Ioo hpt).symm

/-- `r^{1/2} = √r` for real `r ≥ 0`. -/
lemma ofReal_cpow_half' {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hr]; push_cast; ring_nf

/-- `R_D` with the arguments of (19.29.20) as a real integral: for `q₀ > 0` with
`q₀² + α ≥ 0`, `q₀² + β ≥ 0`,
`(1/3) R_D(q₀² + α, q₀² + β, q₀²) = ∫_{q₀}^∞ du / (u² √((u² + α)(u² + β)))`. -/
lemma symmetricEllipticRD_eq_integral {q₀ α β : ℝ} (hq₀ : 0 < q₀) (hα : 0 ≤ q₀ ^ 2 + α)
    (hβ : 0 ≤ q₀ ^ 2 + β) :
    1 / 3 * symmetricEllipticRD (q₀ ^ 2 + α : ℝ) (q₀ ^ 2 + β : ℝ) (q₀ ^ 2 : ℝ) =
      ((∫ u in Ioi q₀, 1 / (u ^ 2 * √((u ^ 2 + α) * (u ^ 2 + β))) : ℝ) : ℂ) := by
  have hW : 0 < q₀ ^ 2 := by positivity
  have hneg : ¬ IsNegReal ((q₀ ^ 2 : ℝ) : ℂ) := fun h => by
    have := h.2; simp only [ofReal_re] at this; linarith
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (carlsonRootProduct ((q₀ ^ 2 + α : ℝ) : ℂ) ((q₀ ^ 2 + β : ℝ) : ℂ)
      ((q₀ ^ 2 : ℝ) : ℂ) t * ((t : ℂ) + ((q₀ ^ 2 : ℝ) : ℂ)))⁻¹ =
      (((1 / (√((t + q₀ ^ 2 + α) * (t + q₀ ^ 2 + β) * (t + q₀ ^ 2)) * (t + q₀ ^ 2))) : ℝ) :
        ℂ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    unfold carlsonRootProduct
    rw [show (t : ℂ) + ((q₀ ^ 2 + α : ℝ) : ℂ) = ((t + q₀ ^ 2 + α : ℝ) : ℂ) by push_cast; ring,
      show (t : ℂ) + ((q₀ ^ 2 + β : ℝ) : ℂ) = ((t + q₀ ^ 2 + β : ℝ) : ℂ) by push_cast; ring,
      show (t : ℂ) + ((q₀ ^ 2 : ℝ) : ℂ) = ((t + q₀ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_half' (by linarith), ofReal_cpow_half' (by linarith),
      ofReal_cpow_half' (by linarith), ← ofReal_mul, ← ofReal_mul,
      ← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      ← ofReal_mul, one_div,
      ofReal_inv]
  rw [symmetricEllipticRD_def, symmetricEllipticRJ_def]
  simp only [hneg, ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
  have himage : (fun u : ℝ => u ^ 2 - q₀ ^ 2) '' Ioi q₀ = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : q₀ < u := hu
      show 0 < u ^ 2 - q₀ ^ 2
      nlinarith
    · intro hs
      have hs0 : (0 : ℝ) < s := hs
      refine ⟨√(s + q₀ ^ 2), ?_, ?_⟩
      · show q₀ < √(s + q₀ ^ 2)
        rw [Real.lt_sqrt hq₀.le]; linarith
      · show √(s + q₀ ^ 2) ^ 2 - q₀ ^ 2 = s
        rw [Real.sq_sqrt (by positivity)]; ring
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi q₀)
    (f := fun u => u ^ 2 - q₀ ^ 2) (f' := fun u => 2 * u) measurableSet_Ioi
    (fun u _ => by
      simpa using ((hasDerivAt_pow 2 u).sub_const (q₀ ^ 2)).hasDerivWithinAt)
    (fun u hu v hv h => by
      have hu0 : 0 < u := hq₀.trans hu
      have hv0 : 0 < v := hq₀.trans hv
      have : u ^ 2 = v ^ 2 := by simpa using h
      exact (pow_left_inj₀ hu0.le hv0.le two_ne_zero).mp this)
    (fun t => 1 / (√((t + q₀ ^ 2 + α) * (t + q₀ ^ 2 + β) * (t + q₀ ^ 2)) * (t + q₀ ^ 2)))
  rw [himage] at hsub
  rw [hsub]
  have key : (∫ u in Ioi q₀, |2 * u| •
      (1 / (√((u ^ 2 - q₀ ^ 2 + q₀ ^ 2 + α) * (u ^ 2 - q₀ ^ 2 + q₀ ^ 2 + β) *
        (u ^ 2 - q₀ ^ 2 + q₀ ^ 2)) * (u ^ 2 - q₀ ^ 2 + q₀ ^ 2)))) =
      2 * ∫ u in Ioi q₀, 1 / (u ^ 2 * √((u ^ 2 + α) * (u ^ 2 + β))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hqu : q₀ < u := hu
    have hu0 : 0 < u := hq₀.trans hu
    have hu2 : q₀ ^ 2 < u ^ 2 := by nlinarith
    simp only [smul_eq_mul, sub_add_cancel]
    rw [abs_of_pos (by positivity), Real.sqrt_mul (mul_nonneg (by linarith) (by linarith)),
      Real.sqrt_sq hu0.le]
    have : 0 < √((u ^ 2 + α) * (u ^ 2 + β)) :=
      Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    field_simp
  rw [key]
  push_cast
  ring

/-- `U(t) > 0` for `0 < a < t` when `Q₁ Q₂ > 0` at `a` and `≥ 0` at `t`. -/
lemma quadraticPairU_pos {a₁ b₁ a₂ b₂ a t : ℝ} (ha : 0 < a) (hat : a < t)
    (hRa : 0 < (a₁ + b₁ * a ^ 2) * (a₂ + b₂ * a ^ 2)) :
    0 < quadraticPairU a₁ b₁ a₂ b₂ t a := by
  have := Real.sqrt_pos.mpr hRa
  have ht : 0 < t := ha.trans hat
  have : 0 < t ^ 2 - a ^ 2 := by nlinarith
  unfold quadraticPairU
  exact div_pos (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) this

/-- (19.29.20) with base point `a > 0` and both quadratics positive on `[a, x)`:
`∫_a^x t² dt/√(Q₁Q₂) = a₁ a₂ ∫_{U}^∞ du/(u² √((u² + a₁b₂)(u² + a₂b₁))) + x a / U`,
`U = U(x)`; the `u`-integrand is integrable. -/
lemma integral_sq_div_base {a₁ b₁ a₂ b₂ a x : ℝ} (ha : 0 < a) (hax : a < x)
    (hQ : ∀ s ∈ Ico a x, 0 < a₁ + b₁ * s ^ 2 ∧ 0 < a₂ + b₂ * s ^ 2)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo a x)) :
    IntegrableOn (fun u => 1 / (u ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))))
        (Ioi (quadraticPairU a₁ b₁ a₂ b₂ x a)) ∧
    ∫ t in Ioo a x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) =
      a₁ * a₂ * (∫ u in Ioi (quadraticPairU a₁ b₁ a₂ b₂ x a),
        1 / (u ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁)))) +
      x * a / quadraticPairU a₁ b₁ a₂ b₂ x a := by
  obtain ⟨hiff1, -⟩ := integral_comp_quadraticPairU ha hax hQ (fun _ => 1)
  obtain ⟨hiff2, heq2⟩ := integral_comp_quadraticPairU ha hax hQ (fun u => 1 / u ^ 2)
  set q := fun t => quadraticPairU a₁ b₁ a₂ b₂ t a with hq_def
  have hR : ∀ t ∈ Ico a x, 0 < (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := fun t ht =>
    mul_pos (hQ t ht).1 (hQ t ht).2
  have hRa := hR a ⟨le_rfl, hax⟩
  have hqx : 0 < q x := quadraticPairU_pos ha hax hRa
  have hqpos : ∀ t ∈ Ioc a x, 0 < q t := fun t ht => quadraticPairU_pos ha ht.1 hRa
  have hFc : ContinuousOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo a x) := by
    refine continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (by fun_prop))
      fun t ht => (Real.sqrt_pos.mpr (hR t ⟨ht.1.le, ht.2⟩)).ne'
  -- `F` is integrable on `(a, x)`
  have hFi : IntegrableOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo a x) := by
    refine (hint.const_mul (1 / a ^ 2)).mono' (hFc.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_))
    have hF0 : 0 ≤ (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) :=
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    have ht2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
    rw [show 1 / a ^ 2 * (t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      t ^ 2 / a ^ 2 * (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) by ring]
    exact le_mul_of_one_le_left (div_nonneg zero_le_one (Real.sqrt_nonneg _))
      ((one_le_div (by positivity)).mpr ht2)
  have hG1 := hiff1.mp (hFi.congr_fun (fun t _ => by ring)
    measurableSet_Ioo)
  -- the `u`-integrand of `R_D`
  have hK : IntegrableOn (fun u => 1 / (u ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))))
      (Ioi (q x)) := by
    refine (hG1.const_mul (1 / q x ^ 2)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    · exact (Measurable.aestronglyMeasurable (by fun_prop))
    · have hu : q x < u := hu
      have hS := Real.sqrt_nonneg ((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))
      have hu2 : q x ^ 2 ≤ u ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases hS.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [show 1 / q x ^ 2 * (1 / √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))) =
          1 / (q x ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))) by ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hK' := hiff2.mpr (by
    refine hK.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only; ring)
  -- the boundary term
  set B := fun t => t * a / q t with hB_def
  have hderiv : ∀ t ∈ Ioo a x,
      HasDerivAt B ((t ^ 2 - a₁ * a₂ / q t ^ 2) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))) t := by
    intro t ht
    have hd : t ^ 2 - a ^ 2 ≠ 0 := by nlinarith [ht.1]
    have hqt := (hqpos t ⟨ht.1, ht.2.le⟩).ne'
    have H := ((hasDerivAt_id t).mul_const a).div (hasDerivAt_quadraticPairU hd
      (hR t ⟨ht.1.le, ht.2⟩)) hqt
    convert H using 1
    · funext s; rfl
    · simp only [id]
      rw [derivB_eq hd (hR t ⟨ht.1.le, ht.2⟩) hRa.le hqt]
      ring
  have hcont : ContinuousOn B (Icc a x) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | hat
    · rw [← h]
      have hlim : Tendsto B (𝓝[>] a) (𝓝 (B a)) := by
        have hB0 : B a = 0 := by
          simp only [hB_def, hq_def, quadraticPairU, sub_self, div_zero]
        rw [hB0]
        have h1 : Tendsto (fun s : ℝ => s * a) (𝓝[>] a) (𝓝 (a * a)) :=
          ((continuous_id.mul continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
        have h2 := h1.mul (tendsto_quadraticPairU ha hRa).inv_tendsto_atTop
        rw [mul_zero] at h2
        exact h2.congr fun s => by simp only [hB_def, hq_def, div_eq_mul_inv, Pi.inv_apply]
      exact ((continuousWithinAt_Ioi_iff_Ici.mp hlim).mono Icc_subset_Ici_self)
    · have hqt := (hqpos t ⟨hat, ht.2⟩).ne'
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuous_id.mul continuous_const).continuousAt.div
        ((continuousOn_quadraticPairU a₁ b₁ a₂ b₂ ha).continuousAt (Ioi_mem_nhds hat)) hqt
  have hBint : IntegrableOn (fun t => (t ^ 2 - a₁ * a₂ / q t ^ 2) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo a x) := by
    refine (hint.sub (hK'.const_mul (a₁ * a₂))).congr_fun (fun t _ => ?_) measurableSet_Ioo
    simp only [hq_def, Pi.sub_apply]; ring
  have hFTC : ∫ t in Ioo a x, (t ^ 2 - a₁ * a₂ / q t ^ 2) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      B x - B a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax.le hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mpr hBint)
  have hBa : B a = 0 := by simp only [hB_def, hq_def, quadraticPairU, sub_self, div_zero]
  refine ⟨hK, ?_⟩
  have hFTC' : ∫ t in Ioo a x, (t ^ 2 - a₁ * a₂ / q t ^ 2) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      x * a / q x := by
    rw [hFTC, hBa, sub_zero]
  have heq2' : ∫ t in Ioo a x, 1 / q t ^ 2 * (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      ∫ u in Ioi (q x), 1 / (u ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))) := by
    simp only [hq_def]
    rw [heq2]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by rw [div_div]
  have hsplit : ∫ t in Ioo a x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) =
      (∫ t in Ioo a x, (t ^ 2 - a₁ * a₂ / q t ^ 2) *
        (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)))) +
        a₁ * a₂ * ∫ t in Ioo a x, 1 / q t ^ 2 * (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) := by
    rw [← integral_const_mul, ← integral_add hBint (hK'.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [hq_def]; ring
  rw [hsplit, hFTC', heq2']
  ring

/-- `1/√(Q₁Q₂)` is integrable on `(a, x)`, `a > 0`, when `t²/√(Q₁Q₂)` is. -/
lemma integrableOn_inv_sqrt_of_sq {a₁ b₁ a₂ b₂ a x : ℝ} (ha : 0 < a)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo a x)) :
    IntegrableOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo a x) := by
  refine (hint.const_mul (1 / a ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_))
  have hF0 : 0 ≤ 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) :=
    div_nonneg zero_le_one (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hF0]
  have ht2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
  rw [show 1 / a ^ 2 * (t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
    t ^ 2 / a ^ 2 * (1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) by ring]
  exact le_mul_of_one_le_left hF0 ((one_le_div (by positivity)).mpr ht2)

/-- Monotonicity of `U(x)` in the base point: for `0 ≤ y < a' < a < x`, `U(x)` with base
point `a'` is at most `U(x)` with base point `a`. -/
lemma quadraticPairU_le {a₁ b₁ a₂ b₂ x y a a' : ℝ} (hy : 0 ≤ y) (hya' : y < a')
    (ha'a : a' < a) (hax : a < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x)) :
    quadraticPairU a₁ b₁ a₂ b₂ x a' ≤ quadraticPairU a₁ b₁ a₂ b₂ x a := by
  have ha' : 0 < a' := hy.trans_lt hya'
  have hFi := integrableOn_inv_sqrt_of_sq ha'
    (hint.mono_set (Ioo_subset_Ioo_left hya'.le) : IntegrableOn _ (Ioo a' x))
  obtain ⟨hi, he⟩ := integral_comp_quadraticPairU (ha'.trans ha'a) hax
    (fun s hs => hQ s ⟨hya'.trans (ha'a.trans_le hs.1), hs.2⟩) (fun _ => 1)
  obtain ⟨-, he'⟩ := integral_comp_quadraticPairU ha' (ha'a.trans hax)
    (fun s hs => hQ s ⟨hya'.trans_le hs.1, hs.2⟩) (fun _ => 1)
  refine le_of_not_gt fun hlt => ?_
  have hGi := hi.mp ((hFi.mono_set (Ioo_subset_Ioo_left ha'a.le)).congr_fun
    (fun t _ => by ring) measurableSet_Ioo)
  have h1 := setIntegral_mono_set hGi
    (ae_of_all _ fun v => div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (Eventually.of_forall (Ioi_subset_Ioi hlt.le))
  have hpos : 0 < ∫ t in Ioc a' a, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) := by
    rw [← intervalIntegral.integral_of_le ha'a.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) ha'a
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha'a.le]
      exact hFi.mono_set fun t ht => ⟨ht.1, ht.2.trans_lt hax⟩
    · obtain ⟨q1, q2⟩ := hQ t ⟨hya'.trans ht.1, ht.2.trans hax⟩
      exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos q1 q2))
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self)
    measurableSet_Ioo (hFi.mono_set fun t (ht : t ∈ Ioc a' a) => ⟨ht.1, ht.2.trans_lt hax⟩)
    (hFi.mono_set (Ioo_subset_Ioo_left ha'a.le))
  rw [Ioc_union_Ioo_eq_Ioo ha'a.le hax] at hsplit
  simp only [one_mul] at he he'
  linarith

/-- `U(x)²` with base point `a > 0` plus `a₁b₂` (resp. `a₂b₁`) is nonnegative. -/
lemma quadraticPairU_sq_add_nonneg {a₁ b₁ a₂ b₂ a x : ℝ} (ha : 0 < a) (hax : a < x)
    (hQ : ∀ s ∈ Ico a x, 0 < a₁ + b₁ * s ^ 2 ∧ 0 < a₂ + b₂ * s ^ 2) :
    0 ≤ quadraticPairU a₁ b₁ a₂ b₂ x a ^ 2 + a₁ * b₂ ∧
      0 ≤ quadraticPairU a₁ b₁ a₂ b₂ x a ^ 2 + a₂ * b₁ := by
  have hc : Tendsto (fun t => quadraticPairU a₁ b₁ a₂ b₂ t a) (𝓝[<] x)
      (𝓝 (quadraticPairU a₁ b₁ a₂ b₂ x a)) :=
    ((continuousOn_quadraticPairU a₁ b₁ a₂ b₂ ha).continuousAt
      (Ioi_mem_nhds (ha.trans_le le_rfl |>.trans_le le_rfl |> fun _ => hax))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] x, 0 < quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2 + a₁ * b₂ ∧
      0 < quadraticPairU a₁ b₁ a₂ b₂ t a ^ 2 + a₂ * b₁ := by
    filter_upwards [Ioo_mem_nhdsLT hax] with t ht
    obtain ⟨h1, h2, -⟩ := quadraticPairU_args_pos ha ht.1
      fun s hs => hQ s ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact ⟨h1, h2⟩
  exact ⟨ge_of_tendsto ((hc.pow 2).add_const _) (hev.mono fun t h => h.1.le),
    ge_of_tendsto ((hc.pow 2).add_const _) (hev.mono fun t h => h.2.le)⟩

/-- For `0 ≤ y < x` and two quadratics positive on `(y,x)`, the integrable second moment of their
reciprocal square-root product reduces to a Carlson `R_D` term and `xy/U` when `U ≠ 0`. -/
theorem quadratic_second_reduction {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x))
    (hU : quadraticPairU a₁ b₁ a₂ b₂ x y ≠ 0) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      1 / 3 * a₁ * a₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        ((x * y / quadraticPairU a₁ b₁ a₂ b₂ x y : ℝ) : ℂ) := by
  set k := fun u => 1 / (u ^ 2 * √((u ^ 2 + a₁ * b₂) * (u ^ 2 + a₂ * b₁))) with hk
  set I := fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))
  have hk0 : ∀ u, 0 ≤ k u := fun u => by
    simp only [hk]; exact div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  set a : ℕ → ℝ := fun n => y + (x - y) / ((n : ℝ) + 2) with ha_def
  have hya : ∀ n, y < a n := fun n => by
    have : 0 < x - y := sub_pos.mpr hxy
    simp only [ha_def]; have : 0 < (x - y) / ((n : ℝ) + 2) := by positivity
    linarith
  have hax : ∀ n, a n < x := fun n => by
    simp only [ha_def]
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : (x - y) / ((n : ℝ) + 2) < x - y := div_lt_self (sub_pos.mpr hxy) h2
    linarith
  have ha0 : ∀ n, 0 < a n := fun n => hy.trans_lt (hya n)
  have hanti_a : StrictAnti a := fun n m hnm => by
    simp only [ha_def, add_lt_add_iff_left]
    exact div_lt_div_of_pos_left (sub_pos.mpr hxy) (by positivity)
      (by exact_mod_cast (by omega : n + 2 < m + 2))
  have ha_lim : Tendsto a atTop (𝓝 y) := by
    have := (tendsto_const_nhds (x := x - y)).div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using this.const_add y
  have hQn : ∀ n, ∀ s ∈ Ico (a n) x, 0 < a₁ + b₁ * s ^ 2 ∧ 0 < a₂ + b₂ * s ^ 2 :=
    fun n s hs => hQ s ⟨(hya n).trans_le hs.1, hs.2⟩
  have hbase := fun n => integral_sq_div_base (ha0 n) (hax n) (hQn n)
    (hint.mono_set (Ioo_subset_Ioo_left (hya n).le))
  set u : ℕ → ℝ := fun n => quadraticPairU a₁ b₁ a₂ b₂ x (a n)
  set U₀ := quadraticPairU a₁ b₁ a₂ b₂ x y
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n =>
    quadraticPairU_le hy (hya (n + 1)) (hanti_a (Nat.lt_succ_self n)) (hax n) hQ hint
  have hcU : ContinuousAt (fun b => quadraticPairU a₁ b₁ a₂ b₂ x b) y := by
    have hN : Continuous fun b => x * √((a₁ + b₁ * b ^ 2) * (a₂ + b₂ * b ^ 2)) +
        b * √((a₁ + b₁ * x ^ 2) * (a₂ + b₂ * x ^ 2)) := by fun_prop
    have hD : Continuous fun b : ℝ => x ^ 2 - b ^ 2 := by fun_prop
    have hne : x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
    exact hN.continuousAt.div hD.continuousAt hne
  have hu_lim : Tendsto u atTop (𝓝 U₀) := hcU.tendsto.comp ha_lim
  have hu_ge : ∀ n, U₀ ≤ u n := fun n => hu_anti.le_of_tendsto hu_lim n
  have hu_pos : ∀ n, 0 < u n := fun n => quadraticPairU_pos (ha0 n) (hax n)
    (mul_pos (hQn n (a n) ⟨le_rfl, hax n⟩).1 (hQn n (a n) ⟨le_rfl, hax n⟩).2)
  have hU0 : 0 < U₀ := lt_of_le_of_ne (ge_of_tendsto' hu_lim fun n => (hu_pos n).le) hU.symm
  -- limits of the left side and of the boundary term
  have hrrI : ∀ n, (volume.restrict (Ioo y x)).restrict (Ioo (a n) x) =
      volume.restrict (Ioo (a n) x) := fun n => by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left (hya n).le)]
  have hlimI := (aecover_Ioo_of_Ioo (μ := volume) ha_lim tendsto_const_nhds
    (A := y) (B := x)).integral_tendsto_of_countably_generated hint
  simp only [hrrI] at hlimI
  have hlimB : Tendsto (fun n => x * a n / u n) atTop (𝓝 (x * y / U₀)) :=
    ((tendsto_const_nhds.mul ha_lim).div hu_lim hU0.ne')
  -- the identity at each base point
  have heqn : ∀ n, ∫ t in Ioo (a n) x, I t =
      a₁ * a₂ * (∫ v in Ioi (u n), k v) + x * a n / u n := fun n => (hbase n).2
  have hfinal : ∫ t in Ioo y x, I t = a₁ * a₂ * (∫ v in Ioi U₀, k v) + x * y / U₀ := by
    rcases eq_or_ne (a₁ * a₂) 0 with h0 | h0
    · simp only [h0, zero_mul, zero_add] at heqn ⊢
      exact tendsto_nhds_unique hlimI (hlimB.congr fun n => (heqn n).symm)
    · have hlimK : Tendsto (fun n => ∫ v in Ioi (u n), k v) atTop
          (𝓝 (((∫ t in Ioo y x, I t) - x * y / U₀) / (a₁ * a₂))) := by
        refine ((hlimI.sub hlimB).div_const (a₁ * a₂)).congr fun n => ?_
        rw [heqn n, add_sub_cancel_right, mul_div_cancel_left₀ _ h0]
      have hrrK : ∀ n, (volume.restrict (Ioi U₀)).restrict (Ioi (u n)) =
          volume.restrict (Ioi (u n)) := fun n => by
        rw [Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi (hu_ge n))]
      have hcovK : AECover (volume.restrict (Ioi U₀)) atTop fun n => Ioi (u n) :=
        aecover_Ioi_of_Ioi hu_lim
      set L := ((∫ t in Ioo y x, I t) - x * y / U₀) / (a₁ * a₂) with hL
      have hKint : IntegrableOn k (Ioi U₀) := by
        refine hcovK.integrable_of_integral_norm_bounded (L + 1) (fun n => ?_) ?_
        · rw [IntegrableOn, hrrK]; exact (hbase n).1
        · filter_upwards [hlimK.eventually (eventually_le_nhds (by linarith : L < L + 1))]
            with n hn
          rw [hrrK]
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hk0 _)] using hn
      have hconv := hcovK.integral_tendsto_of_countably_generated hKint
      simp only [hrrK] at hconv
      have hK := tendsto_nhds_unique hconv hlimK
      rw [hK, hL, mul_div_cancel₀ _ h0]; ring
  -- identify the right side
  obtain ⟨hα, hβ⟩ : 0 ≤ U₀ ^ 2 + a₁ * b₂ ∧ 0 ≤ U₀ ^ 2 + a₂ * b₁ := by
    have h := fun n => quadraticPairU_sq_add_nonneg (ha0 n) (hax n) (hQn n)
    exact ⟨ge_of_tendsto' ((hu_lim.pow 2).add_const _) fun n => (h n).1,
      ge_of_tendsto' ((hu_lim.pow 2).add_const _) fun n => (h n).2⟩
  have hRD := symmetricEllipticRD_eq_integral hU0 hα hβ
  rw [show (1 / 3 : ℂ) * a₁ * a₂ * symmetricEllipticRD (U₀ ^ 2 + a₁ * b₂ : ℝ)
      (U₀ ^ 2 + a₂ * b₁ : ℝ) (U₀ ^ 2 : ℝ) = a₁ * a₂ * (1 / 3 * symmetricEllipticRD
      (U₀ ^ 2 + a₁ * b₂ : ℝ) (U₀ ^ 2 + a₂ * b₁ : ℝ) (U₀ ^ 2 : ℝ)) by ring, hRD]
  have := congrArg (fun r : ℝ => (r : ℂ)) hfinal
  rw [this]
  push_cast
  ring

end DLMF.EllipticIntegrals.SymmetricReduction.QuadraticSecond

end
