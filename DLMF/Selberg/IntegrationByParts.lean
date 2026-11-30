/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Basic.Integrands
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Integration by parts for Selberg's integral (AAR §8.1)

This file proves integrability and symmetry properties of the Selberg integrand on the unit
cube and the one-variable integration by parts with the singular Vandermonde factor. Aomoto's
recurrence built on it is in `DLMF.Selberg.AomotoRecurrence`.

## Main results

* `selbergIntegrand_comp_perm`, `integral_unitCube_comp_perm`: symmetry of the integrand and of
  integrals over the unit cube under permutations of the variables.
* `integral_integrationByPartsD`: one-variable integration by parts.
* `integral_unitCube_ibp`: integration by parts in the zeroth coordinate.
* `integrableOn_mul_selbergIntegrand`, `integrableOn_mul_div_selbergIntegrand`: integrability
  of the integrand and of the cross terms.
-/

public section

open Complex MeasureTheory Set Filter

open scoped Real Topology

noncomputable section

namespace DLMF.Selberg

/-- The unit cube `[0,1]ⁿ` is measurable. -/
theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- `(x, y)` lies in `[0,1]ⁿ⁺¹` iff `x ∈ [0,1]` and `y ∈ [0,1]ⁿ`. -/
theorem cons_mem_unitCube {n : ℕ} {x : ℝ} {y : Fin n → ℝ} :
    (Fin.cons x y : Fin (n + 1) → ℝ) ∈ unitCube (n + 1) ↔ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ unitCube n := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- The inverse of `MeasurableEquiv.piFinSuccAbove _ 0` is `(x, y) ↦ Fin.cons x y`. -/
theorem piFinSuccAbove_zero_symm_apply {n : ℕ} (p : ℝ × (Fin n → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p = Fin.cons p.1 p.2 := by
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero']

/-- Under `(x, y) ↦ Fin.cons x y`, the cube `[0,1]ⁿ⁺¹` is the preimage of `[0,1] × [0,1]ⁿ`. -/
theorem piFinSuccAbove_zero_symm_preimage_unitCube {n : ℕ} :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
      (unitCube (n + 1)) = Icc (0 : ℝ) 1 ×ˢ unitCube n := by
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero', Set.mem_prod]
  exact cons_mem_unitCube

/-- Splitting off the zeroth coordinate. -/
theorem integral_unitCube_succ {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℂ)
    (hg : IntegrableOn g (unitCube (n + 1))) :
    ∫ t in unitCube (n + 1), g t = ∫ y in unitCube n, ∫ x in Icc (0 : ℝ) 1, g (Fin.cons x y) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hpre := piFinSuccAbove_zero_symm_preimage_unitCube (n := n)
  have hsymm := piFinSuccAbove_zero_symm_apply (n := n)
  have h1 : ∫ t in unitCube (n + 1), g t =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ unitCube n, g (Fin.cons p.1 p.2) := by
    rw [← hpre, ← e.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [hsymm]
  have hint : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ unitCube n) := by
    rw [← hpre]
    have := (e.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hg
    simpa only [Function.comp_def, hsymm] using this
  rw [Measure.volume_eq_prod] at h1 hint
  rw [h1, setIntegral_prod _ hint, integral_integral_swap]
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  exact hint

/-- The Selberg integrand is the product of the one-variable weights times the
Vandermonde factor. -/
theorem selbergIntegrand_eq (n : ℕ) (a b c : ℂ) (t : Fin n → ℝ) :
    selbergIntegrand n a b c t = (∏ i, selbergWeight a b (t i)) * vandermondeAbsPow n c t := rfl

/-- Splitting off the first coordinate: `Δ(x, y)^{2c} = ∏ⱼ |x - yⱼ|^{2c} · Δ(y)^{2c}`. -/
theorem vandermondeAbsPow_cons {n : ℕ} (c : ℂ) (x : ℝ) (y : Fin n → ℝ) :
    vandermondeAbsPow (n + 1) c (Fin.cons x y) =
      (∏ j : Fin n, ((|x - y j| : ℝ) : ℂ) ^ (2 * c)) * vandermondeAbsPow n c y := by
  simp only [vandermondeAbsPow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ]
  simp

/-- Splitting off the first coordinate of the Selberg integrand. -/
theorem selbergIntegrand_cons {n : ℕ} (a b c : ℂ) (x : ℝ) (y : Fin n → ℝ) :
    selbergIntegrand (n + 1) a b c (Fin.cons x y) =
      selbergWeight a b x * (∏ j : Fin n, ((|x - y j| : ℝ) : ℂ) ^ (2 * c)) *
        selbergIntegrand n a b c y := by
  rw [selbergIntegrand_eq, selbergIntegrand_eq, vandermondeAbsPow_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- For `x ≥ 0`, `x^{2c} = x^c · x^c`. -/
theorem ofReal_cpow_two_mul {x : ℝ} (hx : 0 ≤ x) (c : ℂ) :
    (x : ℂ) ^ (2 * c) = (x : ℂ) ^ c * (x : ℂ) ^ c := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp [Complex.zero_cpow hc, Complex.zero_cpow (mul_ne_zero two_ne_zero hc)]
  · rw [two_mul, Complex.cpow_add _ _ (by exact_mod_cast hx0)]

/-- Symmetric form of the Vandermonde factor, `∏_{i ≠ j} |tᵢ - tⱼ|^c`. -/
theorem vandermondeAbsPow_eq_sym (n : ℕ) (c : ℂ) (t : Fin n → ℝ) :
    vandermondeAbsPow n c t = ∏ i : Fin n, ∏ j : Fin n,
      if i ≠ j then ((|t i - t j| : ℝ) : ℂ) ^ c else 1 := by
  have hsplit : ∀ i j : Fin n, (if i ≠ j then ((|t i - t j| : ℝ) : ℂ) ^ c else 1) =
      (if i.val < j.val then ((|t i - t j| : ℝ) : ℂ) ^ c else 1) *
        (if j.val < i.val then ((|t i - t j| : ℝ) : ℂ) ^ c else 1) := by
    intro i j
    rcases lt_trichotomy i.val j.val with h | h | h
    · have : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_lt h)
      simp [h, this, Nat.lt_asymm h]
    · have : i = j := Fin.ext h
      subst this; simp
    · have : i ≠ j := Fin.ne_of_val_ne (Nat.ne_of_gt h)
      simp [h, this, Nat.lt_asymm h]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j =>
    if j.val < i.val then ((|t i - t j| : ℝ) : ℂ) ^ c else 1)]
  rw [vandermondeAbsPow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : i.val < j.val
  · simp only [h, ite_true]
    rw [abs_sub_comm (t j) (t i)]
    exact ofReal_cpow_two_mul (abs_nonneg _) c
  · simp [h]

/-- The Vandermonde factor `∏_{i<j} |tᵢ - tⱼ|^{2c}` is symmetric under permutations. -/
theorem vandermondeAbsPow_comp_perm (n : ℕ) (c : ℂ) (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    vandermondeAbsPow n c (t ∘ σ) = vandermondeAbsPow n c t := by
  rw [vandermondeAbsPow_eq_sym, vandermondeAbsPow_eq_sym]
  simp only [Function.comp_apply]
  rw [← Equiv.prod_comp σ (fun i => ∏ j : Fin n,
    if i ≠ j then ((|t i - t j| : ℝ) : ℂ) ^ c else 1)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp σ (fun j => if σ i ≠ j then ((|t (σ i) - t j| : ℝ) : ℂ) ^ c else 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [ne_eq, σ.injective.eq_iff]

/-- The Selberg integrand is symmetric under permutations of the variables. -/
theorem selbergIntegrand_comp_perm (n : ℕ) (a b c : ℂ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    selbergIntegrand n a b c (t ∘ σ) = selbergIntegrand n a b c t := by
  rw [selbergIntegrand_eq, selbergIntegrand_eq, vandermondeAbsPow_comp_perm]
  congr 1
  exact Equiv.prod_comp σ (fun i => selbergWeight a b (t i))

/-- The unit cube `[0,1]ⁿ` is invariant under permutations of the coordinates. -/
theorem comp_perm_mem_unitCube {n : ℕ} (t : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    t ∘ σ ∈ unitCube n ↔ t ∈ unitCube n := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

/-- Reindexing by `σ.symm` (`MeasurableEquiv.arrowCongr'`) is `t ↦ t ∘ σ`. -/
theorem arrowCongr'_perm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ) :
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) t = t ∘ σ := by
  ext i; simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

/-- The unit cube is its own preimage under reindexing by a permutation. -/
theorem arrowCongr'_perm_preimage_unitCube {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) ⁻¹' unitCube n = unitCube n := by
  ext t; simp only [Set.mem_preimage, arrowCongr'_perm_apply]; exact comp_perm_mem_unitCube t σ

/-- Integrals over the unit cube are invariant under permutations of the coordinates. -/
theorem integral_unitCube_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : (Fin n → ℝ) → ℂ) :
    ∫ t in unitCube n, g (t ∘ σ) = ∫ t in unitCube n, g t := by
  have e := volume_preserving_arrowCongr' (α₁ := Fin n) (α₂ := Fin n) σ.symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hT := arrowCongr'_perm_apply σ
  have hpre := arrowCongr'_perm_preimage_unitCube σ
  calc ∫ t in unitCube n, g (t ∘ σ)
      = ∫ t in (MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) ⁻¹' unitCube n,
          g ((MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)) t) := by
        rw [hpre]; simp only [hT]
    _ = ∫ t in unitCube n, g t :=
        e.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) _ _

/-- Integrability on the unit cube is preserved by permuting the variables. -/
theorem integrableOn_unitCube_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {g : (Fin n → ℝ) → ℂ}
    (hg : IntegrableOn g (unitCube n)) : IntegrableOn (fun t => g (t ∘ σ)) (unitCube n) := by
  have e := volume_preserving_arrowCongr' (α₁ := Fin n) (α₂ := Fin n) σ.symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hT := arrowCongr'_perm_apply σ
  have hpre := arrowCongr'_perm_preimage_unitCube σ
  have := (e.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mpr hg
  rw [hpre] at this
  simpa only [Function.comp_def, hT] using this

/-! ### One-variable integration by parts -/

/-- For `u ≠ 0`, `|u|^w = exp(w log u)` (with the real logarithm `log u = log |u|`). -/
theorem ofReal_abs_cpow_eq_exp {u : ℝ} (hu : u ≠ 0) (w : ℂ) :
    ((|u| : ℝ) : ℂ) ^ w = Complex.exp ((Real.log u : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast abs_ne_zero.mpr hu),
    ← Complex.ofReal_log (abs_nonneg u), Real.log_abs]

/-- For `x ≠ y`, the derivative of `x ↦ |x - y|^w` is `w/(x - y) · |x - y|^w`. -/
theorem hasDerivAt_abs_sub_cpow {x y : ℝ} (hxy : x ≠ y) (w : ℂ) :
    HasDerivAt (fun x : ℝ => ((|x - y| : ℝ) : ℂ) ^ w)
      (w / ((x : ℂ) - y) * ((|x - y| : ℝ) : ℂ) ^ w) x := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hev : (fun x : ℝ => ((|x - y| : ℝ) : ℂ) ^ w) =ᶠ[𝓝 x]
      fun x : ℝ => Complex.exp ((Real.log (x - y) : ℂ) * w) := by
    filter_upwards [(continuous_sub_right y).continuousAt.eventually_ne hne] with z hz
    exact ofReal_abs_cpow_eq_exp hz w
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x - y)) (1 / (x - y)) x := by
    simpa using ((hasDerivAt_id x).sub_const y).log hne
  have h := ((hlog.ofReal_comp).mul_const w).cexp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← ofReal_abs_cpow_eq_exp hne w]
  push_cast
  field_simp

/-- Logarithmic derivative of `∏ⱼ |x - yⱼ|^{2c}` off the points `yⱼ`. -/
theorem hasDerivAt_linearFactorAbsPow {n : ℕ} (y : Fin n → ℝ) (c : ℂ) {x : ℝ} (hx : ∀ j, x ≠ y j) :
    HasDerivAt (linearFactorAbsPow y c)
        ((∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) * linearFactorAbsPow y c x) x := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun j (x : ℝ) => ((|x - y j| : ℝ) : ℂ) ^ (2 * c))
    (fun j _ => hasDerivAt_abs_sub_cpow (hx j) (2 * c))
  refine h.congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, linearFactorAbsPow, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  ring

/-- `integrationByPartsD` is the derivative of `integrationByPartsF` on `(0,1)` away from the points
`yⱼ`. -/
theorem hasDerivAt_integrationByPartsF {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxy : ∀ j, x ≠ y j) : HasDerivAt (integrationByPartsF y α β c)
        (integrationByPartsD y α β c x) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ α) (α * (x : ℂ) ^ (α - 1)) x := by
    have := ((hasDerivAt_id (x : ℂ)).cpow_const (c := α)
      (by simpa using Complex.ofReal_mem_slitPlane.2 hx.1)).comp_ofReal
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => (1 - (x : ℂ)) ^ β) (-(β * (1 - (x : ℂ)) ^ (β - 1))) x := by
    have hs : (1 - (x : ℂ)) ∈ slitPlane := by
      have : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith [hx.2])
    have := (((hasDerivAt_id (x : ℂ)).const_sub 1).cpow_const (c := β) hs).comp_ofReal
    simpa using this
  have h := (h1.mul h2).mul (hasDerivAt_linearFactorAbsPow y c hxy)
  unfold integrationByPartsF
  refine h.congr_deriv ?_
  unfold integrationByPartsD
  simp only [Pi.mul_apply]
  ring

/-- For `y ∈ [0,1]ⁿ`, `x ∈ [0,1]` and `Re c ≥ 0`, `‖∏ⱼ |x - yⱼ|^{2c}‖ ≤ 1`. -/
theorem norm_linearFactorAbsPow_le {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ unitCube n) {c : ℂ}
    (hc : 0 ≤ c.re)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖linearFactorAbsPow y c x‖ ≤ 1 := by
  unfold linearFactorAbsPow
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have hyj := hy j (Set.mem_univ _)
  have hle : |x - y j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hyj.1, hyj.2]
  rcases eq_or_lt_of_le (abs_nonneg (x - y j)) with h0 | hpos
  · rw [← h0]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · simp [Complex.zero_cpow (mul_ne_zero two_ne_zero hc0)]
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    exact Real.rpow_le_one (abs_nonneg _) hle (by simp; linarith)

/-- `‖2c/(x-yⱼ) · ∏ₖ |x-yₖ|^{2c}‖ ≤ 2‖c‖` when `Re c ≥ 1/2`. -/
theorem norm_div_mul_linearFactorAbsPow_le {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ unitCube n) {c : ℂ}
    (hc : 1 / 2 ≤ c.re) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (j : Fin n) :
    ‖2 * c / ((x : ℂ) - y j) * linearFactorAbsPow y c x‖ ≤ 2 * ‖c‖ := by
  classical
  rcases eq_or_ne x (y j) with hxy | hxy
  · simp [hxy]
  have hyj := hy j (Set.mem_univ _)
  have hpos : 0 < |x - y j| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hle : |x - y j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hyj.1, hyj.2]
  unfold linearFactorAbsPow
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), norm_mul, norm_mul]
  have hrest : ‖∏ k ∈ Finset.univ.erase j, ((|x - y k| : ℝ) : ℂ) ^ (2 * c)‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    have := norm_linearFactorAbsPow_le (y := fun _ : Fin 1 => y k)
        (fun _ _ => hy k (Set.mem_univ _))
      (c := c) (by linarith) hx
    simpa [linearFactorAbsPow] using this
  have hj : ‖((|x - y j| : ℝ) : ℂ) ^ (2 * c)‖ ≤ |x - y j| := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    calc |x - y j| ^ (2 * c).re ≤ |x - y j| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hle (by simp; linarith)
      _ = |x - y j| := Real.rpow_one _
  have hd : ‖2 * c / ((x : ℂ) - y j)‖ = 2 * ‖c‖ / |x - y j| := by
    rw [norm_div, norm_mul, show ((x : ℂ) - y j) = ((x - y j : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    simp
  rw [hd]
  calc 2 * ‖c‖ / |x - y j| * (‖((|x - y j| : ℝ) : ℂ) ^ (2 * c)‖ *
        ‖∏ k ∈ Finset.univ.erase j, ((|x - y k| : ℝ) : ℂ) ^ (2 * c)‖)
      ≤ 2 * ‖c‖ / |x - y j| * (|x - y j| * 1) := by gcongr
    _ = 2 * ‖c‖ := by field_simp

/-- The cast of `1 - x` from `ℝ` to `ℂ`. -/
theorem one_sub_ofReal (x : ℝ) : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring

/-- `x ↦ ∏ⱼ |x - yⱼ|^{2c}` is measurable. -/
theorem measurable_linearFactorAbsPow {n : ℕ} (y : Fin n → ℝ) (c : ℂ) : Measurable
    (linearFactorAbsPow y c) := by
  unfold linearFactorAbsPow
  fun_prop

/-- The integration-by-parts derivative `integrationByPartsD` is measurable. -/
theorem measurable_integrationByPartsD {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) : Measurable
    (integrationByPartsD y α β c) := by
  unfold integrationByPartsD
  have := measurable_linearFactorAbsPow y c
  fun_prop

/-- The integration-by-parts function `integrationByPartsF` is continuous on `[0,1]`. -/
theorem continuousOn_integrationByPartsF {n : ℕ} (y : Fin n → ℝ) {α β c : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re ∨ β = 0) (hc : 0 < c.re) : ContinuousOn (integrationByPartsF y α β c)
        (Icc 0 1) := by
  refine continuousOn_of_forall_continuousAt fun x _ => ?_
  unfold integrationByPartsF linearFactorAbsPow
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · exact continuousAt_ofReal_cpow_const x α (Or.inl hα)
  · rcases hβ with hβ | rfl
    · simp_rw [one_sub_ofReal]
      exact (continuousAt_ofReal_cpow_const (1 - x) β (Or.inl hβ)).comp
        (continuous_const.sub continuous_id).continuousAt
    · simp only [Complex.cpow_zero]; exact continuousAt_const
  · refine tendsto_finsetProd _ fun j _ => ?_
    have hg : ContinuousAt (fun x : ℝ => |x - y j|) x :=
      (continuous_id.sub continuous_const).abs.continuousAt
    have hc2 : 0 < (2 * c).re := by simp; linarith
    exact ContinuousAt.comp (f := fun x : ℝ => |x - y j|) (g := fun z : ℝ => (z : ℂ) ^ (2 * c))
      (continuousAt_ofReal_cpow_const |x - y j| (2 * c) (Or.inl hc2)) hg

/-- The majorant `integrationByPartsBound` is integrable on `[0,1]`. -/
theorem intervalIntegrable_integrationByPartsBound (n : ℕ) {α β c : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re ∨ β = 0) : IntervalIntegrable (integrationByPartsBound n α β c) volume 0 1 := by
  refine ((IntervalIntegrable.const_mul ?_ _).add ?_).add intervalIntegrable_const
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · rcases hβ with hβ | rfl
    · have hb0 : β ≠ 0 := fun h => by simp [h] at hβ
      simp only [hb0, ite_false]
      refine IntervalIntegrable.const_mul ?_ _
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := β.re - 1) (by linarith)).comp_sub_left 1
      simpa using h.symm
    · simp

/-- For `Re c ≥ 1/2`, `‖integrationByPartsD‖` is bounded by `integrationByPartsBound` on `(0,1)`. -/
theorem norm_integrationByPartsD_le {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ unitCube n) {α β c : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re ∨ β = 0) (hc : 1 / 2 ≤ c.re) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : ‖integrationByPartsD y α β c x‖ ≤
        integrationByPartsBound n α β c x := by
  have hx0 : 0 < x := hx.1
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx.2.le⟩
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hV := norm_linearFactorAbsPow_le hy (by linarith : (0 : ℝ) ≤ c.re) hxI
  have hxa : ‖(x : ℂ) ^ α‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    exact Real.rpow_le_one hx0.le hx.2.le hα.le
  have hxb : ‖(1 - (x : ℂ)) ^ β‖ ≤ 1 := by
    rw [one_sub_ofReal, Complex.norm_cpow_eq_rpow_re_of_pos h1x]
    refine Real.rpow_le_one h1x.le (by linarith) ?_
    rcases hβ with hβ | rfl
    · exact hβ.le
    · simp
  have hT1 : ‖α * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ β * linearFactorAbsPow y c x‖ ≤
      ‖α‖ * x ^ (α.re - 1) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.one_re]
    calc ‖α‖ * x ^ (α.re - 1) * ‖(1 - (x : ℂ)) ^ β‖ * ‖linearFactorAbsPow y c x‖
        ≤ ‖α‖ * x ^ (α.re - 1) * 1 * 1 := by gcongr
      _ = _ := by ring
  have hT2 : ‖β * (x : ℂ) ^ α * (1 - (x : ℂ)) ^ (β - 1) * linearFactorAbsPow y c x‖ ≤
      if β = 0 then 0 else ‖β‖ * (1 - x) ^ (β.re - 1) := by
    by_cases hb0 : β = 0
    · simp [hb0]
    simp only [hb0, ite_false]
    rw [norm_mul, norm_mul, norm_mul, one_sub_ofReal, Complex.norm_cpow_eq_rpow_re_of_pos h1x]
    simp only [Complex.sub_re, Complex.one_re]
    calc ‖β‖ * ‖(x : ℂ) ^ α‖ * (1 - x) ^ (β.re - 1) * ‖linearFactorAbsPow y c x‖
        ≤ ‖β‖ * 1 * (1 - x) ^ (β.re - 1) * 1 := by gcongr
      _ = _ := by ring
  have hT3 : ‖(x : ℂ) ^ α * (1 - (x : ℂ)) ^ β *
      ((∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) * linearFactorAbsPow y c x)‖ ≤ n * (2 * ‖c‖) := by
    rw [norm_mul, norm_mul, Finset.sum_mul]
    have hs : ‖∑ j : Fin n, 2 * c / ((x : ℂ) - y j) * linearFactorAbsPow y c x‖ ≤ n *
        (2 * ‖c‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin n, ‖2 * c / ((x : ℂ) - y j) * linearFactorAbsPow y c x‖
          ≤ ∑ _j : Fin n, 2 * ‖c‖ :=
            Finset.sum_le_sum fun j _ => norm_div_mul_linearFactorAbsPow_le hy hc hxI j
        _ = n * (2 * ‖c‖) := by simp
    calc ‖(x : ℂ) ^ α‖ * ‖(1 - (x : ℂ)) ^ β‖ *
          ‖∑ j : Fin n, 2 * c / ((x : ℂ) - y j) * linearFactorAbsPow y c x‖
        ≤ 1 * 1 * (n * (2 * ‖c‖)) := by gcongr
      _ = _ := by ring
  unfold integrationByPartsD integrationByPartsBound
  rw [sub_mul]
  calc _ ≤ ‖α * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ β * linearFactorAbsPow y c x‖ +
        ‖β * (x : ℂ) ^ α * (1 - (x : ℂ)) ^ (β - 1) * linearFactorAbsPow y c x‖ +
        ‖(x : ℂ) ^ α * (1 - (x : ℂ)) ^ β *
          ((∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) * linearFactorAbsPow y c x)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by linarith

/-- Almost every point of `(0,1]` lies in `(0,1)`. -/
theorem ae_mem_Ioo_of_mem_uIoc : ∀ᵐ x : ℝ, x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
  have hnull : ∀ᵐ x : ℝ, x ≠ 1 := (ae_iff).2 (by simp)
  filter_upwards [hnull] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

/-- For `Re c ≥ 1/2`, `integrationByPartsD` is integrable on `[0,1]`. -/
theorem intervalIntegrable_integrationByPartsD {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ unitCube n) {α β c : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re ∨ β = 0) (hc : 1 / 2 ≤ c.re) :
    IntervalIntegrable (integrationByPartsD y α β c) volume 0 1 := by
  refine (intervalIntegrable_integrationByPartsBound n (c := c) hα hβ).mono_fun'
    (measurable_integrationByPartsD y α β c).aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_mem_Ioo_of_mem_uIoc] with x hx hx'
  exact norm_integrationByPartsD_le hy hα hβ hc (hx hx')

/-- **One-variable integration by parts.** -/
theorem integral_integrationByPartsD {n : ℕ} {y : Fin n → ℝ} (hy : y ∈ unitCube n) {α β c : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re ∨ β = 0) (hc : 1 / 2 ≤ c.re) :
    ∫ x in (0 : ℝ)..1, integrationByPartsD y α β c x = if β = 0 then
        linearFactorAbsPow y c 1 else 0 := by
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (integrationByPartsF y α β c)
      (integrationByPartsD y α β c) zero_le_one
    (Set.countable_range y) (continuousOn_integrationByPartsF y hα hβ (by linarith))
    (fun x hx => hasDerivAt_integrationByPartsF y α β c hx.1 (fun j h => hx.2 ⟨j, h.symm⟩))
    (intervalIntegrable_integrationByPartsD hy hα hβ hc)]
  have hα0 : α ≠ 0 := fun h => by simp [h] at hα
  unfold integrationByPartsF
  rcases hβ with hβ | rfl
  · have hβ0 : β ≠ 0 := fun h => by simp [h] at hβ
    simp [Complex.zero_cpow hα0, Complex.zero_cpow hβ0, hβ0]
  · simp [Complex.zero_cpow hα0]

/-! ### Integration by parts in the zeroth coordinate of the unit cube -/

/-- Integrability on `[0,1]ⁿ⁺¹` from integrability of `(x, y) ↦ g(x, y)` on
`[0,1] × [0,1]ⁿ`. -/
theorem integrableOn_unitCube_succ {n : ℕ} (g : (Fin (n + 1) → ℝ) → ℂ)
    (hg : IntegrableOn (fun p : ℝ × (Fin n → ℝ) => g (Fin.cons p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ unitCube n) (volume.prod volume)) : IntegrableOn g (unitCube (n + 1)) := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hpre := piFinSuccAbove_zero_symm_preimage_unitCube (n := n)
  have hsymm := piFinSuccAbove_zero_symm_apply (n := n)
  rw [← Measure.volume_eq_prod, ← hpre] at hg
  refine (e.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).mp ?_
  simpa only [Function.comp_def, hsymm] using hg

/-- `(x, y) ↦ integrationByPartsD y α β c x` is jointly measurable. -/
theorem measurable_integrationByPartsD_uncurry {n : ℕ} (α β c : ℂ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => integrationByPartsD p.2 α β c p.1) := by
  unfold integrationByPartsD linearFactorAbsPow
  fun_prop

/-- For the product of the restricted measures, almost every `(x, y)` has `x ∈ (0,1)`
and `y ∈ [0,1]ⁿ`. -/
theorem ae_prod_Ioo_unitCube {n : ℕ} :
    ∀ᵐ p ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube n))),
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ unitCube n := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := (ae_iff).2 (by simp)
    have h1 : ∀ᵐ x : ℝ, x ≠ 1 := (ae_iff).2 (by simp)
    filter_upwards [h0, h1] with x hx0 hx1 hx
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have h2 : ∀ᵐ y ∂(volume.restrict (unitCube n)), y ∈ unitCube n :=
    ae_restrict_mem (measurableSet_unitCube n)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with p hp1 hp2
  exact ⟨hp1, hp2⟩

/-- Integrability on `[0,1]ⁿ⁺¹` of `K(tail t) · integrationByPartsD (tail t) α β c (t₀)` for
integrable `K`. -/
theorem integrableOn_ibp {n : ℕ} {α β c : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re ∨ β = 0)
    (hc : 1 / 2 ≤ c.re) {K : (Fin n → ℝ) → ℂ} (hK : IntegrableOn K (unitCube n)) :
    IntegrableOn (fun t : Fin (n + 1) → ℝ => K (Fin.tail t) *
        integrationByPartsD (Fin.tail t) α β c (t 0))
      (unitCube (n + 1)) := by
  refine integrableOn_unitCube_succ _ ?_
  simp only [Fin.tail_cons, Fin.cons_zero]
  rw [IntegrableOn, ← Measure.prod_restrict]
  have hB : Integrable (fun p : ℝ × (Fin n → ℝ) => integrationByPartsBound n α β c p.1 * ‖K p.2‖)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (unitCube n))) := by
    refine Integrable.mul_prod ?_ hK.norm
    have := (intervalIntegrable_integrationByPartsBound n (c := c) hα hβ)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
    exact this
  refine hB.mono' ((hK.aestronglyMeasurable.comp_snd (μ := volume.restrict (Icc (0 : ℝ) 1))).mul
    (measurable_integrationByPartsD_uncurry α β c).aestronglyMeasurable) ?_
  filter_upwards [ae_prod_Ioo_unitCube] with p hp
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_integrationByPartsD_le hp.2 hα hβ hc hp.1) (norm_nonneg _)

/-- **Integration by parts in the zeroth coordinate.** -/
theorem integral_unitCube_ibp {n : ℕ} {α β c : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re ∨ β = 0)
    (hc : 1 / 2 ≤ c.re) {K : (Fin n → ℝ) → ℂ} (hK : IntegrableOn K (unitCube n)) :
    ∫ t in unitCube (n + 1), K (Fin.tail t) * integrationByPartsD (Fin.tail t) α β c (t 0) =
      if β = 0 then ∫ y in unitCube n, K y * linearFactorAbsPow y c 1 else 0 := by
  rw [integral_unitCube_succ _ (integrableOn_ibp hα hβ hc hK)]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have hin : ∀ y ∈ unitCube n, ∫ x in Icc (0 : ℝ) 1, K y * integrationByPartsD y α β c x =
      K y * (if β = 0 then linearFactorAbsPow y c 1 else 0) := by
    intro y hy
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      zero_le_one, integral_integrationByPartsD hy hα hβ hc]
  rw [setIntegral_congr_fun (measurableSet_unitCube n) hin]
  split_ifs <;> simp

/-! ### Integrability on the unit cube -/

/-- For `Re a, Re b > 0`, the weight `x^{a-1}(1-x)^{b-1}` is integrable on `[0,1]`. -/
theorem integrableOn_selbergWeight {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (selbergWeight a b) (Icc (0 : ℝ) 1) := by
  have h := Complex.betaIntegral_convergent ha hb
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at h
  exact h

/-- A product `∏ᵢ f(tᵢ)` of integrable functions is integrable on `[0,1]ⁿ`. -/
theorem integrableOn_prod_unitCube {n : ℕ} {f : ℝ → ℂ} (hf : IntegrableOn f (Icc (0 : ℝ) 1)) :
    IntegrableOn (fun t : Fin n → ℝ => ∏ i, f (t i)) (unitCube n) := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => hf)

/-- The Selberg integrand is measurable. -/
theorem measurable_selbergIntegrand (n : ℕ) (a b c : ℂ) :
    Measurable (selbergIntegrand n a b c) := by
  unfold selbergIntegrand
  fun_prop

/-- The weight `x^{a-1}(1-x)^{b-1}` is measurable. -/
theorem measurable_selbergWeight (a b : ℂ) : Measurable (selbergWeight a b) := by
  unfold selbergWeight
  fun_prop

/-- On the unit cube and for `Re c ≥ 0`, the Vandermonde factor has norm at most `1`. -/
theorem norm_vandermondeAbsPow_le_one {n : ℕ} {c : ℂ} (hc : 0 ≤ c.re) {t : Fin n → ℝ}
    (ht : t ∈ unitCube n) :
    ‖vandermondeAbsPow n c t‖ ≤ 1 := by
  unfold vandermondeAbsPow
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  split_ifs
  · have := norm_linearFactorAbsPow_le (y := fun _ : Fin 1 => t j)
        (fun _ _ => ht j (Set.mem_univ _))
      (c := c) hc (ht i (Set.mem_univ _))
    simpa [linearFactorAbsPow] using this
  · simp

/-- On the unit cube and for `Re c ≥ 0`, the Selberg integrand is dominated by the
product of the weights. -/
theorem norm_selbergIntegrand_le {n : ℕ} {a b c : ℂ} (hc : 0 ≤ c.re) {t : Fin n → ℝ}
    (ht : t ∈ unitCube n) : ‖selbergIntegrand n a b c t‖ ≤ ‖∏ i, selbergWeight a b (t i)‖ := by
  rw [selbergIntegrand_eq, norm_mul]
  calc ‖∏ i, selbergWeight a b (t i)‖ * ‖vandermondeAbsPow n c t‖ ≤ ‖∏ i,
         selbergWeight a b (t i)‖ * 1 := by
        gcongr; exact norm_vandermondeAbsPow_le_one hc ht
    _ = _ := mul_one _

/-- A bounded measurable function times the Selberg integrand is integrable (`Re c ≥ 0`). -/
theorem integrableOn_mul_selbergIntegrand {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 ≤ c.re) {h : (Fin n → ℝ) → ℂ} (hh : Measurable h) {M : ℝ}
    (hM : ∀ t ∈ unitCube n, ‖h t‖ ≤ M) :
    IntegrableOn (fun t => h t * selbergIntegrand n a b c t) (unitCube n) := by
  have hW := (integrableOn_prod_unitCube (n := n)
      (integrableOn_selbergWeight ha hb)).norm.const_mul M
  refine hW.mono' (hh.mul (measurable_selbergIntegrand n a b c)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube n)] with t ht
  rw [norm_mul]
  exact mul_le_mul (hM t ht) (norm_selbergIntegrand_le hc ht) (norm_nonneg _)
    ((norm_nonneg _).trans (hM t ht))

/-- Splitting the Selberg integrand at the coordinate `t₀`. -/
theorem selbergIntegrand_eq_cons_tail {n : ℕ} (a b c : ℂ) (t : Fin (n + 1) → ℝ) :
    selbergIntegrand (n + 1) a b c t =
      selbergWeight a b (t 0) * linearFactorAbsPow (Fin.tail t) c (t 0) *
          selbergIntegrand n a b c (Fin.tail t) := by
  conv_lhs => rw [← Fin.cons_self_tail t]
  rw [selbergIntegrand_cons]
  rfl

/-- The tail of a point of `[0,1]ⁿ⁺¹` lies in `[0,1]ⁿ`. -/
theorem tail_mem_unitCube {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : t ∈ unitCube (n + 1)) :
    Fin.tail t ∈ unitCube n := by
  rw [← Fin.cons_self_tail t, cons_mem_unitCube] at ht
  exact ht.2

/-- The first coordinate of a point of `[0,1]ⁿ⁺¹` lies in `[0,1]`. -/
theorem zero_mem_Icc_of_mem_unitCube {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : t ∈ unitCube (n + 1)) :
    t 0 ∈ Icc (0 : ℝ) 1 := ht 0 (Set.mem_univ _)

/-- The singular factor `2c/(t₀ - t_{j+1})` is absorbed by `|t₀ - t_{j+1}|^{2c}` when
`Re c ≥ 1/2`. -/
theorem norm_div_mul_selbergIntegrand_le {n : ℕ} {a b c : ℂ} (hc : 1 / 2 ≤ c.re)
    {t : Fin (n + 1) → ℝ} (ht : t ∈ unitCube (n + 1)) (j : Fin n) :
    ‖2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t‖ ≤
      2 * ‖c‖ * ‖∏ i, selbergWeight a b (t i)‖ := by
  have hy := tail_mem_unitCube ht
  rw [selbergIntegrand_eq_cons_tail]
  have h1 := norm_div_mul_linearFactorAbsPow_le hy hc (zero_mem_Icc_of_mem_unitCube ht) j
  have h2 := norm_selbergIntegrand_le (a := a) (b := b) (by linarith : (0 : ℝ) ≤ c.re) hy
  have hsucc : t j.succ = Fin.tail t j := rfl
  rw [hsucc, Fin.prod_univ_succ]
  calc ‖2 * c / ((t 0 : ℂ) - Fin.tail t j) *
        (selbergWeight a b (t 0) * linearFactorAbsPow (Fin.tail t) c (t 0) *
            selbergIntegrand n a b c (Fin.tail t))‖
      = ‖selbergWeight a b (t 0)‖ * ‖2 * c / ((t 0 : ℂ) - Fin.tail t j) *
          linearFactorAbsPow (Fin.tail t) c (t 0)‖ *
          ‖selbergIntegrand n a b c (Fin.tail t)‖ := by
        simp only [norm_mul]; ring
    _ ≤ ‖selbergWeight a b (t 0)‖ * (2 * ‖c‖) * ‖∏ i, selbergWeight a b (Fin.tail t i)‖ := by gcongr
    _ = _ := by rw [norm_mul]; simp only [Fin.tail]; ring

/-- For `Re c ≥ 1/2` and bounded measurable `h`, the cross term
`h(t) · 2c/(t₀ - tⱼ₊₁) · Φ(t)` is integrable on the unit cube. -/
theorem integrableOn_mul_div_selbergIntegrand {n : ℕ} {a b c : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : 1 / 2 ≤ c.re) (j : Fin n) {h : (Fin (n + 1) → ℝ) → ℂ}
    (hh : Measurable h) {M : ℝ} (hM : ∀ t ∈ unitCube (n + 1), ‖h t‖ ≤ M) :
    IntegrableOn (fun t => h t * (2 * c / ((t 0 : ℂ) - t j.succ) *
      selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) := by
  have hW := ((integrableOn_prod_unitCube (n := n + 1)
      (integrableOn_selbergWeight ha hb)).norm.const_mul
    (2 * ‖c‖)).const_mul M
  have hmeas : Measurable fun t : Fin (n + 1) → ℝ =>
      h t * (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) := by
    have := measurable_selbergIntegrand (n + 1) a b c
    fun_prop
  refine hW.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube (n + 1))] with t ht
  rw [norm_mul]
  exact mul_le_mul (hM t ht) (norm_div_mul_selbergIntegrand_le hc ht j) (norm_nonneg _)
    ((norm_nonneg _).trans (hM t ht))

end DLMF.Selberg
end
end
