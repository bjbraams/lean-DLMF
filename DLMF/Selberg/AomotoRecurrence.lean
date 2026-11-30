/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Selberg.Basic.Integrands
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import DLMF.Selberg.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Aomoto's recurrence for Selberg's integral (AAR §8.1)

Integration by parts in the zeroth coordinate (`DLMF.Selberg.IntegrationByParts`) and the
symmetrization of the cross terms give Aomoto's recurrence, which yields the shift of Selberg's
integral in `a`; the reflection `t ↦ 1 - t` gives its symmetry in `a` and `b`.

## Main results

* `aomoto_step`: Aomoto's recurrence (AAR (8.1.5)).
* `aomoto_prod`: Aomoto's formula for `Re c ≥ 1/2`.
* `selbergIntegral_add_one`: the `a`-shift of the Selberg integral.
* `selbergIntegrand_reflectUnitCube`, `selbergIntegral_comm`: the reflection `t ↦ 1 - t`
  exchanges `a` and `b`.
-/

public section

open Complex MeasureTheory Set Filter

open scoped Real Topology

noncomputable section

namespace DLMF.Selberg

/-! ### Aomoto's recurrence -/

/-- For `z ≠ 0`, `z^w = z · z^{w-1}`. -/
theorem cpow_eq_mul_cpow_sub_one {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w = z * z ^ (w - 1) := by
  conv_lhs => rw [show w = 1 + (w - 1) by ring]
  rw [Complex.cpow_add _ _ hz, Complex.cpow_one]

/-- `integrationByPartsD` in terms of the weight `selbergWeight`. -/
theorem integrationByPartsD_eq {n : ℕ} (y : Fin n → ℝ) (α β c : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    integrationByPartsD y α β c x = selbergWeight α β x * linearFactorAbsPow y c x *
      (α * (1 - x) - β * x + x * (1 - x) * ∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  have hx1 : (1 - (x : ℂ)) ≠ 0 := by
    rw [one_sub_ofReal]; exact_mod_cast (show (1 - x) ≠ 0 by linarith [hx.2])
  unfold integrationByPartsD selbergWeight
  rw [cpow_eq_mul_cpow_sub_one hx0 α, cpow_eq_mul_cpow_sub_one hx1 β]
  ring

/-- The integration-by-parts derivative for `β = 0`. -/
theorem integrationByPartsD_zero_eq {n : ℕ} (y : Fin n → ℝ) (α c : ℂ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    integrationByPartsD y α 0 c x = selbergWeight α 1 x * linearFactorAbsPow y c x *
      (α + x * ∑ j : Fin n, 2 * c / ((x : ℂ) - y j)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
  unfold integrationByPartsD selbergWeight
  rw [cpow_eq_mul_cpow_sub_one hx0 α]
  simp only [sub_self, Complex.cpow_zero, zero_mul, sub_zero, mul_one]
  ring

/-- The diagonal `tᵢ = tⱼ` is a null set. -/
theorem ae_ne_coord {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∀ᵐ t : Fin N → ℝ, t i ≠ t j := by
  classical
  set L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin N → ℝ) →ₗ[ℝ] ℝ)
  have hker : (LinearMap.ker L : Set (Fin N → ℝ)) = {t | t i = t j} := by
    ext t; simp [L, sub_eq_zero]
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    simp [L, hij.symm] at this
  have h0 := Measure.addHaar_submodule volume (LinearMap.ker L) hne
  rw [hker] at h0
  exact (ae_iff).2 (by simpa using h0)

/-- The monomial `∏ᵢ∈S tᵢ` is measurable. -/
theorem measurable_monomialProduct {N : ℕ} (S : Finset (Fin N)) : Measurable
    (monomialProduct S) := by
  unfold monomialProduct; fun_prop

/-- On the unit cube, the monomial `∏ᵢ∈S tᵢ` has norm at most `1`. -/
theorem norm_monomialProduct_le {N : ℕ} (S : Finset (Fin N)) {t : Fin N → ℝ} (ht : t ∈ unitCube N) :
    ‖monomialProduct S t‖ ≤ 1 := by
  unfold monomialProduct
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have := ht i (Set.mem_univ _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

/-- Permuting the variables of a monomial permutes its index set. -/
theorem monomialProduct_comp_perm {N : ℕ} (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N))
    (t : Fin N → ℝ) : monomialProduct S (t ∘ σ) = monomialProduct (S.map σ.toEmbedding) t := by
  unfold monomialProduct
  simp [Finset.prod_map]

/-- Aomoto's integral is invariant under permutations of the index set `S`. -/
theorem aomotoIntegral_map_perm {N : ℕ} (a b c : ℂ) (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) :
    aomotoIntegral N a b c (S.map σ.toEmbedding) = aomotoIntegral N a b c S := by
  unfold aomotoIntegral
  rw [← integral_unitCube_comp_perm σ (fun t => monomialProduct S t * selbergIntegrand N a b c t)]
  simp only [monomialProduct_comp_perm, selbergIntegrand_comp_perm]

/-- If `0 ∉ S`, the monomial `∏ᵢ∈S tᵢ` depends only on `tail t`. -/
theorem monomialProduct_eq_tail {n : ℕ} {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S)
    (t : Fin (n + 1) → ℝ) : monomialProduct S t =
        monomialProduct (preimageSucc S) (Fin.tail t) := by
  classical
  unfold monomialProduct preimageSucc
  have h1 : ∏ i ∈ S, (t i : ℂ) = ∏ i : Fin (n + 1), if i ∈ S then (t i : ℂ) else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [h1, Fin.prod_univ_succ]
  simp only [hS, ↓reduceIte, one_mul]
  rw [Finset.prod_filter]
  rfl

/-- Almost every point of `ℝᴺ` has `i`-th coordinate different from `x`. -/
theorem ae_coord_ne {N : ℕ} (i : Fin N) (x : ℝ) : ∀ᵐ t : Fin N → ℝ, t i ≠ x := by
  rw [volume_pi]
  exact Measure.ae_eval_ne (μ := fun _ : Fin N => (volume : Measure ℝ)) i x

/-- Almost every point of `[0,1]ⁿ⁺¹` has first coordinate in `(0,1)`. -/
theorem ae_coord_mem_Ioo {n : ℕ} :
    ∀ᵐ t : Fin (n + 1) → ℝ, t ∈ unitCube (n + 1) → t 0 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_coord_ne 0 0, ae_coord_ne 0 1] with t h0 h1 ht
  have := zero_mem_Icc_of_mem_unitCube ht
  exact ⟨lt_of_le_of_ne this.1 (Ne.symm h0), lt_of_le_of_ne this.2 h1⟩

/-- The integration-by-parts identity behind Aomoto's recurrence. -/
theorem aomoto_ibp {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 1 / 2 ≤ c.re)
    {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) :
    ∫ t in unitCube (n + 1), monomialProduct S t * selbergIntegrand (n + 1) a b c t *
      (a * (1 - t 0) - b * t 0 + t 0 * (1 - t 0) *
        ∑ j : Fin n, 2 * c / ((t 0 : ℂ) - t j.succ)) = 0 := by
  have hK : IntegrableOn (fun y => monomialProduct (preimageSucc S) y * selbergIntegrand n a b c y)
      (unitCube n) :=
    integrableOn_mul_selbergIntegrand ha hb (by linarith) (measurable_monomialProduct _)
      (fun y hy => norm_monomialProduct_le _ hy)
  have h := integral_unitCube_ibp ha (Or.inl hb) hc hK
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  simp only [hb0, ↓reduceIte] at h
  rw [← h]
  refine setIntegral_congr_ae (measurableSet_unitCube _) ?_
  filter_upwards [ae_coord_mem_Ioo] with t ht0 ht
  rw [integrationByPartsD_eq _ _ _ _ (ht0 ht), selbergIntegrand_eq_cons_tail,
      monomialProduct_eq_tail hS]
  simp only [Fin.tail]
  ring

/-- Expansion of the Aomoto identity. -/
theorem aomoto_expand {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 1 / 2 ≤ c.re)
    {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) :
    a * aomotoIntegral (n + 1) a b c S - (a + b) * aomotoIntegral (n + 1) a b c (insert 0 S) +
      ∑ j : Fin n, ∫ t in unitCube (n + 1), monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
        (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) = 0 := by
  have hc0 : (0 : ℝ) ≤ c.re := by linarith
  have hI1 : IntegrableOn (fun t => monomialProduct S t * selbergIntegrand (n + 1) a b c t)
      (unitCube (n + 1)) :=
    integrableOn_mul_selbergIntegrand ha hb hc0 (measurable_monomialProduct _)
        (fun t ht => norm_monomialProduct_le _ ht)
  have hI2 : IntegrableOn
      (fun t => monomialProduct (insert 0 S) t * selbergIntegrand (n + 1) a b c t)
      (unitCube (n + 1)) :=
    integrableOn_mul_selbergIntegrand ha hb hc0 (measurable_monomialProduct _)
        (fun t ht => norm_monomialProduct_le _ ht)
  have hI3 : ∀ j : Fin n, IntegrableOn (fun t => monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
      (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) := by
    intro j
    refine integrableOn_mul_div_selbergIntegrand ha hb hc j (M := 1) ?_ ?_
    · have := measurable_monomialProduct S; fun_prop
    · intro t ht
      have h0 := zero_mem_Icc_of_mem_unitCube ht
      rw [norm_mul]
      have h1 : ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 := by
        rw [one_sub_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> nlinarith [h0.1, h0.2]
      calc ‖monomialProduct S t‖ * ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 * 1 :=
            mul_le_mul (norm_monomialProduct_le S ht) h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hmono : ∀ t : Fin (n + 1) → ℝ, monomialProduct (insert 0 S) t = (t 0 : ℂ) *
      monomialProduct S t := by
    intro t; unfold monomialProduct; rw [Finset.prod_insert hS]
  have hpt : ∀ t : Fin (n + 1) → ℝ, monomialProduct S t * selbergIntegrand (n + 1) a b c t *
      (a * (1 - t 0) - b * t 0 + t 0 * (1 - t 0) *
        ∑ j : Fin n, 2 * c / ((t 0 : ℂ) - t j.succ)) =
      a * (monomialProduct S t * selbergIntegrand (n + 1) a b c t) -
        (a + b) * (monomialProduct (insert 0 S) t * selbergIntegrand (n + 1) a b c t) +
        ∑ j : Fin n, monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
          (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) := by
    intro t
    rw [hmono, mul_add, Finset.mul_sum, Finset.mul_sum]
    have : ∀ j : Fin n, monomialProduct S t * selbergIntegrand (n + 1) a b c t *
        ((t 0 : ℂ) * (1 - t 0) * (2 * c / ((t 0 : ℂ) - t j.succ))) =
        monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
          (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) := fun j => by ring
    simp_rw [this]
    ring
  have h := aomoto_ibp ha hb hc hS
  simp_rw [hpt] at h
  have hA : IntegrableOn (fun t => a * (monomialProduct S t * selbergIntegrand (n + 1) a b c t) -
      (a + b) * (monomialProduct (insert 0 S) t * selbergIntegrand (n + 1) a b c t))
          (unitCube (n + 1)) :=
    (hI1.const_mul a).sub (hI2.const_mul (a + b))
  have hB : IntegrableOn (fun t => ∑ j : Fin n, monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
      (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) :=
    integrable_finsetSum _ fun j _ => hI3 j
  rw [integral_add hA hB, integral_sub (hI1.const_mul a) (hI2.const_mul (a + b)),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hI3 j] at h
  exact h

/-- Symmetrization: if `f(t) + f(t ∘ σ) = g(t)` a.e. on the unit cube, then
`2 ∫ f = ∫ g`. -/
theorem two_mul_integral_eq_of_swap {N : ℕ} (σ : Equiv.Perm (Fin N)) {f g : (Fin N → ℝ) → ℂ}
    (hf : IntegrableOn f (unitCube N)) (hg : ∀ᵐ t, t ∈ unitCube N → f t + f (t ∘ σ) = g t) :
    2 * ∫ t in unitCube N, f t = ∫ t in unitCube N, g t := by
  have h1 := integral_unitCube_comp_perm σ f
  rw [← setIntegral_congr_ae (measurableSet_unitCube N) hg,
    integral_add hf (integrableOn_unitCube_comp_perm σ hf), h1]
  ring

/-- A permutation fixing `S` pointwise leaves `∏ᵢ∈S tᵢ` unchanged. -/
theorem monomialProduct_comp_of_fix {N : ℕ} {S : Finset (Fin N)} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i ∈ S, σ i = i) (t : Fin N → ℝ) : monomialProduct S (t ∘ σ) = monomialProduct S t := by
  unfold monomialProduct
  exact Finset.prod_congr rfl fun i hi => by simp [hσ i hi]

/-- If `0, k ∉ S`, the transposition `(0 k)` fixes `S` pointwise. -/
theorem swap_fix_of_not_mem {n : ℕ} {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S)
    {k : Fin (n + 1)} (hk : k ∉ S) : ∀ i ∈ S, Equiv.swap (0 : Fin (n + 1)) k i = i := by
  intro i hi
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · rintro rfl; exact hS hi
  · rintro rfl; exact hk hi

/-- For `Re a, Re b > 0` and `Re c ≥ 0`, `∏ᵢ∈S tᵢ · Φ(t)` is integrable on the unit cube. -/
theorem integrableOn_monomialProduct_selberg {N : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 ≤ c.re) (S : Finset (Fin N)) :
    IntegrableOn (fun t => monomialProduct S t * selbergIntegrand N a b c t) (unitCube N) :=
  integrableOn_mul_selbergIntegrand ha hb hc (measurable_monomialProduct _)
      (fun _ ht => norm_monomialProduct_le _ ht)

/-- The cross term when `j+1 ∉ S`. -/
theorem aomoto_cross_not_mem {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 1 / 2 ≤ c.re) {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) (j : Fin n)
    (hj : j.succ ∉ S) :
    ∫ t in unitCube (n + 1), monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
        (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) =
      c * (aomotoIntegral (n + 1) a b c S - 2 * aomotoIntegral (n + 1) a b c (insert 0 S)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (n + 1)), σ = Equiv.swap 0 j.succ := ⟨_, rfl⟩
  have hfix : ∀ i ∈ S, σ i = i := hσ ▸ swap_fix_of_not_mem hS hj
  have hsw0 : ∀ t : Fin (n + 1) → ℝ, (t ∘ σ) 0 = t j.succ := fun t => by simp [hσ]
  have hsw1 : ∀ t : Fin (n + 1) → ℝ, (t ∘ σ) j.succ = t 0 := fun t => by simp [hσ]
  have hc0 : (0 : ℝ) ≤ c.re := by linarith
  have hI : IntegrableOn (fun t => monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
      (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) := by
    refine integrableOn_mul_div_selbergIntegrand ha hb hc j (M := 1) ?_ ?_
    · have := measurable_monomialProduct S; fun_prop
    · intro t ht
      have h0 := zero_mem_Icc_of_mem_unitCube ht
      rw [norm_mul]
      have h1 : ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 := by
        rw [one_sub_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [h0.1, h0.2]
      calc ‖monomialProduct S t‖ * ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 * 1 :=
            mul_le_mul (norm_monomialProduct_le S ht) h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have h2 := two_mul_integral_eq_of_swap σ hI (g := fun t => 2 * c *
      (monomialProduct S t * selbergIntegrand (n + 1) a b c t -
        (t 0 : ℂ) * (monomialProduct S t * selbergIntegrand (n + 1) a b c t) -
        (t j.succ : ℂ) * (monomialProduct S t * selbergIntegrand (n + 1) a b c t))) (by
    filter_upwards [ae_ne_coord (Fin.succ_ne_zero j).symm] with t hne _
    simp only [hsw0, hsw1, monomialProduct_comp_of_fix hfix, selbergIntegrand_comp_perm]
    have hd : (t 0 : ℂ) - t j.succ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hd' : (t j.succ : ℂ) - t 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    field_simp
    ring)
  have hswap : ∫ t in unitCube (n + 1), (t j.succ : ℂ) *
      (monomialProduct S t * selbergIntegrand (n + 1) a b c t) =
      aomotoIntegral (n + 1) a b c (insert 0 S) := by
    unfold aomotoIntegral
    rw [← integral_unitCube_comp_perm σ]
    refine setIntegral_congr_fun (measurableSet_unitCube _) fun t _ => ?_
    rw [hsw1, monomialProduct_comp_of_fix hfix, selbergIntegrand_comp_perm]
    simp only [monomialProduct, Finset.prod_insert hS]
    ring
  have hI1 := integrableOn_monomialProduct_selberg ha hb hc0 (N := n + 1) S
  have hI0 : IntegrableOn
      (fun t => (t 0 : ℂ) * (monomialProduct S t * selbergIntegrand (n + 1) a b c t))
      (unitCube (n + 1)) := by
    refine integrableOn_mul_selbergIntegrand ha hb hc0
        (h := fun t => (t 0 : ℂ) * monomialProduct S t)
      (M := 1) (by have := measurable_monomialProduct S; fun_prop) (fun t ht => ?_) |>.congr_fun
      (fun t _ => by ring) (measurableSet_unitCube _)
    rw [norm_mul]
    have h0 := zero_mem_Icc_of_mem_unitCube ht
    have : ‖(t 0 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [h0.1, h0.2]
    calc ‖(t 0 : ℂ)‖ * ‖monomialProduct S t‖ ≤ 1 * 1 :=
          mul_le_mul this (norm_monomialProduct_le S ht) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hIs : IntegrableOn (fun t => (t j.succ : ℂ) *
      (monomialProduct S t * selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) := by
    have := integrableOn_unitCube_comp_perm σ hI0
    refine this.congr_fun (fun t _ => ?_) (measurableSet_unitCube _)
    simp only [selbergIntegrand_comp_perm, monomialProduct_comp_of_fix hfix]
    rw [hsw0 t]
  have hins : aomotoIntegral (n + 1) a b c (insert 0 S) =
      ∫ t in unitCube (n + 1), (t 0 : ℂ) *
          (monomialProduct S t * selbergIntegrand (n + 1) a b c t) := by
    unfold aomotoIntegral
    refine setIntegral_congr_fun (measurableSet_unitCube _) fun t _ => ?_
    simp only [monomialProduct, Finset.prod_insert hS]
    ring
  have hA : IntegrableOn (fun t => monomialProduct S t * selbergIntegrand (n + 1) a b c t -
      (t 0 : ℂ) * (monomialProduct S t * selbergIntegrand (n + 1) a b c t))
          (unitCube (n + 1)) := hI1.sub hI0
  rw [integral_const_mul, integral_sub hA hIs, integral_sub hI1 hI0, hswap, ← hins] at h2
  unfold aomotoIntegral at h2 ⊢
  linear_combination h2 / 2

/-- The cross term when `j+1 ∈ S`. -/
theorem aomoto_cross_mem {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 1 / 2 ≤ c.re) {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) (j : Fin n)
    (hj : j.succ ∈ S) :
    ∫ t in unitCube (n + 1), monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
        (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) =
      -c * aomotoIntegral (n + 1) a b c (insert 0 S) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin (n + 1)), σ = Equiv.swap 0 j.succ := ⟨_, rfl⟩
  set S' := S.erase j.succ with hS'
  have hS'0 : (0 : Fin (n + 1)) ∉ S' := fun h => hS (Finset.mem_of_mem_erase h)
  have hfix : ∀ i ∈ S', σ i = i := hσ ▸ swap_fix_of_not_mem hS'0 (Finset.notMem_erase j.succ S)
  have hsw0 : ∀ t : Fin (n + 1) → ℝ, (t ∘ σ) 0 = t j.succ := fun t => by simp [hσ]
  have hsw1 : ∀ t : Fin (n + 1) → ℝ, (t ∘ σ) j.succ = t 0 := fun t => by simp [hσ]
  have hmS : ∀ t : Fin (n + 1) → ℝ, monomialProduct S t = (t j.succ : ℂ) *
      monomialProduct S' t := by
    intro t; unfold monomialProduct; rw [hS', Finset.mul_prod_erase S (fun i => (t i : ℂ)) hj]
  have hc0 : (0 : ℝ) ≤ c.re := by linarith
  have hI : IntegrableOn (fun t => monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
      (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t)) (unitCube (n + 1)) := by
    refine integrableOn_mul_div_selbergIntegrand ha hb hc j (M := 1) ?_ ?_
    · have := measurable_monomialProduct S; fun_prop
    · intro t ht
      have h0 := zero_mem_Icc_of_mem_unitCube ht
      rw [norm_mul]
      have h1 : ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 := by
        rw [one_sub_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [h0.1, h0.2]
      calc ‖monomialProduct S t‖ * ‖(t 0 : ℂ) * (1 - t 0)‖ ≤ 1 * 1 :=
            mul_le_mul (norm_monomialProduct_le S ht) h1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have h2 := two_mul_integral_eq_of_swap σ hI (g := fun t => -(2 * c) *
      ((t 0 : ℂ) * (monomialProduct S t * selbergIntegrand (n + 1) a b c t))) (by
    filter_upwards [ae_ne_coord (Fin.succ_ne_zero j).symm] with t hne _
    rw [hmS, hmS (t ∘ σ)]
    simp only [hsw0, hsw1, monomialProduct_comp_of_fix hfix, selbergIntegrand_comp_perm]
    have hd : (t 0 : ℂ) - t j.succ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have hd' : (t j.succ : ℂ) - t 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
    field_simp
    ring)
  have hins : aomotoIntegral (n + 1) a b c (insert 0 S) =
      ∫ t in unitCube (n + 1), (t 0 : ℂ) *
          (monomialProduct S t * selbergIntegrand (n + 1) a b c t) := by
    unfold aomotoIntegral
    refine setIntegral_congr_fun (measurableSet_unitCube _) fun t _ => ?_
    simp only [monomialProduct, Finset.prod_insert hS]
    ring
  rw [integral_const_mul, ← hins] at h2
  linear_combination h2 / 2

/-- If `0 ∉ S`, the preimage of `S` under `Fin.succ` has the same cardinality. -/
theorem card_preimageSucc {n : ℕ} {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) :
    (preimageSucc S).card = S.card := by
  have : S = (preimageSucc S).map (Fin.succEmb n) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hS, false_iff, Finset.mem_map, Fin.coe_succEmb, not_exists, not_and]
      exact fun j _ h => Fin.succ_ne_zero j h
    · simp [preimageSucc]
  conv_rhs => rw [this]
  rw [Finset.card_map]

/-- **Aomoto's recurrence** (AAR (8.1.5)): for `0 ∉ S`, with `k = |S|`,
`(a + (n-k)c) A(S) = (a + b + (2n-k)c) A(S ∪ {0})`. -/
theorem aomoto_step {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 1 / 2 ≤ c.re)
    {S : Finset (Fin (n + 1))} (hS : (0 : Fin (n + 1)) ∉ S) :
    (a + ((n : ℂ) - S.card) * c) * aomotoIntegral (n + 1) a b c S =
      (a + b + (2 * (n : ℂ) - S.card) * c) * aomotoIntegral (n + 1) a b c (insert 0 S) := by
  classical
  have h := aomoto_expand ha hb hc hS
  set A := aomotoIntegral (n + 1) a b c S
  set A' := aomotoIntegral (n + 1) a b c (insert 0 S)
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ∫ t in unitCube (n + 1), monomialProduct S t * ((t 0 : ℂ) * (1 - t 0)) *
        (2 * c / ((t 0 : ℂ) - t j.succ) * selbergIntegrand (n + 1) a b c t) =
      if j.succ ∈ S then -c * A' else c * (A - 2 * A') := by
    intro j _
    split_ifs with hj
    · exact aomoto_cross_mem ha hb hc hS j hj
    · exact aomoto_cross_not_mem ha hb hc hS j hj
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h
  have hc1 : (Finset.univ.filter fun j : Fin n => j.succ ∈ S).card = S.card :=
    card_preimageSucc hS
  have hc2 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n => j.succ ∈ S)
  rw [hc1, Finset.card_univ, Fintype.card_fin] at hc2
  rw [hc1, nsmul_eq_mul, nsmul_eq_mul] at h
  have hc2' : ((Finset.univ.filter fun j : Fin n => j.succ ∉ S).card : ℂ) = n - S.card := by
    have : (((Finset.univ.filter fun j : Fin n => j.succ ∉ S).card : ℕ) : ℂ) + S.card = n := by
      exact_mod_cast (by omega : (Finset.univ.filter fun j : Fin n => j.succ ∉ S).card +
        S.card = n)
    linear_combination this
  rw [hc2'] at h
  linear_combination h

/-- The initial segment `{i | i < m}` of `Fin N` has `m` elements for `m ≤ N`. -/
theorem card_initialSegment {N m : ℕ} (hm : m ≤ N) : (initialSegment N m).card = m := by
  unfold initialSegment
  rw [Fin.card_filter_val_lt]
  omega

/-- The image of `{i | i < m}` under the cycle `(0 1 ⋯ m)` is `{i | 1 ≤ i ≤ m}`. -/
theorem initialSegment_map_cycleRange {n m : ℕ} (hm : m ≤ n) :
    (initialSegment (n + 1) m).map (Fin.cycleRange (⟨m, by omega⟩ : Fin (n + 1))).toEmbedding =
      Finset.univ.filter fun i : Fin (n + 1) => 1 ≤ i.val ∧ i.val < m + 1 := by
  ext k
  simp only [initialSegment, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Fin.coe_cycleRange_of_lt (show i < ⟨m, by omega⟩ from hi)]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨k.val - 1, by omega⟩, by simp; omega, ?_⟩
    ext
    rw [Fin.coe_cycleRange_of_lt (show (⟨k.val - 1, by omega⟩ : Fin (n + 1)) < ⟨m, by omega⟩
      from by simp [Fin.lt_def]; omega)]
    simp; omega

/-- Aomoto's recurrence along initial segments. -/
theorem aomoto_initialSegment_step {n : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 1 / 2 ≤ c.re)
    {m : ℕ} (hm : m ≤ n) :
    (a + ((n : ℂ) - m) * c) * aomotoIntegral (n + 1) a b c (initialSegment (n + 1) m) =
      (a + b + (2 * (n : ℂ) - m) * c) *
          aomotoIntegral (n + 1) a b c (initialSegment (n + 1) (m + 1)) := by
  set S := Finset.univ.filter fun i : Fin (n + 1) => 1 ≤ i.val ∧ i.val < m + 1 with hSdef
  have hS0 : (0 : Fin (n + 1)) ∉ S := by simp [hSdef]
  have hmap := initialSegment_map_cycleRange (n := n) hm
  have hcard : S.card = m := by
    rw [hSdef, ← hmap, Finset.card_map, card_initialSegment (by omega)]
  have hins : insert 0 S = initialSegment (n + 1) (m + 1) := by
    ext k
    simp only [hSdef, initialSegment, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · simp
      · exact h
    · intro h
      by_cases hk : k.val = 0
      · left; ext; exact hk
      · right; omega
  have h := aomoto_step ha hb hc hS0
  rw [hcard, hins] at h
  rw [← aomotoIntegral_map_perm a b c (initialSegment (n + 1) m)
      (Fin.cycleRange ⟨m, by omega⟩), hmap]
  exact h

/-- Aomoto's integral with empty index set is the Selberg integral. -/
theorem aomotoIntegral_empty (N : ℕ) (a b c : ℂ) : aomotoIntegral N a b c ∅ =
    selbergIntegral N a b c := by
  simp [aomotoIntegral, selbergIntegral, monomialProduct]

/-- Aomoto's formula for `Re c ≥ 1/2`: the integral of `t₁ ⋯ tₘ Φ(t)` is
`∏_{j<m} (a + (N-1-j)c)/(a + b + (2N-2-j)c)` times the Selberg integral. -/
theorem aomoto_prod {N : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (hc : 1 / 2 ≤ c.re)
    {m : ℕ} (hm : m ≤ N) :
    aomotoIntegral N a b c (initialSegment N m) =
      (∏ j ∈ Finset.range m, aomotoFactor N a b c j) * selbergIntegral N a b c := by
  induction m with
  | zero =>
    rw [← aomotoIntegral_empty]
    simp [initialSegment]
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hstep := aomoto_initialSegment_step ha hb hc (n := n) (m := m) (by omega)
    rw [Finset.prod_range_succ, mul_comm _ (aomotoFactor _ _ _ _ m), mul_assoc, ← ih (by omega)]
    have hden : a + b + (2 * (n : ℂ) - m) * c ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.zero_re] at this
      have hnm : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      norm_num at this
      nlinarith
    unfold aomotoFactor
    have e1 : (((n + 1 - 1 - m : ℕ) : ℂ)) = (n : ℂ) - m := by
      rw [show n + 1 - 1 - m = n - m by omega, Nat.cast_sub (by omega)]
    have e2 : (((2 * (n + 1) - 2 - m : ℕ) : ℂ)) = 2 * (n : ℂ) - m := by
      rw [show 2 * (n + 1) - 2 - m = 2 * n - m by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [e1, e2, div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination -hstep

/-- Multiplying the integrand by `t₁ ⋯ t_N` shifts `a` to `a + 1`. -/
theorem monomialProduct_univ_mul_selbergIntegrand {N : ℕ} {a b c : ℂ} (ha : a ≠ 0) (t : Fin N → ℝ) :
    monomialProduct Finset.univ t * selbergIntegrand N a b c t =
        selbergIntegrand N (a + 1) b c t := by
  rw [selbergIntegrand_eq, selbergIntegrand_eq, monomialProduct, ← mul_assoc,
      ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold selbergWeight
  rw [add_sub_cancel_right]
  rcases eq_or_ne (t i) 0 with h0 | h0
  · rw [h0]
    simp [Complex.zero_cpow ha]
  · rw [cpow_eq_mul_cpow_sub_one (by exact_mod_cast h0) a]
    ring

/-- **The `a`-shift of the Selberg integral.** -/
theorem selbergIntegral_add_one {N : ℕ} {a b c : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 1 / 2 ≤ c.re) :
    selbergIntegral N (a + 1) b c =
      (∏ j ∈ Finset.range N, aomotoFactor N a b c j) * selbergIntegral N a b c := by
  rw [← aomoto_prod ha hb hc le_rfl]
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hiseg : initialSegment N N = Finset.univ := by ext i; simp [initialSegment]
  rw [hiseg, aomotoIntegral, selbergIntegral]
  exact setIntegral_congr_fun (measurableSet_unitCube N) fun t ht =>
    (monomialProduct_univ_mul_selbergIntegrand ha0 t).symm

/-! ### Reflection `t ↦ 1 - t` -/

/-- The reflection `t ↦ 1 - t` is an involution. -/
theorem reflectUnitCube_reflectUnitCube {N : ℕ} (t : Fin N → ℝ) : reflectUnitCube
    (reflectUnitCube t) = t := by
  ext i; simp [reflectUnitCube]

/-- The reflection `t ↦ 1 - t` is measurable. -/
theorem measurable_reflectUnitCube (N : ℕ) : Measurable (reflectUnitCube (N := N)) := by
  unfold reflectUnitCube; fun_prop

/-- The reflection `t ↦ 1 - t` preserves Lebesgue measure. -/
theorem measurePreserving_reflectUnitCube (N : ℕ) : MeasurePreserving (reflectUnitCube (N := N)) :=
  volume_preserving_pi fun _ => Measure.measurePreserving_sub_left volume (1 : ℝ)

/-- The reflection `t ↦ 1 - t` is a measurable embedding. -/
theorem measurableEmbedding_reflectUnitCube (N : ℕ) : MeasurableEmbedding
    (reflectUnitCube (N := N)) :=
  MeasurableEmbedding.of_measurable_inverse (measurable_reflectUnitCube N)
    (by
      have : Set.range (reflectUnitCube (N := N)) = Set.univ :=
        Set.eq_univ_of_forall fun t => ⟨reflectUnitCube t, reflectUnitCube_reflectUnitCube t⟩
      rw [this]; exact MeasurableSet.univ)
    (measurable_reflectUnitCube N) reflectUnitCube_reflectUnitCube

/-- The unit cube is invariant under `t ↦ 1 - t`. -/
theorem reflectUnitCube_preimage_unitCube (N : ℕ) : reflectUnitCube ⁻¹' unitCube N =
    unitCube N := by
  ext t
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, reflectUnitCube, Set.mem_Icc]
  exact ⟨fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩,
    fun h i => ⟨by linarith [(h i).2], by linarith [(h i).1]⟩⟩

/-- Integrals over the unit cube are invariant under `t ↦ 1 - t`. -/
theorem integral_unitCube_reflectUnitCube {N : ℕ} (g : (Fin N → ℝ) → ℂ) :
    ∫ t in unitCube N, g (reflectUnitCube t) = ∫ t in unitCube N, g t := by
  conv_lhs => rw [← reflectUnitCube_preimage_unitCube N]
  exact (measurePreserving_reflectUnitCube N).setIntegral_preimage_emb
    (measurableEmbedding_reflectUnitCube N) _ _

/-- The reflection `t ↦ 1 - t` exchanges the parameters `a` and `b` of the integrand. -/
theorem selbergIntegrand_reflectUnitCube (N : ℕ) (a b c : ℂ) (t : Fin N → ℝ) :
    selbergIntegrand N a b c (reflectUnitCube t) = selbergIntegrand N b a c t := by
  rw [selbergIntegrand_eq, selbergIntegrand_eq]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [selbergWeight, reflectUnitCube]
    push_cast
    rw [sub_sub_cancel]
    ring
  · unfold vandermondeAbsPow
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [reflectUnitCube, show 1 - t i - (1 - t j) = -(t i - t j) by ring, abs_neg]

/-- **Symmetry** of the Selberg integral in `a` and `b`. -/
theorem selbergIntegral_comm (N : ℕ) (a b c : ℂ) : selbergIntegral N a b c =
    selbergIntegral N b a c := by
  unfold selbergIntegral
  rw [← integral_unitCube_reflectUnitCube]
  simp only [selbergIntegrand_reflectUnitCube]

end DLMF.Selberg
end
end
