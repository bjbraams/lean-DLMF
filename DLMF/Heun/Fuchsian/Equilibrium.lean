/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Heun.Basic.Definitions
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real equilibrium configurations for Stieltjes polynomials

Positive fixed charges and repelling roots on the intervening intervals of DLMF 31.15.5
and 31.15.6. A continuous product attains its maximum on the closed interval constraints.
The maximum is positive and hence interior and free of collisions. Its logarithmic
derivatives give the equilibrium equations.
-/

public noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace DLMF.Heun

/-- A point between consecutive singularities is distinct from every singularity. -/
theorem stieltjes_mem_Ioo_ne {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    {j : Fin N} {t : ℝ} (ht : t ∈ Ioo (a j.castSucc) (a j.succ)) (k : Fin (N + 1)) :
    t ≠ a k := by
  by_cases hk : k ≤ j.castSucc
  · exact (lt_of_le_of_lt (ha.monotone hk) ht.1).ne'
  · have hk' : j.succ ≤ k := by
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge hk)))
    exact (lt_of_lt_of_le ht.2 (ha.monotone hk')).ne

/-- Product of weighted distances for the equilibrium problem. -/
private def equilibriumProduct {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a γ : κ → ℝ) (x : ι → ℝ) : ℝ :=
  (∏ i, ∏ k, |x i - a k| ^ γ k) * ∏ i, ∏ j ∈ Finset.univ.erase i, |x i - x j|

/-- Logarithmic interaction energy of the configuration. -/
private def equilibriumLog {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a γ : κ → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ k, γ k * Real.log (x i - a k)) +
    ∑ i, ∑ j ∈ Finset.univ.erase i, Real.log (x i - x j)

/-- The distance product is positive on admissible configurations. -/
private theorem equilibriumProduct_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a γ : κ → ℝ} {x : ι → ℝ} (hx : Function.Injective x) (hxa : ∀ i k, x i ≠ a k) :
    0 < equilibriumProduct a γ x :=
  mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun k _ =>
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hxa i k))) _)
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
      abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm)))

/-- The interaction energy is the logarithm of the distance product. -/
private theorem equilibriumLog_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a γ : κ → ℝ} {x : ι → ℝ} (hx : Function.Injective x) (hxa : ∀ i k, x i ≠ a k) :
    equilibriumLog a γ x = Real.log (equilibriumProduct a γ x) := by
  have h1 (i : ι) (k : κ) : 0 < |x i - a k| ^ γ k :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hxa i k))) _
  have h2 (i j : ι) (hj : j ∈ Finset.univ.erase i) : 0 < |x i - x j| :=
    abs_pos.mpr (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hj).symm))
  rw [equilibriumProduct, Real.log_mul
    (Finset.prod_pos fun i _ => Finset.prod_pos fun k _ => h1 i k).ne'
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => h2 i j hj).ne',
    Real.log_prod (fun i _ => (Finset.prod_pos fun k _ => h1 i k).ne'),
    Real.log_prod (fun i _ => (Finset.prod_pos fun j hj => h2 i j hj).ne')]
  simp_rw [Real.log_prod (fun k _ => (h1 _ k).ne'), Real.log_prod (fun j hj => (h2 _ j hj).ne')]
  simp only [equilibriumLog, Real.log_abs,
    Real.log_rpow (abs_pos.mpr (sub_ne_zero.mpr (hxa _ _)))]

/-- Derivative of the logarithmic energy when one coordinate varies. -/
private theorem hasDerivAt_equilibriumLog_update {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {a γ : κ → ℝ} {x : ι → ℝ}
    (hx : Function.Injective x) (hxa : ∀ i k, x i ≠ a k) (i : ι) :
    HasDerivAt (fun t => equilibriumLog a γ (Function.update x i t))
      ((∑ k, γ k / (x i - a k)) + 2 * ∑ j ∈ Finset.univ.erase i, 1 / (x i - x j)) (x i) := by
  let d : ι → ℝ := fun j => if j = i then 1 else 0
  have hU (j : ι) : HasDerivAt (fun t => Function.update x i t j) (d j) (x i) := by
    by_cases h : j = i
    · subst j
      simpa [d] using hasDerivAt_id' (x i)
    · simpa only [Function.update_of_ne h, d, h, ↓reduceIte] using hasDerivAt_const (x i) (x j)
  have he (j : ι) (k : κ) :
      HasDerivAt (fun t => γ k * Real.log (Function.update x i t j - a k))
        (γ k * (d j / (x j - a k))) (x i) := by
    have hu : HasDerivAt (fun t => Function.update x i t j - a k) (d j) (x i) :=
      (hU j).sub_const (a k)
    rw [show d j / (x j - a k) = (x j - a k)⁻¹ * d j by ring]
    have hl : HasDerivAt Real.log (x j - a k)⁻¹ (Function.update x i (x i) j - a k) := by
      simpa using Real.hasDerivAt_log (sub_ne_zero.mpr (hxa j k))
    exact (hl.comp (x i) hu).const_mul (γ k)
  have hs (j k : ι) (hk : k ∈ Finset.univ.erase j) :
      HasDerivAt (fun t => Real.log (Function.update x i t j - Function.update x i t k))
        ((d j - d k) / (x j - x k)) (x i) := by
    have hu : HasDerivAt (fun t => Function.update x i t j - Function.update x i t k)
        (d j - d k) (x i) := (hU j).sub (hU k)
    rw [show (d j - d k) / (x j - x k) = (x j - x k)⁻¹ * (d j - d k) by ring]
    have hl : HasDerivAt Real.log (x j - x k)⁻¹
        (Function.update x i (x i) j - Function.update x i (x i) k) := by
      simpa using Real.hasDerivAt_log (sub_ne_zero.mpr (hx.ne (Finset.ne_of_mem_erase hk).symm))
    exact hl.comp (x i) hu
  have hD := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => he j k).add
      (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun k hk => hs j k hk)
  refine hD.congr_deriv ?_
  have hsum : ∑ j : ι, ∑ k : κ, γ k * (d j / (x j - a k)) = ∑ k, γ k / (x i - a k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [d, div_eq_mul_inv]
    · intro j _ hj
      simp [d, hj]
    · simp
  have hfirst : ∑ j : ι, ∑ k : ι, d j / (x j - x k) =
      ∑ k ∈ Finset.univ.erase i, 1 / (x i - x k) := by
    rw [Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        sub_self, div_zero, zero_add]
    · intro j _ hj
      simp [d, hj]
    · simp
  have hsecond : ∑ j : ι, ∑ k : ι, d k / (x j - x k) =
      -(∑ k ∈ Finset.univ.erase i, 1 / (x i - x k)) := by
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        sub_self, div_zero, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← neg_sub (x i) (x k), div_neg]
    · intro j _ hj
      simp [d, hj]
    · simp
  rw [hsum]
  have hfull (j : ι) : ∑ k ∈ Finset.univ.erase j, (d j - d k) / (x j - x k) =
      ∑ k, (d j - d k) / (x j - x k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_div, zero_add]
  simp_rw [hfull, sub_div, Finset.sum_sub_distrib]
  rw [hfirst, hsecond]
  ring

/-- There is a collision-free equilibrium of the prescribed number of roots in each gap. -/
theorem exists_stieltjes_equilibrium {N : ℕ} {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (hγ : ∀ k, 0 < γ k) (m : Fin N → ℕ) :
    ∃ x : (Σ j : Fin N, Fin (m j)) → ℝ, Function.Injective x ∧
      (∀ i, x i ∈ Ioo (a i.1.castSucc) (a i.1.succ)) ∧
      ∀ i, (∑ k, γ k / (x i - a k)) +
        2 * (∑ l ∈ Finset.univ.erase i, 1 / (x i - x l)) = 0 := by
  classical
  let ι := Σ j : Fin N, Fin (m j)
  let A (i : ι) := a i.1.castSucc
  let B (i : ι) := a i.1.succ
  let C : Set (ι → ℝ) := Set.univ.pi fun i => Icc (A i) (B i)
  have hC : IsCompact C := isCompact_univ_pi fun _ => isCompact_Icc
  have hAB (i : ι) : A i < B i := ha (Fin.castSucc_lt_succ (i := i.1))
  let x₀ (i : ι) := A i + (((i.2.val : ℝ) + 1) / ((m i.1 : ℝ) + 1)) * (B i - A i)
  have hx₀ (i : ι) : x₀ i ∈ Ioo (A i) (B i) := by
    have hp : (0 : ℝ) < ((i.2.val : ℝ) + 1) / ((m i.1 : ℝ) + 1) := by positivity
    have hq : ((i.2.val : ℝ) + 1) / ((m i.1 : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact add_lt_add_of_lt_of_le (by exact_mod_cast i.2.isLt) le_rfl
    have hp' := mul_pos hp (sub_pos.mpr (hAB i))
    have hq' := mul_lt_mul_of_pos_right hq (sub_pos.mpr (hAB i))
    dsimp only [x₀]
    constructor <;> linarith
  have hsep {i j : ι} (hij : i.1 < j.1) : B i ≤ A j := by
    apply ha.monotone
    exact Fin.le_def.mpr (Fin.lt_def.mp hij)
  have hx₀i : Function.Injective x₀ := by
    intro i j h
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim ((hx₀ i).2.not_ge ((hsep hlt).trans ((hx₀ j).1.le.trans_eq h.symm)))
    · rcases i with ⟨i, k⟩
      rcases j with ⟨j, l⟩
      change i = j at heq
      subst j
      have h' : (k.val : ℝ) + 1 = (l.val : ℝ) + 1 := by
        dsimp [x₀, A, B] at h
        have hne : a i.succ - a i.castSucc ≠ 0 :=
          sub_ne_zero.mpr (ha (Fin.castSucc_lt_succ (i := i))).ne'
        exact (div_left_inj₀ (show (m i : ℝ) + 1 ≠ 0 by positivity)).mp
          (mul_right_cancel₀ hne (add_left_cancel h))
      exact congrArg (Sigma.mk i) (Fin.ext (by exact_mod_cast add_right_cancel h'))
    · exact False.elim ((hx₀ j).2.not_ge ((hsep hgt).trans ((hx₀ i).1.le.trans_eq h)))
  have hc : Continuous (equilibriumProduct (ι := ι) a γ) := by
    unfold equilibriumProduct
    apply Continuous.mul
    · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun k _ =>
        (Real.continuous_rpow_const (hγ k).le).comp
          (((continuous_apply i).sub continuous_const).abs)
    · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((continuous_apply i).sub (continuous_apply j)).abs
  have hx₀C : x₀ ∈ C := fun i _ => Ioo_subset_Icc_self (hx₀ i)
  obtain ⟨x, hxC, hmax⟩ := hC.exists_isMaxOn ⟨x₀, hx₀C⟩ hc.continuousOn
  have hxpos := (equilibriumProduct_pos hx₀i
    (fun i k => stieltjes_mem_Ioo_ne ha (hx₀ i) k)).trans_le (hmax hx₀C)
  have hxa (i : ι) (k : Fin (N + 1)) : x i ≠ a k := by
    intro he
    have hz : (∏ l, |x i - a l| ^ γ l) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [he, sub_self, abs_zero, Real.zero_rpow (hγ k).ne'])
    have : equilibriumProduct a γ x = 0 := by
      rw [equilibriumProduct, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_mul]
    exact hxpos.ne' this
  have hxi : Function.Injective x := by
    intro i j h
    by_contra hij
    have hz : (∏ l ∈ Finset.univ.erase i, |x i - x l|) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun he => hij he.symm, Finset.mem_univ j⟩)
      simp [h]
    have : equilibriumProduct a γ x = 0 := by
      have hz' : (∏ j, ∏ l ∈ Finset.univ.erase j, |x j - x l|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hz
      rw [equilibriumProduct, hz', mul_zero]
    exact hxpos.ne' this
  have hx (i : ι) : x i ∈ Ioo (A i) (B i) :=
    ⟨lt_of_le_of_ne (hxC i (mem_univ i)).1 (hxa i i.1.castSucc).symm,
      lt_of_le_of_ne (hxC i (mem_univ i)).2 (hxa i i.1.succ)⟩
  refine ⟨x, hxi, hx, fun i => ?_⟩
  let u := Function.update x i
  have hu : Continuous u := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simpa [u] using (continuous_id' : Continuous (fun t : ℝ => t))
    · simpa only [u, Function.update_of_ne h] using (continuous_const : Continuous fun _ : ℝ => x j)
  have hu0 : u (x i) = x := Function.update_eq_self _ _
  have huI : ∀ᶠ t in 𝓝 (x i), ∀ j, u t j ∈ Ioo (A j) (B j) := by
    rw [Filter.eventually_all]
    intro j
    apply ((continuous_apply j).comp hu).continuousAt
    rw [Function.comp_apply, hu0]
    exact isOpen_Ioo.mem_nhds (hx j)
  have hui : ∀ᶠ t in 𝓝 (x i), Function.Injective (u t) := by
    simp only [Function.Injective, Filter.eventually_all]
    intro j k
    by_cases h : j = k
    · exact Eventually.of_forall fun _ _ => h
    · apply Eventually.mono _ (fun _ hne he => absurd he hne)
      have hopen : IsOpen {v : ι → ℝ | v j ≠ v k} :=
        isOpen_ne_fun (continuous_apply j) (continuous_apply k)
      exact hu.continuousAt (hopen.mem_nhds (by rw [hu0]; exact hxi.ne h))
  have hLoc : IsLocalMax (fun t => equilibriumLog a γ (u t)) (x i) := by
    filter_upwards [huI, hui] with t ht htinj
    have hxlog := equilibriumLog_eq (γ := γ) hxi hxa
    have htne := fun j k => stieltjes_mem_Ioo_ne ha (ht j) k
    change equilibriumLog a γ (u t) ≤ equilibriumLog a γ (u (x i))
    rw [hu0, equilibriumLog_eq htinj htne, hxlog]
    exact Real.log_le_log (equilibriumProduct_pos htinj htne)
      (hmax (fun j _ => Ioo_subset_Icc_self (ht j)))
  exact hLoc.hasDerivAt_eq_zero (hasDerivAt_equilibriumLog_update hxi hxa i)

/-- Two ordered equilibria with the same gap labels coincide. -/
theorem eq_of_stieltjes_equilibrium {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a γ : Fin (N + 1) → ℝ} (ha : StrictMono a) (hγ : ∀ k, 0 < γ k)
    (b : ι → Fin N) {x y : ι → ℝ} (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ i, x i ∈ Ioo (a (b i).castSucc) (a (b i).succ))
    (hy : ∀ i, y i ∈ Ioo (a (b i).castSucc) (a (b i).succ))
    (hord : ∀ i j, x i < x j ↔ y i < y j)
    (hex : ∀ i, (∑ k, γ k / (x i - a k)) +
      2 * (∑ l ∈ Finset.univ.erase i, 1 / (x i - x l)) = 0)
    (hey : ∀ i, (∑ k, γ k / (y i - a k)) +
      2 * (∑ l ∈ Finset.univ.erase i, 1 / (y i - y l)) = 0) : x = y := by
  classical
  have monotoneForce {u v : ℝ} (hp : u * v > 0) (hle : u ≤ v) : 1 / v ≤ 1 / u := by
    rcases (mul_pos_iff.mp hp) with h | h
    · exact one_div_le_one_div_of_le h.1 hle
    · exact one_div_le_one_div_of_neg_of_le h.2 hle
  have strictForce {u v : ℝ} (hp : u * v > 0) (hlt : u < v) : 1 / v < 1 / u := by
    rcases (mul_pos_iff.mp hp) with h | h
    · exact one_div_lt_one_div_of_lt h.1 hlt
    · exact one_div_lt_one_div_of_neg_of_lt h.2 hlt
  have noGreater (u v : ι → ℝ) (hui : Function.Injective u)
      (hu : ∀ i, u i ∈ Ioo (a (b i).castSucc) (a (b i).succ))
      (hv : ∀ i, v i ∈ Ioo (a (b i).castSucc) (a (b i).succ))
      (ho : ∀ i j, u i < u j ↔ v i < v j)
      (heu : ∀ i, (∑ k, γ k / (u i - a k)) +
        2 * (∑ l ∈ Finset.univ.erase i, 1 / (u i - u l)) = 0)
      (hev : ∀ i, (∑ k, γ k / (v i - a k)) +
        2 * (∑ l ∈ Finset.univ.erase i, 1 / (v i - v l)) = 0) :
      ∀ i, u i ≤ v i := by
    intro i
    by_contra hi
    have hi' : v i < u i := lt_of_not_ge hi
    obtain ⟨j, -, hj⟩ :=
      Finset.exists_max_image Finset.univ (fun j => u j - v j) ⟨i, Finset.mem_univ _⟩
    have hji : v j < u j := by linarith [hj i (Finset.mem_univ i)]
    have hExt (k : Fin (N + 1)) : γ k / (u j - a k) < γ k / (v j - a k) := by
      have hsame : 0 < (v j - a k) * (u j - a k) := by
        by_cases hk : k ≤ (b j).castSucc
        · exact mul_pos (sub_pos.mpr ((ha.monotone hk).trans_lt (hv j).1))
            (sub_pos.mpr ((ha.monotone hk).trans_lt (hu j).1))
        · have hk' : (b j).succ ≤ k :=
            Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge hk)))
          exact mul_pos_of_neg_of_neg (sub_neg.mpr ((hv j).2.trans_le (ha.monotone hk')))
            (sub_neg.mpr ((hu j).2.trans_le (ha.monotone hk')))
      simpa only [mul_one_div] using mul_lt_mul_of_pos_left
        (strictForce hsame (sub_lt_sub_right hji (a k))) (hγ k)
    have hInt : ∑ l ∈ Finset.univ.erase j, 1 / (u j - u l) ≤
        ∑ l ∈ Finset.univ.erase j, 1 / (v j - v l) := by
      refine Finset.sum_le_sum fun l hl => ?_
      apply monotoneForce
      · rcases (lt_or_gt_of_ne (hui.ne (Finset.ne_of_mem_erase hl).symm)) with h | h
        · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((ho j l).mp h)) (sub_neg.mpr h)
        · exact mul_pos (sub_pos.mpr ((ho l j).mp h)) (sub_pos.mpr h)
      · linarith [hj l (Finset.mem_univ l)]
    have hExtSum := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => (hExt k).le)
      ⟨0, Finset.mem_univ _, hExt 0⟩
    linarith [heu j, hev j]
  exact funext fun i => le_antisymm (noGreater x y hxi hx hy hord hex hey i)
    (noGreater y x hyi hy hx (fun j k => (hord j k).symm) hey hex i)

end DLMF.Heun
