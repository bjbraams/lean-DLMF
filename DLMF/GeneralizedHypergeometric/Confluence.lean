/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic
import DLMF.GeneralizedHypergeometric.AnalyticProperties
import DLMF.GeneralizedHypergeometric.Convergence
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Confluence of generalized hypergeometric parameters

The confluence limits in DLMF 16.8.10–11 add an upper or lower
parameter and rescale the argument. Upper-parameter confluence holds
in every complex direction. Lower-parameter confluence holds in closed
sectors away from the negative real axis with the angle-dependent argument
restriction in the balanced case. Dominated convergence applies to the
coefficient series, with a geometric estimate for the lower-parameter
product in the balanced case.

## Main results

* `generalizedHypergeometric_upper_confluence`: Upper-parameter confluence along every complex
  direction to infinity
* `generalizedHypergeometric_lower_confluence`: Lower-parameter confluence with the full
  angle-dependent z restriction from the source
-/

public noncomputable section

open Complex Filter Finset Set MeasureTheory
open scoped Topology Real Nat

namespace DLMF.Hypergeometric

/-- A rising factorial divided by the matching power is a product of `1 + j/α`. -/
private lemma pochhammer_div_pow_eq_prod {α : ℂ} (hα : α ≠ 0) (k : ℕ) :
    pochhammer α k / α ^ k = ∏ j ∈ range k, (1 + j / α) := by
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, prod_range_succ, ← ih, pow_succ]
    field_simp

/-- Adding an upper parameter multiplies the coefficient by one rising factorial. -/
private lemma generalizedHypergeometricCoeff_cons (x : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    generalizedHypergeometricCoeff (x ::ₘ a) b n = pochhammer x n *
        generalizedHypergeometricCoeff a b n := by
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
      Multiset.prod_cons]
  ring

/-- The coefficient series converges absolutely in the open unit disk for p≤q+1. -/
private lemma summable_norm_generalizedHypergeometricCoeff_mul_pow_of_norm_lt_one {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1)
    (hb : LowerParametersRegular b) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => ‖generalizedHypergeometricCoeff a b n * w ^ n‖) := by
  have hr : (1 : ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (generalizedHypergeometricCoeff a b)).radius := by
    rw [generalizedScalarSeries_eq_gamma_smul hb,
      FormalMultilinearSeries.radius_smul_eq _ (gammaProduct_ne_zero hb)]
    by_cases hc : a.card ≤ b.card
    · rw [Complex.radius_regularizedHGFunSeries_eq_top hc]; exact le_top
    · exact Complex.radius_regularizedHGFunSeries_ge_one (by omega)
  have hlt : ((‖w‖₊ : NNReal) : ENNReal) <
      (FormalMultilinearSeries.ofScalars ℂ (generalizedHypergeometricCoeff a b)).radius :=
    lt_of_lt_of_le (by exact_mod_cast hw) hr
  have := (FormalMultilinearSeries.ofScalars ℂ
      (generalizedHypergeometricCoeff a b)).summable_norm_mul_pow hlt
  simpa only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow] using this

/-- Upper-parameter confluence along every complex direction to infinity. -/
@[dlmf 16.8.E10]
theorem generalizedHypergeometric_upper_confluence (a b : Multiset ℂ) (h : a.card ≤ b.card)
    (hb : LowerParametersRegular b) (z : ℂ) :
    Tendsto (fun α : ℂ => generalizedHypergeometric (α ::ₘ a) b (z / α)) (Bornology.cobounded ℂ)
      (𝓝 (generalizedHypergeometric a b z)) := by
  let R : ℝ := ‖z‖ + 1
  have hR0 : 0 < R := by positivity
  have hfar : ∀ᶠ α : ℂ in Bornology.cobounded ℂ, R ≤ ‖α‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop R
  have hsum : ∀ᶠ α : ℂ in Bornology.cobounded ℂ,
      generalizedHypergeometric (α ::ₘ a) b (z / α) = ∑' n,
          generalizedHypergeometricCoeff (α ::ₘ a) b n * (z / α) ^ n := by
    filter_upwards [hfar] with α hα
    have hα0 : 0 < ‖α‖ := lt_of_lt_of_le hR0 hα
    refine (generalizedHypergeometric_hasSum_disk (by simp; omega) hb ?_).tsum_eq.symm
    rw [norm_div, div_lt_one hα0]; linarith
  rw [← (generalizedHypergeometric_hasSum_entire h hb z).tsum_eq]
  refine Tendsto.congr' (EventuallyEq.symm hsum) ?_
  have hRz : ‖z / (R : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR0.le, div_lt_one hR0]; linarith
  refine tendsto_tsum_of_dominated_convergence
    (summable_norm_generalizedHypergeometricCoeff_mul_pow_of_norm_lt_one (a := (R : ℂ) ::ₘ a)
        (by simp; omega) hb hRz) ?_ ?_
  · intro k
    have hinv : Tendsto (fun α : ℂ => α⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
    have hprod : Tendsto (fun α : ℂ => ∏ j ∈ range k, (1 + (j : ℂ) * α⁻¹))
        (Bornology.cobounded ℂ) (𝓝 1) := by
      have := tendsto_finsetProd (range k) (fun j _ =>
        ((hinv.const_mul (j : ℂ)).const_add 1))
      simpa using this
    have := hprod.mul_const (generalizedHypergeometricCoeff a b k * z ^ k)
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [hfar] with α hα
    have hα0 : α ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR0 hα)
    simp only [← div_eq_mul_inv]
    rw [generalizedHypergeometricCoeff_cons, div_pow, ← pochhammer_div_pow_eq_prod hα0]
    ring
  · filter_upwards [hfar] with α hα k
    have hα0 : α ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR0 hα)
    have hR0' : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    have e1 : generalizedHypergeometricCoeff (α ::ₘ a) b k * (z / α) ^ k =
        (∏ j ∈ range k, (1 + j / α)) * (generalizedHypergeometricCoeff a b k * z ^ k) := by
      rw [generalizedHypergeometricCoeff_cons, div_pow, ← pochhammer_div_pow_eq_prod hα0]; ring
    have e2 : generalizedHypergeometricCoeff ((R : ℂ) ::ₘ a) b k * (z / R) ^ k =
        (∏ j ∈ range k, (1 + j / (R : ℂ))) * (generalizedHypergeometricCoeff a b k * z ^ k) := by
      rw [generalizedHypergeometricCoeff_cons, div_pow, ← pochhammer_div_pow_eq_prod hR0']; ring
    rw [e1, e2, norm_mul, norm_mul _ (generalizedHypergeometricCoeff a b k * z ^ k)]
    gcongr
    rw [norm_prod, norm_prod]
    gcongr with j _hj
    have hj : ‖(1 : ℂ) + j / R‖ = 1 + j / R := by
      rw [show (1 : ℂ) + j / R = ((1 + j / R : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hj]
    calc ‖(1 : ℂ) + j / α‖ ≤ 1 + j / ‖α‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_div, Complex.norm_natCast]
      _ ≤ 1 + j / R := by gcongr

namespace LowerConfluence

/-- A nonnegative real shift of a right-half-plane parameter increases its norm. -/
private lemma norm_le_norm_add_natCast_of_re_nonneg {β : ℂ} (hβ : 0 ≤ β.re) (j : ℕ) :
    ‖β‖ ≤ ‖β + j‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, natCast_re, natCast_im, add_zero]
  nlinarith [mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) j)]

/-- A closed sector avoiding the negative axis gives a uniform lower bound on each
shifted lower-parameter factor. -/
private lemma mul_norm_le_norm_add_natCast_of_arg {β : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hβ : |β.arg| ≤ Real.pi - δ) (j : ℕ) :
    Real.sin (δ / 2) * ‖β‖ ≤ ‖β + j‖ := by
  by_cases hre : 0 ≤ β.re
  · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.sin_le_one _)).trans
      (norm_le_norm_add_natCast_of_re_nonneg hre j)
  have harg : Real.pi / 2 ≤ |β.arg| :=
    (lt_of_not_ge (fun h => hre (abs_arg_le_pi_div_two_iff.mp h))).le
  have hpπ : |β.arg| ≤ Real.pi := by linarith
  have hsin : Real.sin (δ / 2) ≤ |Real.sin β.arg| := by
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ δ / 2 by linarith [Real.pi_pos])
      (show Real.pi - |β.arg| ≤ Real.pi / 2 by linarith)
      (show δ / 2 ≤ Real.pi - |β.arg| by linarith)
    rw [Real.sin_pi_sub] at hmono
    have hsign : Real.sin |β.arg| = |Real.sin β.arg| := by
      rcases le_total (0 : ℝ) β.arg with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          ((le_abs_self _).trans hpπ))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        have hh := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
          ((neg_le_abs _).trans hpπ)
        rw [Real.sin_neg] at hh
        linarith
    exact hmono.trans_eq hsign
  calc
    _ ≤ |Real.sin β.arg| * ‖β‖ := mul_le_mul_of_nonneg_right hsin (norm_nonneg _)
    _ = |β.im| := by rw [mul_comm, ← abs_of_nonneg (norm_nonneg β), ← abs_mul,
        norm_mul_sin_arg]
    _ ≤ ‖β + j‖ := by simpa only [add_im, natCast_im, add_zero] using abs_im_le_norm (β + j)

/-- In a product of normalized lower-parameter factors, sufficiently early or late terms
have uniform geometric decay. This gives a bound even at the limiting angular radius. -/
private lemma norm_lowerConfluenceProduct_le {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    ∃ M r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ β : ℂ, β ≠ 0 → (∀ j : ℕ, u * ‖β‖ ≤ ‖β + j‖) →
        ∀ n : ℕ, (∏ j ∈ range n, u * ‖β‖ / ‖β + j‖) ≤ M * r ^ n := by
  let s := (1 + u) / 2
  have hs : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  have hus : u < s := by dsimp only [s]; linarith
  let ρ := max (1 / 2 : ℝ) (u / s)
  have hρ : 0 < ρ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hρ1 : ρ < 1 := max_lt (by norm_num) ((div_lt_one hs).2 hus)
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / (1 - s))
  have hK2 : 2 ≤ K := by
    have hq := (div_lt_iff₀ (sub_pos.mpr hs1)).1 hK
    by_contra h
    have hk' : (K : ℝ) ≤ 2 := by exact_mod_cast (lt_of_not_ge h).le
    nlinarith [mul_le_mul_of_nonneg_right hk' (sub_pos.mpr hs1).le]
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let r := ρ ^ (K : ℝ)⁻¹
  refine ⟨ρ⁻¹, r, Real.rpow_nonneg hρ.le _,
    Real.rpow_lt_one hρ.le hρ1 (inv_pos.mpr hK0), fun β hβ hsep n => ?_⟩
  let k := n / K
  have hkn : k ≤ n := Nat.div_le_self _ _
  have hkK : k * K ≤ n := Nat.div_mul_le_self _ _
  have hkK' : (k : ℝ) * K ≤ n := by exact_mod_cast hkK
  have hnorm : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  let F (j : ℕ) := u * ‖β‖ / ‖β + j‖
  have hF0 (j : ℕ) : 0 ≤ F j := by dsimp only [F]; positivity
  have hF1 (j : ℕ) : F j ≤ 1 := by
    dsimp only [F]
    exact div_le_one_of_le₀ (hsep j) (norm_nonneg _)
  have hFρ (j : ℕ) (hj : s * ‖β‖ ≤ ‖β + j‖) : F j ≤ ρ := by
    refine (le_max_right _ _).trans' ?_
    dsimp only [F]
    calc
      _ ≤ u * ‖β‖ / (s * ‖β‖) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hs hnorm) hj
      _ = u / s := by field_simp
  have hsdom : ∃ S ⊆ range n, S.card = k ∧ ∀ j ∈ S, s * ‖β‖ ≤ ‖β + j‖ := by
    by_cases hn : (n : ℝ) ≤ 4 * ‖β‖
    · refine ⟨range k, range_mono hkn, card_range _, fun j hj => ?_⟩
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hj).le
      have hkj : (j : ℝ) ≤ (1 - s) * ‖β‖ := by
        have h := mul_le_mul_of_nonneg_right hjk hK0.le
        have hK' := (div_lt_iff₀ (sub_pos.mpr hs1)).1 hK
        nlinarith [h, mul_le_mul_of_nonneg_right hK'.le hnorm.le]
      have htriangle := norm_sub_le (β + (j : ℂ)) (j : ℂ)
      rw [add_sub_cancel_right, norm_natCast] at htriangle
      nlinarith
    · refine ⟨Ico (n - k) n, fun j hj => mem_range.mpr (mem_Ico.mp hj).2, ?_,
        fun j hj => ?_⟩
      · rw [Nat.card_Ico, Nat.sub_sub_self hkn]
      have hhalf : 2 * k ≤ n := by
        rw [mul_comm 2 k]
        exact (Nat.mul_le_mul_left k hK2).trans hkK
      have hsize : n ≤ 2 * j := by have := (mem_Ico.mp hj).1; omega
      have hjlarge : 2 * ‖β‖ ≤ (j : ℝ) := by
        have : (n : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hsize
        linarith
      have htriangle := norm_sub_le (β + (j : ℂ)) β
      rw [add_sub_cancel_left, norm_natCast] at htriangle
      nlinarith [mul_le_mul_of_nonneg_right hs1.le hnorm.le]
  obtain ⟨S, hS, hSc, hSf⟩ := hsdom
  have hprod : (∏ j ∈ range n, F j) ≤ ρ ^ k := by
    calc
      _ ≤ ∏ j ∈ range n, (if j ∈ S then ρ else 1) := by
        exact Finset.prod_le_prod₀ (fun j _ => hF0 j) fun j _ => by
          by_cases hj : j ∈ S
          · simpa only [ite_eq_left hj] using hFρ j (hSf j hj)
          · simpa only [ite_eq_right hj] using hF1 j
      _ = ρ ^ k := by
        rw [prod_ite, prod_const, prod_const, one_pow, mul_one, filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hS, hSc]
  have hfloor : (n : ℝ) * (K : ℝ)⁻¹ - 1 ≤ (k : ℝ) := by
    have hnat : n < (k + 1) * K := by
      simpa only [k, mul_comm K] using (Nat.lt_mul_div_succ n (by omega : 0 < K))
    have hcast : (n : ℝ) < ((k : ℝ) + 1) * K := by exact_mod_cast hnat
    rw [← div_eq_mul_inv]
    exact (sub_le_iff_le_add.mpr ((div_lt_iff₀ hK0).mpr hcast).le)
  calc
    _ ≤ ρ ^ k := hprod
    _ ≤ ρ ^ ((n : ℝ) * (K : ℝ)⁻¹ - 1) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hfloor
    _ = ρ⁻¹ * r ^ n := by
      rw [Real.rpow_sub hρ, Real.rpow_one, mul_comm (n : ℝ), Real.rpow_mul hρ.le,
        Real.rpow_natCast, div_eq_mul_inv, mul_comm]

end LowerConfluence

open LowerConfluence in
/-- Lower-parameter confluence with the full angle-dependent z restriction from the source. -/
@[dlmf 16.8.E11]
theorem generalizedHypergeometric_lower_confluence (a b : Multiset ℂ) (h : a.card ≤ b.card + 1)
    (hb : LowerParametersRegular b)
    (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Tendsto (fun β : ℂ => generalizedHypergeometric a (β ::ₘ b) (β * z))
      (comap norm atTop ⊓ 𝓟 {β : ℂ | β ≠ 0 ∧ |β.arg| ≤ Real.pi - δ ∧
        (a.card ≤ b.card ∨ (|β.arg| ≤ Real.pi / 2 ∧ ‖z‖ < 1) ∨
          (Real.pi / 2 ≤ |β.arg| ∧ ‖z‖ < |Real.sin β.arg|))})
      (𝓝 (generalizedHypergeometric a b z)) := by
  let S : Set ℂ := {β | β ≠ 0 ∧ |β.arg| ≤ Real.pi - δ ∧
    (a.card ≤ b.card ∨ (|β.arg| ≤ Real.pi / 2 ∧ ‖z‖ < 1) ∨
      (Real.pi / 2 ≤ |β.arg| ∧ ‖z‖ < |Real.sin β.arg|))}
  let l := comap (norm : ℂ → ℝ) atTop ⊓ 𝓟 S
  change Tendsto _ l _
  by_cases hl : l = ⊥
  · rw [hl]; exact tendsto_bot
  let : NeBot l := ⟨hl⟩
  have hS : ∀ᶠ β : ℂ in l, β ∈ S :=
    (eventually_principal.mpr (fun _ hβ => hβ)).filter_mono inf_le_right
  let σ := Real.sin (δ / 2)
  have hσ : 0 < σ := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [hδπ, Real.pi_pos])
  have hValid (β : ℂ) (hβ : β ∈ S) : LowerParametersRegular (β ::ₘ b) := by
    intro x hx j
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · rw [ne_eq, eq_neg_iff_add_eq_zero]
      have hn : 0 < ‖x + j‖ := (mul_pos hσ (norm_pos_iff.mpr hβ.1)).trans_le
        (mul_norm_le_norm_add_natCast_of_arg hδ hβ.2.1 j)
      exact norm_pos_iff.mp hn
    · exact hb x hx j
  have hz : a.card ≤ b.card ∨ ‖z‖ < 1 := by
    obtain ⟨β, hβ⟩ := hS.exists
    rcases hβ.2.2 with h | ⟨_, hz⟩ | ⟨_, hz⟩
    · exact Or.inl h
    · exact Or.inr hz
    · exact Or.inr (hz.trans_le (Real.abs_sin_le_one _))
  let C := generalizedHypergeometricCoeff a b
  let G (β : ℂ) (n : ℕ) := generalizedHypergeometricCoeff a (β ::ₘ b) n * (β * z) ^ n
  have hG (β : ℂ) (n : ℕ) : G β n = C n * ∏ j ∈ range n, ((β * z) / (β + j)) := by
    dsimp only [C, G, generalizedHypergeometricCoeff, pochhammerProduct]
    rw [Multiset.map_cons, Multiset.prod_cons, prod_div_distrib, prod_const, card_range]
    have hp := pochhammer_mul_pow β 1 n
    simp only [one_pow, mul_one] at hp
    rw [← hp]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hG' {β : ℂ} (hβ : β ≠ 0) (n : ℕ) :
      G β n = (C n * z ^ n) * ∏ j ∈ range n, (1 + (j : ℂ) * β⁻¹)⁻¹ := by
    rw [hG]
    have he (j : ℕ) : β * z / (β + j) = z * (1 + (j : ℂ) * β⁻¹)⁻¹ := by
      by_cases hj : β + j = 0
      · have hj' : 1 + (j : ℂ) * β⁻¹ = 0 := by
          field_simp
          linear_combination hj
        rw [hj, hj', div_zero, inv_zero, mul_zero]
      · have hj' : 1 + (j : ℂ) * β⁻¹ ≠ 0 := by
          intro h0
          apply hj
          field_simp at h0
          linear_combination h0
        field_simp [hβ, hj, hj']
    simp only [he, prod_mul_distrib, prod_const, card_range, mul_assoc]
  have hfun : ∀ᶠ β : ℂ in l, generalizedHypergeometric a (β ::ₘ b) (β * z) = ∑' n, G β n := by
    filter_upwards [hS] with β hβ
    exact (generalizedHypergeometric_hasSum_entire (by simp; omega) (hValid β hβ) _).tsum_eq.symm
  have hsum : generalizedHypergeometric a b z = ∑' n, C n * z ^ n := by
    rcases hz with hpq | hz
    · exact (generalizedHypergeometric_hasSum_entire hpq hb _).tsum_eq.symm
    · exact (generalizedHypergeometric_hasSum_disk h hb hz).tsum_eq.symm
  have hterm (n : ℕ) : Tendsto (fun β : ℂ => G β n) l (𝓝 (C n * z ^ n)) := by
    have hl' : l ≤ Bornology.cobounded ℂ := by
      rw [← comap_norm_atTop]
      exact inf_le_left
    have hinv : Tendsto (fun β : ℂ => β⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl'
    have hfactor (j : ℕ) : Tendsto (fun β : ℂ => (1 + (j : ℂ) * β⁻¹)⁻¹) l (𝓝 1) := by
      simpa only [mul_zero, add_zero, inv_one] using
        ((hinv.const_mul (j : ℂ)).const_add 1).inv₀ (by simp)
    have hprod := tendsto_finsetProd (range n) (fun j _ => hfactor j)
    simp only [prod_const_one] at hprod
    have hh := hprod.const_mul (C n * z ^ n)
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hS] with β hβ
    exact (hG' hβ.1 n).symm
  rw [hsum]
  refine Tendsto.congr' (by filter_upwards [hfun] with β hβ; exact hβ.symm) ?_
  by_cases hpq : a.card ≤ b.card
  · let w := z / (σ : ℂ)
    have hr : (FormalMultilinearSeries.ofScalars ℂ C).radius = ⊤ := by
      dsimp only [C]
      rw [generalizedScalarSeries_eq_gamma_smul hb,
        FormalMultilinearSeries.radius_smul_eq _ (gammaProduct_ne_zero hb),
        Complex.radius_regularizedHGFunSeries_eq_top hpq]
    have hm : Summable (fun n : ℕ => ‖C n * w ^ n‖) := by
      have hw : ((‖w‖₊ : NNReal) : ENNReal) <
          (FormalMultilinearSeries.ofScalars ℂ C).radius := by rw [hr]; exact ENNReal.coe_lt_top
      simpa only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm, norm_mul, norm_pow] using
        (FormalMultilinearSeries.ofScalars ℂ C).summable_norm_mul_pow hw
    refine tendsto_tsum_of_dominated_convergence hm hterm ?_
    filter_upwards [hS] with β hβ n
    rw [hG, norm_mul, norm_prod, norm_mul, norm_pow,
      show ‖w‖ ^ n = ∏ _j ∈ range n, ‖w‖ by rw [prod_const, card_range]]
    refine mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (norm_nonneg _)
    intro j _
    rw [show ‖w‖ = ‖z‖ / σ by simp only [w, norm_div, norm_real, Real.norm_of_nonneg hσ.le],
      norm_div, norm_mul, mul_comm ‖β‖]
    calc
      _ ≤ (‖z‖ * ‖β‖) / (σ * ‖β‖) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hσ (norm_pos_iff.mpr hβ.1))
          (mul_norm_le_norm_add_natCast_of_arg hδ hβ.2.1 j)
      _ = _ := by field_simp [norm_ne_zero_iff.mpr hβ.1]
  · have hz' := hz.resolve_left hpq
    obtain ⟨M, r, hr, hr1, hB⟩ := norm_lowerConfluenceProduct_le (norm_nonneg z) hz'
    have hm : Summable (fun n : ℕ => M * ‖C n * (r : ℂ) ^ n‖) :=
      (summable_norm_generalizedHypergeometricCoeff_mul_pow_of_norm_lt_one h hb
        (by rwa [norm_real, Real.norm_of_nonneg hr])).mul_left M
    refine tendsto_tsum_of_dominated_convergence hm hterm ?_
    filter_upwards [hS] with β hβ n
    have hsep (j : ℕ) : ‖z‖ * ‖β‖ ≤ ‖β + j‖ := by
      rcases hβ.2.2.resolve_left hpq with ⟨ha, hz⟩ | ⟨_, hz⟩
      · exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans
          (norm_le_norm_add_natCast_of_re_nonneg (abs_arg_le_pi_div_two_iff.mp ha) j)
      · calc
          _ ≤ |Real.sin β.arg| * ‖β‖ := mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)
          _ = |β.im| := by rw [mul_comm, ← abs_of_nonneg (norm_nonneg β), ← abs_mul,
              norm_mul_sin_arg]
          _ ≤ ‖β + j‖ := by
            simpa only [add_im, natCast_im, add_zero] using abs_im_le_norm (β + j)
    rw [hG, norm_mul, norm_prod, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr]
    simp only [norm_div, norm_mul, mul_comm ‖β‖]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hB β hβ.1 hsep n) (norm_nonneg _)

end DLMF.Hypergeometric
