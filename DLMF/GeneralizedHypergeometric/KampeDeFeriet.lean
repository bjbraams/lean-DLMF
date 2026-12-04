/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.MultipleSeries
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.Gamma.Pochhammer
import DLMF.Hypergeometric.FiniteConvolution
import DLMF.Hypergeometric.Saalschutz
import DLMF.Hypergeometric.TerminatingSummations
import DLMF.Hypergeometric.EulerIntegral
import DLMFMathlib.Analysis.Complex.IntegerLattice
import DLMFMathlib.Analysis.Complex.NonInteger
import Mathlib.Topology.Algebra.Polynomial
import DLMF.GeneralizedHypergeometric.Thomae
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMF.Hypergeometric.Basic.ParameterAnalyticity
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Kampé de Fériet transformations and finite summations

The mathematical specifications are Rao–Lakshminarayanan, *Generalized
Hypergeometric Functions* (2018), §7.8, (7.109)–(7.146). Unnormalized series
use global regularity only in unbounded indices; terminating indices require
nonvanishing denominators only through their final degree. Nonterminating identities
carry absolute-summability conclusions or hypotheses. Upper parameter termination is retained
in the two-index family, including triangular termination by `(-N)_(m+n)`.

## Main results

* `summable_term_one`: Absolute convergence at `(1,1)` on the excess domain of Rao–Lakshminarayanan
  (7.110)
* `euler_transformation`: The general Euler transformation, labelled Proposition,
  Rao–Lakshminarayanan (7.111)–(7.112)
* `terminating_to_coupled`: The K-to-H transformation, labelled Proposition, Rao–Lakshminarayanan
  (7.127)
* `coupled_reduction_complementary`: First labelled Corollary, Rao–Lakshminarayanan (7.131)
* `coupled_reduction_shared_lower`: Second labelled Corollary, Rao–Lakshminarayanan (7.132)
* `triangular_transformation`: Triangular terminating transformation, labelled Proposition,
  Rao–Lakshminarayanan (7.134)
* `carlitz_sum`: First Carlitz finite sum, Rao–Lakshminarayanan (7.139)–(7.142)
* `carlitz_complementary_sum`: Second Carlitz finite sum, Rao–Lakshminarayanan (7.143)
* `carlitz_triangular_sum`: Triangular Carlitz finite sum, Rao–Lakshminarayanan (7.146)
* `unit_argument_reduction`: The labelled Corollary (7.123), Rao–Lakshminarayanan §7.8
-/

public noncomputable section
open Complex Finset Filter
open scoped Nat Topology
namespace DLMF.Hypergeometric.KampeDeFeriet

private theorem norm_pochhammer_le_shift {d : ℂ} {n : ℕ} (hn : -2 * d.re ≤ (n : ℝ))
    (m : ℕ) : ‖pochhammer d m‖ ≤ ‖pochhammer (d + n) m‖ := by
  have hp (z : ℂ) : ‖pochhammer z m‖ = ∏ j ∈ Finset.range m, ‖z + (j : ℂ)‖ := by
    simpa only [one_pow, mul_one, norm_prod] using congrArg norm (pochhammer_mul_pow z 1 m)
  rw [hp, hp]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im,
    natCast_re, natCast_im, add_zero]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h₂ : 0 ≤ (2 * d.re + 2 * (j : ℝ) + (n : ℝ)) := by linarith only [hn, hj]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h₂]

private theorem norm_pochhammer_coupling_le_one {d : ℂ} (hd : ∀ j : ℕ, d ≠ -(j : ℂ))
    {n : ℕ} (hn : -2 * d.re ≤ (n : ℝ)) (m : ℕ) :
    ‖pochhammer d m * pochhammer d n / pochhammer d (m + n)‖ ≤ 1 := by
  have h : pochhammer d (m + n) = pochhammer d n * pochhammer (d + n) m := by
    rw [add_comm, pochhammer_add]
  have hn₀ := pochhammer_ne_zero_of_not_neg_nat hd n
  have hnm₀ : pochhammer (d + n) m ≠ 0 := by
    intro hz
    exact pochhammer_ne_zero_of_not_neg_nat hd (m + n) (by rw [h, hz, mul_zero])
  have hpos := norm_pos_iff.mpr (mul_ne_zero hn₀ hnm₀)
  rw [h, norm_div, div_le_one hpos, norm_mul, norm_mul, mul_comm ‖pochhammer d m‖]
  gcongr
  exact norm_pochhammer_le_shift hn m

private theorem norm_pochhammer_coupling_bounded {d : ℂ} (hd : ∀ j : ℕ, d ≠ -(j : ℂ)) :
    ∃ C : ℝ, ∀ m n : ℕ,
      ‖pochhammer d m * pochhammer d n / pochhammer d (m + n)‖ ≤ C := by
  obtain ⟨M, hM⟩ := exists_nat_ge (-2 * d.re)
  let F (p : ℕ × ℕ) := ‖pochhammer d p.1 * pochhammer d p.2 / pochhammer d (p.1 + p.2)‖
  let S := (Finset.range M) ×ˢ (Finset.range M)
  let C := 1 + ∑ p ∈ S, F p
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C, fun m n => ?_⟩
  by_cases hn : M ≤ n
  · exact (norm_pochhammer_coupling_le_one hd (hM.trans (Nat.cast_le.mpr hn)) m).trans hC
  by_cases hm : M ≤ m
  · rw [mul_comm, add_comm m n]
    exact (norm_pochhammer_coupling_le_one hd (hM.trans (Nat.cast_le.mpr hm)) n).trans hC
  have hp : (m, n) ∈ S := by simpa [S] using And.intro (Nat.lt_of_not_ge hm) (Nat.lt_of_not_ge hn)
  exact (Finset.single_le_sum (f := F) (fun _ _ => norm_nonneg _) hp).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Absolute convergence at `(1,1)` on the excess domain of
Rao–Lakshminarayanan (7.110). -/
theorem summable_term_one {B B' D D' : Multiset ℂ} {d : ℂ}
    (hB : B.card = D.card + 2) (hB' : B'.card = D'.card + 2)
    (hd : LowerParametersRegular {d})
    (hD : LowerParametersRegular D) (hD' : LowerParametersRegular D')
    (h₁ : 0 < (d + D.sum - B.sum).re) (h₂ : 0 < (d + D'.sum - B'.sum).re) :
    Summable (term ∅ B B' {d} D D' 1 1) := by
  have hd' : ∀ j : ℕ, d ≠ -(j : ℂ) := hd d (by simp)
  have hfactor {U V : Multiset ℂ} (hUV : U.card = V.card + 2) (hV : LowerParametersRegular V)
      (hex : 0 < (d + V.sum - U.sum).re) :
      Summable (generalizedHypergeometricCoeff U (d ::ₘ V)) := by
    have hr : LowerParametersRegular (d ::ₘ V) := by
      intro c hc
      rcases Multiset.mem_cons.mp hc with rfl | hc
      · exact hd'
      · exact hV c hc
    exact (generalizedHypergeometric_one_hasSum (by simpa using hUV) hr
      (by simpa only [parameterExcess, Multiset.sum_cons] using hex)).summable
  obtain ⟨C, hC'⟩ := norm_pochhammer_coupling_bounded hd'
  have hterm (m n : ℕ) :
      term ∅ B B' {d} D D' 1 1 (m, n) =
        (pochhammer d m * pochhammer d n / pochhammer d (m + n)) *
          (generalizedHypergeometricCoeff B (d ::ₘ D) m *
            generalizedHypergeometricCoeff B' (d ::ₘ D') n) := by
    have hm := pochhammer_ne_zero_of_not_neg_nat hd' m
    have hn := pochhammer_ne_zero_of_not_neg_nat hd' n
    have h₀ : pochhammerProduct ∅ (m + n) = 1 := by simp [pochhammerProduct]
    simp only [term_def, coefficient_def, one_pow, mul_one, h₀, one_mul]
    simp only [pochhammerProduct, Multiset.map_singleton, Multiset.prod_singleton,
      generalizedHypergeometricCoeff, Multiset.map_cons, Multiset.prod_cons]
    field_simp [hm, hn]
  refine (((hfactor hB hD h₁).norm.mul_norm (hfactor hB' hD' h₂).norm).mul_left C)
    |>.of_norm_bounded fun p => ?_
  rw [hterm p.1 p.2, norm_mul]
  exact mul_le_mul_of_nonneg_right (hC' p.1 p.2) (norm_nonneg _)

private theorem term_one_eq_row (d : ℂ) (B B' D D' : Multiset ℂ) (m n : ℕ) :
    term ∅ B B' {d} D D' 1 1 (m, n) =
      generalizedHypergeometricCoeff B' (d ::ₘ D') n *
        generalizedHypergeometricCoeff B ((d + n) ::ₘ D) m := by
  have h₀ : pochhammerProduct ∅ (m + n) = 1 := by simp [pochhammerProduct]
  simp only [term_def, coefficient_def, one_pow, mul_one, h₀, one_mul]
  simp only [pochhammerProduct, Multiset.map_singleton, Multiset.prod_singleton,
    generalizedHypergeometricCoeff, Multiset.map_cons, Multiset.prod_cons]
  rw [add_comm m n, pochhammer_add]
  ring

private theorem tsum_term_comm (f : ℕ × ℕ → ℂ) (hf : Summable f) :
    (∑' u, f u) = ∑' n, ∑' m, f (m, n) := by
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
  exact hf.prod_symm.tsum_prod' (fun n => hf.prod_symm.prod_factor n)

private theorem regular_pair {a b : ℂ} (ha : ∀ j : ℕ, a ≠ -(j : ℂ))
    (hb : ∀ j : ℕ, b ≠ -(j : ℂ)) : LowerParametersRegular {a, b} := by
  intro u hu
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
  rcases hu with rfl | rfl <;> assumption

private theorem regular_triple {a b c : ℂ} (ha : ∀ j : ℕ, a ≠ -(j : ℂ))
    (hb : ∀ j : ℕ, b ≠ -(j : ℂ)) (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) :
    LowerParametersRegular {a, b, c} := by
  intro u hu
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> assumption

private theorem threeF2_one_tsum (a b c d e : ℂ) (hd : ∀ j : ℕ, d ≠ -(j : ℂ))
    (he : ∀ j : ℕ, e ≠ -(j : ℂ)) (hs : 0 < (d + e - a - b - c).re) :
    (∑' n, generalizedHypergeometricCoeff {a, b, c} (d ::ₘ {e}) n) =
      generalizedHypergeometric {a, b, c} {d, e} 1 := by
  rw [← Multiset.insert_eq_cons]
  refine (generalizedHypergeometric_one_hasSum (by simp) (regular_pair hd he) ?_).tsum_eq
  simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
    Multiset.sum_singleton, sub_re, add_re] at hs ⊢
  linarith only [hs]

private theorem Gamma_nat_shift (s : ℂ) (hs : ∀ j : ℕ, s ≠ -(j : ℂ)) (n : ℕ) :
    Gamma (s + n) = pochhammer s n * Gamma s := by
  exact (div_eq_iff (Gamma_ne_zero hs)).mp (Gamma_add_nat_div_Gamma_eq s hs)

private theorem euler_row_scalar (a b c d e : ℂ) (F G : Multiset ℂ) (n : ℕ)
    (hd : ∀ j : ℕ, d ≠ -(j : ℂ)) (hx' : ∀ j : ℕ, d - a ≠ -(j : ℂ))
    (hs : 0 < (d + e - a - b - c).re) (ht : ∀ j : ℕ, d + e - b - c ≠ -(j : ℂ)) :
    generalizedHypergeometricCoeff ((d - a) ::ₘ F)
      (d ::ₘ (d + e - a - b - c) ::ₘ G) n *
        (Gamma (d + n) * Gamma (d + e - a - b - c + n) /
          (Gamma (d - a + n) * Gamma (d + e - b - c + n))) =
      (Gamma d * Gamma (d + e - a - b - c) / (Gamma (d - a) * Gamma (d + e - b - c))) *
        generalizedHypergeometricCoeff F ((d + e - b - c) ::ₘ G) n := by
  have hs' := Complex.ne_neg_natCast_of_re_pos hs
  rw [Gamma_nat_shift _ hd, Gamma_nat_shift _ hx', Gamma_nat_shift _ hs', Gamma_nat_shift _ ht]
  simp only [generalizedHypergeometricCoeff, pochhammerProduct, Multiset.map_cons,
    Multiset.prod_cons]
  have hP (z : ℂ) (hz : ∀ j : ℕ, z ≠ -(j : ℂ)) :
      pochhammer z n * (pochhammer z n)⁻¹ = 1 :=
    mul_inv_cancel₀ (pochhammer_ne_zero_of_not_neg_nat hz n)
  let R := Gamma d * Gamma (d + e - a - b - c) / (Gamma (d - a) * Gamma (d + e - b - c)) *
    ((F.map fun z => pochhammer z n).prod /
      ((pochhammer (d + e - b - c) n * (G.map fun z => pochhammer z n).prod) * n.factorial))
  calc
    _ = R * (pochhammer d n * (pochhammer d n)⁻¹) *
        (pochhammer (d - a) n * (pochhammer (d - a) n)⁻¹) *
        (pochhammer (d + e - a - b - c) n * (pochhammer (d + e - a - b - c) n)⁻¹) := by
      simp only [R, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [hP _ hd, hP _ hx', hP _ hs', mul_one, mul_one, mul_one]

private theorem euler_value (a b c d e : ℂ) (F G : Multiset ℂ)
    (hreg₁ : LowerParametersRegular {d, e, d + e - a - b - c})
    (hΓ : Gamma (d - a) ≠ 0 ∧ Gamma (d + e - b - c) ≠ 0)
    (h₂ : 0 < (d - a).re) (h₃ : 0 < (d + e - a - b - c).re)
    (hL : Summable (term ∅ {a, b, c} ((d - a) ::ₘ F)
      {d} {e} ((d + e - a - b - c) ::ₘ G) 1 1))
    (hR : Summable (term ∅ {a, e - b, e - c} F {d + e - b - c} {e} G 1 1)) :
    value ∅ {a, b, c} ((d - a) ::ₘ F) {d} {e} ((d + e - a - b - c) ::ₘ G) 1 1 =
      Gamma d * Gamma (d + e - a - b - c) /
        (Gamma (d - a) * Gamma (d + e - b - c)) *
        value ∅ {a, e - b, e - c} F {d + e - b - c} {e} G 1 1 := by
  rw [value_def, value_def, tsum_term_comm _ hL, tsum_term_comm _ hR, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hd : ∀ j : ℕ, d ≠ -(j : ℂ) := hreg₁ d (by simp)
  have he : ∀ j : ℕ, e ≠ -(j : ℂ) := hreg₁ e (by simp)
  have hx' (j : ℕ) (hj : d - a = -(j : ℂ)) : False :=
    hΓ.1 ((Gamma_eq_zero_iff _).2 ⟨j, hj⟩)
  have ht (j : ℕ) (hj : d + e - b - c = -(j : ℂ)) : False :=
    hΓ.2 ((Gamma_eq_zero_iff _).2 ⟨j, hj⟩)
  have hdn := not_neg_nat_add_nat hd n
  have htn := not_neg_nat_add_nat ht n
  have hS : 0 < (e + (d + n) - a - b - c).re := by
    simp only [sub_re, add_re, natCast_re] at h₃ ⊢
    linarith only [h₃, Nat.cast_nonneg (α := ℝ) n]
  have hX : 0 < (d + n - a).re := by
    simp only [sub_re, add_re, natCast_re] at h₂ ⊢
    linarith only [h₂, Nat.cast_nonneg (α := ℝ) n]
  have hTh := ThomaeTransformation.generalizedHypergeometric_eq (a := a) (b := b) (c := c)
    (d := e) (e := d + n) (regular_triple he hdn (by
      convert htn using 1
      ring)) hS hX
  rw [show e + (d + n) - b - c = d + e - b - c + n by ring,
    show e + (d + n) - a - b - c = d + e - a - b - c + n by ring,
    show d + (n : ℂ) - a = d - a + n by ring] at hTh
  simp only [term_one_eq_row, tsum_mul_left]
  have hRex : 0 < (d + e - b - c + n + e - a - (e - b) - (e - c)).re := by
    convert hX using 1
    ring
  rw [threeF2_one_tsum _ _ _ _ _ hdn he (by convert hS using 1; ring),
    threeF2_one_tsum _ _ _ _ _ htn he hRex]
  have hPerm (u v : ℂ) : ({u, v} : Multiset ℂ) = {v, u} := by
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  rw [hPerm (d + n) e, hTh, hPerm e (d + e - b - c + n), ← mul_assoc,
    euler_row_scalar a b c d e F G n hd hx' h₃ ht]
  ring

/-- The general Euler transformation, labelled Proposition, Rao–Lakshminarayanan
(7.111)–(7.112). -/
theorem euler_transformation (a b c d e : ℂ) (F G : Multiset ℂ)
    (hF : F.card = G.card + 2)
    (hreg₁ : LowerParametersRegular {d, e, d + e - a - b - c})
    (hreg₂ : LowerParametersRegular ((d + e - b - c) ::ₘ G))
    (h₁ : 0 < (a + G.sum - F.sum).re) (h₂ : 0 < (d - a).re)
    (h₃ : 0 < (d + e - a - b - c).re)
    (hΓ : Gamma (d - a) ≠ 0 ∧ Gamma (d + e - b - c) ≠ 0) :
    Summable (term ∅ {a, b, c} ((d - a) ::ₘ F)
      {d} {e} ((d + e - a - b - c) ::ₘ G) 1 1) ∧
    Summable (term ∅ {a, e - b, e - c} F {d + e - b - c} {e} G 1 1) ∧
    value ∅ {a, b, c} ((d - a) ::ₘ F) {d} {e} ((d + e - a - b - c) ::ₘ G) 1 1 =
      Gamma d * Gamma (d + e - a - b - c) /
        (Gamma (d - a) * Gamma (d + e - b - c)) *
        value ∅ {a, e - b, e - c} F {d + e - b - c} {e} G 1 1 := by
  have hd : LowerParametersRegular {d} := fun u hu => hreg₁ u (by
    simp only [Multiset.mem_singleton] at hu
    simp [hu])
  have ht : LowerParametersRegular {d + e - b - c} := fun u hu => hreg₂ u (by
    simp only [Multiset.mem_singleton] at hu
    simp [hu])
  have he : LowerParametersRegular {e} := fun u hu => hreg₁ u (by
    simp only [Multiset.mem_singleton] at hu
    simp [hu])
  have hsG : LowerParametersRegular ((d + e - a - b - c) ::ₘ G) := by
    intro u hu
    rcases Multiset.mem_cons.mp hu with rfl | hu
    · exact hreg₁ _ (by simp)
    · exact hreg₂ _ (Multiset.mem_cons_of_mem hu)
  have hG : LowerParametersRegular G := fun u hu => hreg₂ u (Multiset.mem_cons_of_mem hu)
  have hleft := summable_term_one (B := {a, b, c}) (B' := (d - a) ::ₘ F)
    (D := {e}) (D' := (d + e - a - b - c) ::ₘ G) (d := d)
    (by simp) (by simpa only [Multiset.card_cons, add_right_comm] using congrArg (· + 1) hF)
    hd he hsG
    (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      sub_re, add_re] at h₃ ⊢; linarith only [h₃])
    (by simp only [Multiset.sum_cons, sub_re, add_re] at h₁ h₃ ⊢; linarith only [h₁, h₃])
  have hright := summable_term_one (B := {a, e - b, e - c}) (B' := F)
    (D := {e}) (D' := G) (d := d + e - b - c) (by simp) hF ht he hG
    (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      sub_re, add_re] at h₂ ⊢; linarith only [h₂])
    (by simp only [sub_re, add_re] at h₁ h₃ ⊢; linarith only [h₁, h₃])
  exact ⟨hleft, hright, euler_value a b c d e F G hreg₁ hΓ h₂ h₃ hleft hright⟩

private theorem pochhammer_neg_nat_div_factorial (n k : ℕ) (hk : k ≤ n) :
    pochhammer (-(n : ℂ)) k / (k ! : ℂ) = (-1) ^ k * n.choose k := by
  have hC : (n.choose k : ℂ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hk, ← hC]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero]

private theorem pochhammer_neg_nat_eq_zero {n k : ℕ} (hk : n < k) :
    pochhammer (-(n : ℂ)) k = 0 := by
  simp [DLMF.Gamma.pochhammer_neg_nat_eq, not_le.mpr hk]

private theorem terminating_3F2_convolution_of_finite_regular (P Q R D : ℂ) (n : ℕ)
    (hR : pochhammer R n ≠ 0) :
    (∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * n.choose k * pochhammer P k * pochhammer Q k /
      pochhammer R k * pochhammer (D + k) (n - k)) =
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * pochhammer P k * pochhammer (R - Q) k /
      pochhammer R k * pochhammer (D - P) (n - k) := by
  let L (w : ℂ) := ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * n.choose k *
    pochhammer P k * pochhammer Q k / pochhammer w k * pochhammer (D + k) (n - k)
  let H (w : ℂ) := ∑ k ∈ range (n + 1), (n.choose k : ℂ) *
    pochhammer P k * pochhammer (w - Q) k / pochhammer w k * pochhammer (D - P) (n - k)
  have hP (k : ℕ) : Continuous (fun w : ℂ => pochhammer w k) :=
    (ascPochhammer ℂ k).continuous
  have hL : ContinuousAt L R := by
    apply tendsto_finsetSum
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact (continuousAt_const.div (hP k).continuousAt
      (pochhammer_ne_zero_of_le hk' hR)).mul continuousAt_const
  have hH : ContinuousAt H R := by
    apply tendsto_finsetSum
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have ht := (hP k).comp (continuous_id.sub (continuous_const (y := Q)))
    exact ((continuousAt_const.mul ht.continuousAt).div (hP k).continuousAt
      (pochhammer_ne_zero_of_le hk' hR)).mul continuousAt_const
  apply tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left nhdsWithin_le_nhds : Tendsto L (𝓝[≠] R) (𝓝 (L R)))
    (hH.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_integerComplement_nhdsNE R] with w hw
  exact terminating_3F2_convolution P Q w D
    (pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_of_mem_integerComplement hw)) n

private theorem terminating_threeF2_reverse (N : ℕ) (a b d e : ℂ)
    (hd : pochhammer d N ≠ 0)
    (hfinite : ∀ k ≤ N, pochhammer e k * pochhammer (1 + a - e - N) k *
      pochhammer (1 - b - N) k ≠ 0) :
    ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k * pochhammer a k * pochhammer b k /
        (pochhammer d k * pochhammer e k * k !) =
      (pochhammer (e - a) N * pochhammer b N / (pochhammer d N * pochhammer e N)) *
        ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k * pochhammer (d - b) k *
          pochhammer (1 - e - N) k /
            (pochhammer (1 + a - e - N) k * pochhammer (1 - b - N) k * k !) := by
  have he (k : ℕ) (hk : k ≤ N) : pochhammer e k ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hfinite k hk)).1).1
  let L (k : ℕ) := (-1 : ℂ) ^ k * N.choose k * pochhammer b k * pochhammer a k /
    pochhammer e k * pochhammer (d + k) (N - k)
  let R (k : ℕ) := (N.choose k : ℂ) * pochhammer b k * pochhammer (e - a) k /
    pochhammer e k * pochhammer (d - b) (N - k)
  have hLR : (∑ k ∈ range (N + 1), L k) = ∑ k ∈ range (N + 1), R k :=
    terminating_3F2_convolution_of_finite_regular b a e d N (he N le_rfl)
  have hL : (∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k * pochhammer a k * pochhammer b k /
        (pochhammer d k * pochhammer e k * k !)) =
      (pochhammer d N)⁻¹ * ∑ k ∈ range (N + 1), L k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hP := (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial N k hk')
    have hd' := pochhammer_ne_zero_of_le hk' hd
    have hD : pochhammer d k * pochhammer (d + k) (N - k) = pochhammer d N := by
      rw [← pochhammer_add, Nat.add_sub_cancel' hk']
    have hdn : pochhammer (d + k) (N - k) ≠ 0 := by
      intro hzero
      exact hd (by rw [← hD, hzero, mul_zero])
    dsimp only [L]
    rw [hP, ← hD]
    field_simp [hd', hdn, he k hk', hfac]
  rw [hL, hLR, ← sum_range_reflect R, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hP := (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial N k hk')
  have hB := pochhammer_eq_pochhammer_sub_mul b hk'
  have hA := pochhammer_eq_pochhammer_sub_mul (e - a) hk'
  have hE := pochhammer_eq_pochhammer_sub_mul e hk'
  have h₁ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hfinite k hk')).1).2
  have h₂ := (mul_ne_zero_iff.mp (hfinite k hk')).2
  have hS : (-1 : ℂ) ^ (k * 2) = 1 := by rw [Nat.mul_comm k 2, pow_mul]; norm_num
  rw [show 1 - (e - a) - N = 1 + a - e - N by ring] at hA
  dsimp only [R]
  rw [show N + 1 - 1 - k = N - k by omega, Nat.sub_sub_self hk', Nat.choose_symm hk',
    hP, hB, hA, hE]
  have hE' : pochhammer (1 - e - N) k ≠ 0 := by
    intro hz
    exact (he N le_rfl) (by rw [hE, hz, mul_zero, mul_zero])
  field_simp [hd, he (N-k) (Nat.sub_le _ _), h₁, h₂, hE', hfac]
  ring_nf
  rw [hS, mul_one]

private theorem summable_of_terminating_first {f : ℕ × ℕ → ℂ} (N : ℕ)
    (hs : ∀ k ≤ N, Summable (fun l : ℕ => f (k,l))) (hz : ∀ k l, N < k → f (k,l) = 0) :
    Summable f := by
  let F (k : ℕ) (q : ℕ × ℕ) := if q.1 = k then f q else 0
  have hF (k : ℕ) (hk : k ∈ range (N + 1)) : Summable (F k) := by
    have hj : Function.Injective (fun l : ℕ => (k,l)) := fun _ _ h => congrArg Prod.snd h
    apply (hj.summable_iff (f := F k) (fun q hq => ?_)).mp
    · simpa [F, Function.comp_def] using
        hs k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    · have hq' : q.1 ≠ k := fun he => hq ⟨q.2, Prod.ext he.symm rfl⟩
      simp [F, hq']
  have hf : (fun q => ∑ k ∈ range (N + 1), F k q) = f := by
    funext q
    by_cases hq : q.1 ≤ N
    · simp [F, Finset.sum_ite_eq, hq]
    · simp [F, hz _ _ (lt_of_not_ge hq)]
  rw [← hf]
  exact summable_sum hF

private theorem terminating_to_coupled_summable (N : ℕ) (a b a' b' d e e' : ℂ)
    (hd : ∀ j : ℕ, d ≠ -(j : ℂ)) (he' : ∀ j : ℕ, e' ≠ -(j : ℂ))
    (hdb : ∀ j : ℕ, d - b ≠ -(j : ℂ)) (hex : 0 < (e' - a' - b' - N).re) :
    Summable (term ∅ {-(N : ℂ), a, b} {d + N, a', b'} {d} {e} {e'} 1 1) ∧
      Summable (term {d - b} {-(N : ℂ), 1 - e - N} {a', b'} ∅
        {1 + a - e - N, 1 - b - N} {e', d - b} 1 1) := by
  have hs (u v : ℂ) (hv : ∀ j : ℕ, v ≠ -(j : ℂ)) (h : 0 < (v + e' - u - a' - b').re) :
      Summable (generalizedHypergeometricCoeff {u, a', b'} {v, e'}) := by
    refine (generalizedHypergeometric_one_hasSum (by simp) (regular_pair hv he') ?_).summable
    simp only [parameterExcess, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton, sub_re, add_re] at h ⊢
    linarith only [h]
  constructor <;> apply summable_of_terminating_first N
  · intro k _
    have hb : 0 < (d + k + e' - (d + N) - a' - b').re := by
      simp only [add_re, sub_re, natCast_re] at hex ⊢
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := (hs (d + N) (d + k) (not_neg_nat_add_nat hd k) hb).mul_left
      (pochhammer (-(N : ℂ)) k * pochhammer a k * pochhammer b k /
        (pochhammer d k * pochhammer e k * k !))
    refine h.congr fun l => ?_
    simp [term_def, coefficient_def, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_add d k l]
    ring
  · intro k l hk
    simp [term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero hk]
  · intro k hk
    have hb : 0 < (d - b + e' - (d - b + k) - a' - b').re := by
      simp only [add_re, sub_re, natCast_re] at hex ⊢
      linarith [(Nat.cast_le.mpr hk : (k : ℝ) ≤ N)]
    have h := (hs (d - b + k) (d - b) hdb hb).mul_left
      (pochhammer (d - b) k * pochhammer (-(N : ℂ)) k * pochhammer (1 - e - N) k /
        (pochhammer (1 + a - e - N) k * pochhammer (1 - b - N) k * k !))
    refine h.congr fun l => ?_
    simp [term_def, coefficient_def, generalizedHypergeometricCoeff, pochhammerProduct,
      pochhammer_add (d - b) k l]
    ring
  · intro k l hk
    simp [term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero hk]

set_option maxHeartbeats 900000 in
/-- The K-to-H transformation, labelled Proposition, Rao–Lakshminarayanan
(7.127). -/
theorem terminating_to_coupled (N : ℕ) (a b a' b' d e e' : ℂ)
    (hreg : LowerParametersRegular {d, e', d - b})
    (hfinite : ∀ k ≤ N, pochhammer e k * pochhammer (1 + a - e - N) k *
      pochhammer (1 - b - N) k ≠ 0)
    (hex : 0 < (e' - a' - b' - N).re) :
    Summable (term ∅ {-(N : ℂ), a, b} {d + N, a', b'} {d} {e} {e'} 1 1) ∧
    Summable (term {d - b} {-(N : ℂ), 1 - e - N} {a', b'} ∅
      {1 + a - e - N, 1 - b - N} {e', d - b} 1 1) ∧
    value ∅ {-(N : ℂ), a, b} {d + N, a', b'} {d} {e} {e'} 1 1 =
      pochhammer (e - a) N * pochhammer b N / (pochhammer d N * pochhammer e N) *
        value {d - b} {-(N : ℂ), 1 - e - N} {a', b'} ∅
          {1 + a - e - N, 1 - b - N} {e', d - b} 1 1 := by
  have hd : ∀ j : ℕ, d ≠ -(j : ℂ) := hreg d (by simp)
  have he' : ∀ j : ℕ, e' ≠ -(j : ℂ) := hreg e' (by simp)
  have hdb : ∀ j : ℕ, d - b ≠ -(j : ℂ) := hreg (d - b) (by simp)
  obtain ⟨hF, hG⟩ := terminating_to_coupled_summable N a b a' b' d e e' hd he' hdb hex
  refine ⟨hF, hG, ?_⟩
  let F := term ∅ {-(N : ℂ), a, b} {d + N, a', b'} {d} {e} {e'} 1 1
  let G := term {d - b} {-(N : ℂ), 1 - e - N} {a', b'} ∅
    {1 + a - e - N, 1 - b - N} {e', d - b} 1 1
  let C := pochhammer (e - a) N * pochhammer b N / (pochhammer d N * pochhammer e N)
  change (∑' q, F q) = C * ∑' q, G q
  rw [tsum_term_comm _ hF, tsum_term_comm _ hG, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  let W := pochhammer a' l * pochhammer b' l / (pochhammer e' l * l !)
  have hdN := pochhammer_ne_zero_of_not_neg_nat hd N
  have hdNl := pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat hd l) N
  have hdP : pochhammer (d + N) l = pochhammer d l * pochhammer (d + l) N / pochhammer d N := by
    apply (eq_div_iff hdN).mpr
    rw [mul_comm, ← pochhammer_add, ← pochhammer_add, Nat.add_comm N l]
  have h₁ : (∑' k, F (k,l)) = (W * (pochhammer (d + l) N / pochhammer d N)) *
      ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k * pochhammer a k * pochhammer b k /
        (pochhammer (d + l) k * pochhammer e k * k !) := by
    rw [tsum_eq_sum (s := range (N + 1)), mul_sum]
    · refine sum_congr rfl fun k _ => ?_
      simp only [F, W, term_def, coefficient_def, one_pow, mul_one,
        pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton, Multiset.empty_eq_zero,
        Multiset.map_zero, Multiset.prod_zero, one_mul]
      rw [add_comm k l, pochhammer_add d l k, hdP]
      field_simp [pochhammer_ne_zero_of_not_neg_nat hd l]
    · intro k hk
      have hk' : N < k := by simp only [mem_range] at hk; omega
      simp [F, term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero hk']
  have h₂ : (∑' k, G (k,l)) = W *
      ∑ k ∈ range (N + 1), pochhammer (-(N : ℂ)) k * pochhammer (d + l - b) k *
        pochhammer (1 - e - N) k /
          (pochhammer (1 + a - e - N) k * pochhammer (1 - b - N) k * k !) := by
    rw [tsum_eq_sum (s := range (N + 1)), mul_sum]
    · refine sum_congr rfl fun k _ => ?_
      simp only [G, term_def, coefficient_def, one_pow, mul_one,
        pochhammerProduct, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton, Multiset.empty_eq_zero,
        Multiset.map_zero, Multiset.prod_zero, one_mul]
      rw [add_comm k l, pochhammer_add (d - b) l k,
        show d - b + (l : ℂ) = d + l - b by ring]
      have hcan := mul_inv_cancel₀ (pochhammer_ne_zero_of_not_neg_nat hdb l)
      calc
        _ = (W * (pochhammer (-(N : ℂ)) k * pochhammer (d + l - b) k *
              pochhammer (1 - e - N) k /
                (pochhammer (1 + a - e - N) k * pochhammer (1 - b - N) k * k !))) *
            (pochhammer (d - b) l * (pochhammer (d - b) l)⁻¹) := by
          simp only [W, div_eq_mul_inv, mul_inv]
          ring
        _ = _ := by rw [hcan, mul_one]
    · intro k hk
      have hk' : N < k := by simp only [mem_range] at hk; omega
      simp [G, term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero hk']
  have hC : W * (pochhammer (d + l) N / pochhammer d N) *
      (pochhammer (e - a) N * pochhammer b N / (pochhammer (d + l) N * pochhammer e N)) =
      C * W := by
    calc
      _ = C * W * (pochhammer (d + l) N * (pochhammer (d + l) N)⁻¹) := by
        simp only [C, div_eq_mul_inv, mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hdNl, mul_one]
  rw [h₁, h₂, terminating_threeF2_reverse N a b (d + l) e hdNl hfinite,
    ← mul_assoc, hC, mul_assoc]

/-- First labelled Corollary, Rao–Lakshminarayanan (7.131). -/
theorem coupled_reduction_complementary (N : ℕ) (a a' b' c d e : ℂ)
    (hreg : LowerParametersRegular {e, 1 + e - c})
    (hfinite : ∀ k ≤ N, pochhammer c k * pochhammer d k *
      pochhammer (1 + a - d - N) k * pochhammer (c - e + a' + b') k ≠ 0)
    (hex : 0 < (1 + e - c - a' - b' - N).re) :
    Summable (term {e} {a, -(N : ℂ)} {a', b'} ∅ {c, d} {1 + e - c, e} 1 1) ∧
    value {e} {a, -(N : ℂ)} {a', b'} ∅ {c, d} {1 + e - c, e} 1 1 =
      pochhammer (d - a) N / pochhammer d N *
        (Gamma (1 + e - c) * Gamma (1 + e - c - a' - b') /
          (Gamma (1 + e - c - a') * Gamma (1 + e - c - b'))) *
        generalizedHypergeometricTruncated N
          {-(N : ℂ), a, c - e + a', c - e + b'}
          {c, 1 + a - d - N, c - e + a' + b'} 1 := by
  sorry

private theorem hasSum_gauss_shifted_factorial_moment (a b c : ℂ) (k : ℕ)
    (hc : ∀ j : ℕ, c ≠ -(j : ℂ)) (he : 0 < (c - a - b - k).re) :
    HasSum (fun l : ℕ => gaussHypergeometricCoeff a b c l * pochhammer (-(l : ℂ)) k)
      ((Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) *
        (pochhammer a k * pochhammer b k / pochhammer (1 + a + b - c) k)) := by
  let E := c - a - b
  let f (l : ℕ) := gaussHypergeometricCoeff a b c l * pochhammer (-(l : ℂ)) k
  let g (j : ℕ) := gaussHypergeometricCoeff (a + k) (b + k) (c + k) j
  let W := (-1 : ℂ) ^ k * pochhammer a k * pochhammer b k / pochhammer c k
  have hE : c + (k : ℂ) - (a + k) - (b + k) = E - k := by dsimp [E]; ring
  have hShift : 0 < (c + (k : ℂ) - (a + k) - (b + k)).re := hE ▸ he
  have hg : Summable g := by
    simpa only [one_pow, mul_one] using
      ordinaryHypergeometric_summable_of_mem_sphere (z := (1 : ℂ)) (by simp) hShift
  have hcf := pochhammer_ne_zero_of_not_neg_nat hc k
  have hShifted (j : ℕ) : f (j + k) = W * g j := by
    have hneg : pochhammer (-((j + k : ℕ) : ℂ)) k =
        (-1 : ℂ) ^ k * ((j + k).factorial : ℂ) / j ! := by
      rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left (Nat.le_add_left k j),
        Nat.add_sub_cancel]
    dsimp only [f, g, W, gaussHypergeometricCoeff]
    rw [hneg, add_comm j k, pochhammer_add a k j, pochhammer_add b k j, pochhammer_add c k j]
    field_simp [hcf, pochhammer_ne_zero_of_not_neg_nat (not_neg_nat_add_nat hc k) j,
      Nat.cast_ne_zero.mpr j.factorial_ne_zero, Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero]
  have hs : Summable (fun j => f (j + k)) := (hg.mul_left W).congr fun j => (hShifted j).symm
  have hf := (summable_nat_add_iff k).mp hs
  have hz : (∑ l ∈ range k, f l) = 0 := by
    refine sum_eq_zero fun l hl => ?_
    simp [f, pochhammer_neg_nat_eq_zero (mem_range.mp hl)]
  have hΓ := Gamma_nat_shift (E - k) (ne_neg_natCast_of_re_pos he) k
  have hR := pochhammer_reflect (E - k) k
  rw [show (E - (k : ℂ)) + k = E by ring] at hΓ
  rw [show (1 - (E - (k : ℂ)) - k) = 1 + a + b - c by dsimp [E]; ring] at hR
  have hEP : pochhammer (E - k) k ≠ 0 := pochhammer_ne_zero_of_re_pos he k
  have hsign : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsum : (∑' l, f l) =
      (Gamma c * Gamma E / (Gamma (c - a) * Gamma (c - b))) *
        (pochhammer a k * pochhammer b k / pochhammer (1 + a + b - c) k) := by
    rw [← hf.sum_add_tsum_nat_add k, hz, zero_add, tsum_congr hShifted, tsum_mul_left]
    change W * (∑' j, gaussHypergeometricCoeff (a + k) (b + k) (c + k) j) = _
    rw [← ordinaryHypergeometric_one_eq_tsum, gauss_summation (not_neg_nat_add_nat hc k) hShift,
      hE, show c + (k : ℂ) - (a + k) = c - a by ring,
      show c + (k : ℂ) - (b + k) = c - b by ring,
      Gamma_nat_shift c hc k, hΓ, hR]
    dsimp only [W]
    field_simp [hcf, hEP, hsign]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  exact hsum ▸ hf.hasSum

set_option maxHeartbeats 2600000 in
/-- Second labelled Corollary, Rao–Lakshminarayanan (7.132). -/
theorem coupled_reduction_shared_lower (N : ℕ) (a a' b' c c' e : ℂ)
    (hreg : LowerParametersRegular {c', e})
    (hfinite : ∀ k ≤ N, pochhammer c k * pochhammer (1 + a - c - N) k *
      pochhammer (1 + a' + b' - c') k ≠ 0)
    (hex : 0 < (c' - a' - b' - N).re) :
    Summable (term {e} {a, -(N : ℂ)} {a', b'} ∅ {c, e} {c', e} 1 1) ∧
    value {e} {a, -(N : ℂ)} {a', b'} ∅ {c, e} {c', e} 1 1 =
      pochhammer (c - a) N / pochhammer c N *
        (Gamma c' * Gamma (c' - a' - b') / (Gamma (c' - a') * Gamma (c' - b'))) *
        generalizedHypergeometricTruncated N {-(N : ℂ), a, a', b'}
          {e, 1 + a - c - N, 1 + a' + b' - c'} 1 := by
  have he : ∀ j : ℕ, e ≠ -(j : ℂ) := hreg e (by simp)
  have hc' : ∀ j : ℕ, c' ≠ -(j : ℂ) := hreg c' (by simp)
  have hc (k : ℕ) (hk : k ≤ N) : pochhammer c k ≠ 0 :=
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hfinite k hk)).1).1
  let F := term {e} {a, -(N : ℂ)} {a', b'} ∅ {c, e} {c', e} 1 1
  have hz (k l : ℕ) (hk : N < k) : F (k,l) = 0 := by
    simp [F, term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero hk]
  have hb (k : ℕ) (hk : k ≤ N) : 0 < (c' - a' - b' - k).re := by
    simp only [sub_re, natCast_re] at hex ⊢
    linarith [(Nat.cast_le.mpr hk : (k : ℝ) ≤ N)]
  have hF : Summable F := by
    refine summable_of_terminating_first N (fun k hk => ?_) hz
    have hl := (generalizedHypergeometric_one_hasSum (a := {e + k, a', b'}) (b := {e,c'})
      (by simp) (regular_pair he hc') (by
        have h := hb k hk
        simp only [sub_re, natCast_re] at h
        simp [parameterExcess, add_re, sub_re, natCast_re]
        linarith only [h])).summable
    refine (hl.mul_left (pochhammer a k * pochhammer (-(N : ℂ)) k / (pochhammer c k * k !)))
      |>.congr fun l => ?_
    simp [F, term_def, coefficient_def, pochhammerProduct, generalizedHypergeometricCoeff,
      pochhammer_add e k l]
    field_simp [pochhammer_ne_zero_of_not_neg_nat he k]
  refine ⟨hF, ?_⟩
  let W := gaussHypergeometricCoeff a' b' c'
  let C (k : ℕ) := (N.choose k : ℂ) * pochhammer a k / pochhammer e k *
    pochhammer (c - a) (N - k) / pochhammer c N
  let R (l k : ℕ) := C k * (W l * pochhammer (-(l : ℂ)) k)
  have hrow (l : ℕ) : (∑' k, F (k,l)) = ∑ k ∈ range (N + 1), R l k := by
    rw [tsum_eq_sum (s := range (N + 1)) (fun k hk => hz k l (by simpa using hk))]
    have hconv := terminating_3F2_convolution_of_finite_regular a (e + l) e c N
      (pochhammer_ne_zero_of_not_neg_nat he N)
    rw [show e - (e + (l : ℂ)) = -l by ring] at hconv
    have hR : (∑ k ∈ range (N + 1), R l k) = W l / pochhammer c N *
        ∑ k ∈ range (N + 1), (N.choose k : ℂ) * pochhammer a k *
          pochhammer (-(l : ℂ)) k / pochhammer e k * pochhammer (c - a) (N - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [R, C]
      ring
    rw [hR, ← hconv, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hC : pochhammer c k * pochhammer (c + k) (N - k) = pochhammer c N := by
      rw [← pochhammer_add, Nat.add_sub_cancel' hk']
    have hc₁ : pochhammer (c + k) (N - k) ≠ 0 := fun h => hc N le_rfl (by rw [← hC, h, mul_zero])
    have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hneg := (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial N k hk')
    simp [F, W, term_def, coefficient_def, pochhammerProduct, gaussHypergeometricCoeff,
      add_comm k l, pochhammer_add e l k, hneg]
    rw [← hC]
    field_simp [hc k hk', hc₁, hfac, pochhammer_ne_zero_of_not_neg_nat he l]
  let G := Gamma c' * Gamma (c' - a' - b') / (Gamma (c' - a') * Gamma (c' - b'))
  have hmoment (k : ℕ) (hk : k ∈ range (N + 1)) :
      HasSum (fun l => R l k) (C k * (G * (pochhammer a' k * pochhammer b' k /
        pochhammer (1 + a' + b' - c') k))) :=
    (hasSum_gauss_shifted_factorial_moment a' b' c' k hc' (hb k (by simpa using hk))).mul_left _
  change (∑' p, F p) = _
  rw [tsum_term_comm _ hF]
  simp_rw [hrow]
  rw [(hasSum_sum hmoment).tsum_eq, generalizedHypergeometricTruncated, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsign : (-1 : ℂ) ^ (k * 2) = 1 := by rw [Nat.mul_comm k 2, pow_mul]; norm_num
  have hP := pochhammer_eq_pochhammer_sub_mul (c - a) hk'
  rw [show 1 - (c - a) - N = 1 + a - c - N by ring] at hP
  have hB := mul_ne_zero_iff.mp (hfinite k hk')
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg := (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial N k hk')
  simp [C, G, generalizedHypergeometricCoeff, pochhammerProduct, hP, hneg]
  field_simp [hc N le_rfl, (mul_ne_zero_iff.mp hB.1).2, hB.2, hfac]
  ring_nf
  rw [hsign]
  ring

/-- Triangular terminating transformation, labelled Proposition,
Rao–Lakshminarayanan (7.134). -/
theorem triangular_transformation (N : ℕ) (a b a' c c' d : ℂ)
    (hreg : ∀ k ≤ N, pochhammer c k * pochhammer d k * pochhammer c' k *
      pochhammer (1 - d - N) k * pochhammer (c + d - a - b) k *
      pochhammer (1 + a' - c' - N) k ≠ 0) :
    value {-(N : ℂ)} {a, b} {a', 1 + a + b - c - d - N} ∅
      {c, d} {c', 1 - d - N} 1 1 =
      pochhammer (c + d - a - b) N * pochhammer (c' - a') N /
        (pochhammer d N * pochhammer c' N) *
        generalizedHypergeometricTruncated N {-(N : ℂ), c - a, c - b, 1 - c' - N}
          {c, c + d - a - b, 1 + a' - c' - N} 1 := by
  sorry

private theorem carlitz_shifted_vandermonde (a c : ℂ) (m k : ℕ) (hc : pochhammer c m ≠ 0) :
    (∑ l ∈ range (m + 1), pochhammer a l * pochhammer (-(m : ℂ)) l *
      pochhammer (-(l : ℂ)) k / (pochhammer c l * l !)) =
    (-1) ^ k * pochhammer a k * pochhammer (-(m : ℂ)) k *
      pochhammer (c - a) (m - k) / pochhammer c m := by
  by_cases hk : k ≤ m
  · rw [← sum_range_add_sum_Ico _ (by omega : k ≤ m + 1)]
    have hz : (∑ l ∈ range k, pochhammer a l * pochhammer (-(m : ℂ)) l *
      pochhammer (-(l : ℂ)) k / (pochhammer c l * l !)) = 0 := by
      apply sum_eq_zero
      intro l hl
      rw [pochhammer_neg_nat_eq_zero (mem_range.mp hl), mul_zero, zero_div]
    rw [hz, zero_add, sum_Ico_eq_sum_range, show m + 1 - k = m - k + 1 by omega]
    have hck := pochhammer_ne_zero_of_le hk hc
    have hc' (j : ℕ) (hj : j ≤ m - k) : pochhammer (c + k) j ≠ 0 := by
      intro hzero
      exact pochhammer_ne_zero_of_le (by omega : k + j ≤ m) hc
        (by rw [pochhammer_add, hzero, mul_zero])
    rw [show pochhammer c m = pochhammer c k * pochhammer (c + k) (m - k) by
        rw [← pochhammer_add, Nat.add_sub_cancel' hk],
      show (c - a) = c + (k : ℂ) - (a + k) by ring,
      show (-1 : ℂ) ^ k * pochhammer a k * pochhammer (-(m : ℂ)) k *
        pochhammer (c + (k : ℂ) - (a + k)) (m - k) /
          (pochhammer c k * pochhammer (c + k) (m - k)) =
        ((-1) ^ k * pochhammer a k * pochhammer (-(m : ℂ)) k / pochhammer c k) *
          (pochhammer (c + (k : ℂ) - (a + k)) (m - k) /
            pochhammer (c + k) (m - k)) by simp only [div_eq_mul_inv, mul_inv]; ring,
      ← sum_pochhammer_mul_neg_nat_div (m - k) (a + k) (c + k) hc', mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hkj : k ≤ k + j := Nat.le_add_right k j
    have hneg : pochhammer (-((k + j : ℕ) : ℂ)) k =
        (-1) ^ k * ((k + j).factorial : ℂ) / j ! := by
      rw [DLMF.Gamma.pochhammer_neg_nat_eq, ite_eq_left hkj, Nat.add_sub_cancel_left]
    rw [pochhammer_add a k j, pochhammer_add (-(m : ℂ)) k j, pochhammer_add c k j, hneg,
      show -(m : ℂ) + k = -((m - k : ℕ) : ℂ) by push_cast [hk]; ring]
    field_simp [hck, hc' j hj', Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero]
  · have hkm : m < k := lt_of_not_ge hk
    rw [pochhammer_neg_nat_eq_zero hkm, mul_zero, zero_mul, zero_div]
    apply sum_eq_zero
    intro l hl
    have hlt : l < k := by have := mem_range.mp hl; omega
    rw [pochhammer_neg_nat_eq_zero hlt, mul_zero, zero_div]

private theorem carlitz_value_eq_sum (m n : ℕ) (a a' c c' e : ℂ)
    (ha' : a' = 1 + a - c - n) (hc : pochhammer c n ≠ 0) (hc' : pochhammer c' m ≠ 0)
    (hen : pochhammer e n ≠ 0) (hem : pochhammer e m ≠ 0) :
    value {e} {a, -(n : ℂ)} {a', -(m : ℂ)} ∅ {c, e} {c', e} 1 1 =
    (pochhammer (c - a) n / (pochhammer c n * pochhammer c' m)) *
      ∑ k ∈ range (n + 1), (n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
        pochhammer e k * pochhammer (c' - a') (m - k) := by
  let W (l : ℕ) := pochhammer a' l * pochhammer (-(m : ℂ)) l / (pochhammer c' l * l !)
  let f := term {e} {a, -(n : ℂ)} {a', -(m : ℂ)} ∅ {c, e} {c', e} 1 1
  have hv : value {e} {a, -(n : ℂ)} {a', -(m : ℂ)} ∅ {c, e} {c', e} 1 1 =
      ∑ l ∈ range (m + 1), ∑ k ∈ range (n + 1), f (k,l) := by
    unfold value
    change (∑' q, f q) = _
    rw [tsum_eq_sum (s := range (n + 1) ×ˢ range (m + 1)), sum_product, sum_comm]
    rintro ⟨k, l⟩ hkl
    have hd : n < k ∨ m < l := by
      simp only [mem_product, mem_range] at hkl
      omega
    rcases hd with h | h <;>
      simp [f, term_def, coefficient_def, pochhammerProduct, pochhammer_neg_nat_eq_zero h]
  have hrow (l : ℕ) (hl : l ≤ m) :
      (∑ k ∈ range (n + 1), f (k,l)) = W l / pochhammer c n *
        ∑ k ∈ range (n + 1), (n.choose k : ℂ) * pochhammer a k * pochhammer (-(l : ℂ)) k /
          pochhammer e k * pochhammer (c - a) (n - k) := by
    have hr := terminating_3F2_convolution_of_finite_regular a (e + l) e c n hen
    rw [show e - (e + (l : ℂ)) = -l by ring] at hr
    rw [← hr, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hsplit : pochhammer c n = pochhammer c k * pochhammer (c + k) (n - k) := by
      rw [← pochhammer_add, Nat.add_sub_cancel' hk']
    have hcn : pochhammer (c + k) (n - k) ≠ 0 := by
      exact fun he => hc (by rw [hsplit, he, mul_zero])
    have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have he := (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial n k hk')
    simp [f, term_def, coefficient_def, W, pochhammerProduct, add_comm k l,
      pochhammer_add e l k, he, hsplit]
    field_simp [pochhammer_ne_zero_of_le hk' hc, hcn, pochhammer_ne_zero_of_le hl hem,
      pochhammer_ne_zero_of_le hk' hen, pochhammer_ne_zero_of_le hl hc', hfac,
      Nat.cast_ne_zero.mpr l.factorial_ne_zero]
  rw [hv, sum_congr rfl (fun l hl => hrow l (Nat.lt_succ_iff.mp (mem_range.mp hl)))]
  -- Collect each shifted Vandermonde moment before taking its finite evaluation.
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  let K := (n.choose k : ℂ) * pochhammer a k / pochhammer e k *
    pochhammer (c - a) (n - k) / pochhammer c n
  have he : (∑ l ∈ range (m + 1), W l / pochhammer c n *
      ((n.choose k : ℂ) * pochhammer a k * pochhammer (-(l : ℂ)) k /
        pochhammer e k * pochhammer (c - a) (n - k))) =
      K * ∑ l ∈ range (m + 1), pochhammer a' l * pochhammer (-(m : ℂ)) l *
        pochhammer (-(l : ℂ)) k / (pochhammer c' l * l !) := by
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    dsimp [K, W]
    ring
  rw [he, carlitz_shifted_vandermonde a' c' m k hc']
  have hP := pochhammer_eq_pochhammer_sub_mul (c - a) hk'
  rw [show 1 - (c - a) - n = a' by rw [ha']; ring] at hP
  calc
    _ = (pochhammer (c - a) (n - k) * ((-1 : ℂ) ^ k * pochhammer a' k) /
        (pochhammer c n * pochhammer c' m)) *
        ((n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
          pochhammer e k * pochhammer (c' - a') (m - k)) := by
      dsimp only [K]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [← hP]

/-- First Carlitz finite sum, Rao–Lakshminarayanan (7.139)–(7.142). -/
theorem carlitz_sum (m n : ℕ) (a a' c c' e : ℂ)
    (ha' : a' = 1 + a - c - n) (ha : a = 1 + a' - c' - m)
    (hreg : pochhammer c n * pochhammer e n * pochhammer c' m * pochhammer e m ≠ 0) :
    value {e} {a, -(n : ℂ)} {a', -(m : ℂ)} ∅ {c, e} {c', e} 1 1 =
      pochhammer e (m + n) * pochhammer (c - a) n * pochhammer (c' - a') m /
        (pochhammer c n * pochhammer e n * pochhammer c' m * pochhammer e m) := by
  rcases mul_ne_zero_iff.mp hreg with ⟨h, hem⟩
  rcases mul_ne_zero_iff.mp h with ⟨h, hc'⟩
  rcases mul_ne_zero_iff.mp h with ⟨hc, hen⟩
  rw [carlitz_value_eq_sum m n a a' c c' e ha' hc hc' hen hem]
  have he (k : ℕ) (hk : k ≤ n) : pochhammer e k ≠ 0 := pochhammer_ne_zero_of_le hk hen
  have hsum := sum_pochhammer_mul_neg_nat_div n (-(m : ℂ)) e he
  have hM : (∑ k ∈ range (n + 1), (n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
        pochhammer e k * pochhammer (c' - a') (m - k)) =
      pochhammer (c' - a') m * (pochhammer (e + m) n / pochhammer e n) := by
    rw [show e - (-(m : ℂ)) = e + m by ring] at hsum
    rw [← hsum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hneg := pochhammer_neg_nat_div_factorial n k hk'
    by_cases hkm : k ≤ m
    · have hP := pochhammer_eq_pochhammer_sub_mul (c' - a') hkm
      rw [show 1 - (c' - a') - (m : ℂ) = a by linear_combination -ha] at hP
      have hsign : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hC := (div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp hneg
      rw [hP, hC]
      calc
        _ = ((-1 : ℂ) ^ k * (-1) ^ k) *
            ((n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
              pochhammer e k * pochhammer (c' - a') (m - k)) := by rw [hsign, one_mul]
        _ = _ := by
          field_simp [he k hk', Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    · rw [pochhammer_neg_nat_eq_zero (lt_of_not_ge hkm)]
      simp
  rw [hM, pochhammer_add e m n]
  field_simp [hc, hc', hen, hem]

private theorem saalschutz_binomial_convolution_of_finite_regular (a b c : ℂ) (N : ℕ)
    (hc : pochhammer c N ≠ 0) :
    ∑ k ∈ range (N + 1), (N.choose k : ℂ) * pochhammer a k * pochhammer b k /
        pochhammer c k * pochhammer (c - a - b) (N - k) =
      pochhammer (c - a) N * pochhammer (c - b) N / pochhammer c N := by
  let L (w : ℂ) := ∑ k ∈ range (N + 1), (N.choose k : ℂ) * pochhammer a k * pochhammer b k /
    pochhammer w k * pochhammer (w - a - b) (N - k)
  let R (w : ℂ) := pochhammer (w - a) N * pochhammer (w - b) N / pochhammer w N
  have hP (k : ℕ) : Continuous (fun w : ℂ => pochhammer w k) :=
    (ascPochhammer ℂ k).continuous
  have hL : ContinuousAt L c := by
    apply tendsto_finsetSum
    intro k hk
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hp := (hP (N - k)).comp (by fun_prop : Continuous (fun w : ℂ => w - a - b))
    exact (continuousAt_const.div (hP k).continuousAt
      (pochhammer_ne_zero_of_le hk' hc)).mul hp.continuousAt
  have hR : ContinuousAt R c :=
    (((hP N).comp (by fun_prop : Continuous (fun w : ℂ => w - a))).mul
      ((hP N).comp (by fun_prop : Continuous (fun w : ℂ => w - b)))).continuousAt.div
      (hP N).continuousAt hc
  apply tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left nhdsWithin_le_nhds : Tendsto L (𝓝[≠] c) (𝓝 (L c)))
    (hR.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_mem_integerComplement_nhdsNE c] with w hw
  exact saalschutz_binomial_convolution a b w (not_neg_nat_of_mem_integerComplement hw) N

private theorem choose_mul_pochhammer_neg_nat_swap (n m k : ℕ) :
    (n.choose k : ℂ) * pochhammer (-(m : ℂ)) k =
      (m.choose k : ℂ) * pochhammer (-(n : ℂ)) k := by
  by_cases hn : k ≤ n
  · by_cases hm : k ≤ m
    · have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rw [(div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial n k hn),
        (div_eq_iff hfac).mp (pochhammer_neg_nat_div_factorial m k hm)]
      ring
    · rw [pochhammer_neg_nat_eq_zero (lt_of_not_ge hm), Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
      simp
  · rw [pochhammer_neg_nat_eq_zero (lt_of_not_ge hn), Nat.choose_eq_zero_of_lt (lt_of_not_ge hn)]
    simp

private theorem carlitz_complementary_moment (m n : ℕ) (a e : ℂ) (he : pochhammer e m ≠ 0) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
        pochhammer e k * pochhammer (e - a + n) (m - k) =
      pochhammer (e - a) m * pochhammer (e + n) m / pochhammer e m := by
  let f (k : ℕ) := (n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k /
    pochhammer e k * pochhammer (e - a + n) (m - k)
  have hm : (∑ k ∈ range (n + 1), f k) = ∑ k ∈ range (m + 1), f k := by
    calc (∑ k ∈ range (n + 1), f k) = ∑ k ∈ range (max m n + 1), f k := by
          apply Finset.sum_subset (range_mono (Nat.succ_le_succ (le_max_right m n)))
          intro k _ hk
          have hk' : n < k := by simp only [mem_range] at hk; omega
          simp [f, Nat.choose_eq_zero_of_lt hk']
      _ = ∑ k ∈ range (m + 1), f k := by
          symm
          apply Finset.sum_subset (range_mono (Nat.succ_le_succ (le_max_left m n)))
          intro k _ hk
          have hk' : m < k := by simp only [mem_range] at hk; omega
          simp [f, pochhammer_neg_nat_eq_zero hk']
  change (∑ k ∈ range (n + 1), f k) = _
  rw [hm]
  dsimp only [f]
  rw [← show e - a - (-(n : ℂ)) = e - a + n by ring,
    ← show e - (-(n : ℂ)) = e + n by ring,
    ← saalschutz_binomial_convolution_of_finite_regular a (-(n : ℂ)) e m he]
  refine sum_congr rfl fun k _ => ?_
  have h := choose_mul_pochhammer_neg_nat_swap n m k
  rw [show (n.choose k : ℂ) * pochhammer a k * pochhammer (-(m : ℂ)) k =
      pochhammer a k * ((m.choose k : ℂ) * pochhammer (-(n : ℂ)) k) by rw [← h]; ring]
  ring

/-- Second Carlitz finite sum, Rao–Lakshminarayanan (7.143). -/
theorem carlitz_complementary_sum (m n : ℕ) (a c e : ℂ)
    (hreg : pochhammer c n * pochhammer e n *
      pochhammer (1 + e - c) m * pochhammer e m ≠ 0) :
    value {e} {a, -(n : ℂ)} {1 + a - c - n, -(m : ℂ)} ∅
      {c, e} {1 + e - c, e} 1 1 =
      pochhammer e (m + n) * pochhammer (c - a) n * pochhammer (e - a) m /
        (pochhammer c n * pochhammer e n * pochhammer (1 + e - c) m * pochhammer e m) := by
  rcases mul_ne_zero_iff.mp hreg with ⟨h, hem⟩
  rcases mul_ne_zero_iff.mp h with ⟨h, hc'⟩
  rcases mul_ne_zero_iff.mp h with ⟨hc, hen⟩
  rw [carlitz_value_eq_sum m n a (1 + a - c - n) c (1 + e - c) e rfl hc hc' hen hem,
    show (1 + e - c) - (1 + a - c - n) = e - a + n by ring,
    carlitz_complementary_moment m n a e hem, add_comm m n, pochhammer_add e n m]
  field_simp [hc, hc', hen, hem]

/-- Triangular Carlitz finite sum, Rao–Lakshminarayanan (7.146). -/
theorem carlitz_triangular_sum (N : ℕ) (a b c d : ℂ)
    (hreg : ∀ k ≤ N, pochhammer c k * pochhammer d k *
      pochhammer (1 - c - N) k * pochhammer (1 - d - N) k ≠ 0) :
    value {-(N : ℂ)} {a, b} {-a, 1 + a + b - c - d - N} ∅
      {c, d} {1 - c - N, 1 - d - N} 1 1 =
      pochhammer (c - a) N * pochhammer (d - a) N /
        (pochhammer c N * pochhammer d N) := by
  sorry

/-- The labelled Corollary (7.123), Rao–Lakshminarayanan §7.8. -/
theorem unit_argument_reduction (a b c c' d' e f : ℂ)
    (hf : 0 < f.re) (hfc : 0 < (f - c).re)
    (hex : 0 < (e + f - a - b - c).re)
    (hreg : LowerParametersRegular {e, f, e + f - a - b - c, c + c' + d',
      e + f - a - b})
    (hs : Summable (term ∅ {a, b, c} {e - a, e - b, c', d'} {e} {f}
      {e + f - a - b - c, c + c' + d'} 1 1)) :
    value ∅ {a, b, c} {e - a, e - b, c', d'} {e} {f}
      {e + f - a - b - c, c + c' + d'} 1 1 =
      Gamma f * Gamma (e + f - a - b - c) /
        (Gamma (f - c) * Gamma (e + f - a - b)) *
        generalizedHypergeometric {e - a, e - b, c + c', c + d'}
          {e, e + f - a - b, c + c' + d'} 1 := by
  sorry

end DLMF.Hypergeometric.KampeDeFeriet
