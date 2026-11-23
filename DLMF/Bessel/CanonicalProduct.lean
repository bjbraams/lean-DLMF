/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.DiniZeros
public import DLMF.Bessel.PositiveZeroSequence
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import DLMF.Bessel.HankelAndNormalConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Hadamard.OrderOne

/-!
# The canonical product of the normalized Bessel function

Andrews, Askey and Roy, *Special Functions*, §4.14, pp. 225–229
(synopsis AAR-4.14.1–4.16.4). Normalization removes the power at zero and
states an entire identity without a choice of power branch.

The Poisson bound and the contiguous relation give growth order at most one.
TauCeti's order-one Hadamard theorem gives a product over the divisor.
Pairing opposite simple zeros gives the factors indexed by positive zeros.
-/

public noncomputable section
open Complex Filter Set Bornology Asymptotics
open scoped Topology
namespace DLMF.Bessel

/-- The normalized first-kind kernel has growth order at most one by Poisson's bound. -/
private lemma orderLE_regularizedBesselKernel_of_half_le {c : ℝ} (hc : 1 / 2 ≤ c) :
    TauCeti.OrderLE (fun z : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (-(z ^ 2 / 4))) 1 := by
  rw [TauCeti.orderLE_def]
  intro q hq
  have hG : 0 < Real.Gamma c := Real.Gamma_pos_of_pos (by linarith)
  have hO : (fun z : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (-(z ^ 2 / 4))) =O[cobounded ℂ]
      (fun z : ℂ => Real.exp ‖z‖) := by
    refine IsBigO.of_bound (Real.Gamma c)⁻¹ ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    have hp := norm_besselJ_le_exp_abs_im (ν := c - 1) (by linarith) hz
    have hnorm : ‖(z / 2) ^ ((c - 1 : ℝ) : ℂ)‖ = (‖z‖ / 2) ^ (c - 1) := by
      rw [norm_cpow_of_ne_zero (div_ne_zero hz two_ne_zero)]
      simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one, norm_div,
        Complex.norm_ofNat]
    have hcast : ((c - 1 : ℝ) : ℂ) + 1 = (c : ℂ) := by push_cast; ring
    rw [besselJ_eq_regularized, norm_mul, hnorm, hcast, sub_add_cancel] at hp
    have hpos : 0 < (‖z‖ / 2) ^ (c - 1) :=
      Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr hz) two_pos) _
    rw [mul_div_assoc] at hp
    have h := le_of_mul_le_mul_left hp hpos
    rw [Real.norm_eq_abs, Real.abs_exp, mul_comm, ← div_eq_mul_inv]
    exact h.trans (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (abs_im_le_norm z)) hG.le)
  exact hO.trans (by simpa only [Real.rpow_one, one_mul] using
    TauCeti.isBigO_exp_mul_norm_rpow (E := ℂ) 1 hq)

/-- Every positive lower parameter gives a normalized first-kind kernel of order at most one;
the contiguous identity shifts a small parameter into Poisson's range. -/
private lemma orderLE_regularizedBesselKernel {c : ℝ} (hc : 0 < c) :
    TauCeti.OrderLE (fun z : ℂ =>
      regularizedHGFun (∅ : Multiset ℂ) {(c : ℂ)} (-((z / 2) ^ 2))) 1 := by
  have h₁ := (orderLE_regularizedBesselKernel_of_half_le (c := c + 1) (by linarith)).const_mul
    (c : ℂ)
  have h₂ := orderLE_regularizedBesselKernel_of_half_le (c := c + 1 + 1) (by linarith)
  have hpoly : TauCeti.OrderLE (fun z : ℂ => -(z ^ 2 / 4)) 1 := by
    have h : (fun z : ℂ => -(z ^ 2 / 4)) =O[cobounded ℂ] (fun z => z ^ (2 : ℕ)) := by
      refine ((isBigO_refl (fun z : ℂ => z ^ (2 : ℕ)) _).const_mul_left (-1 / 4 : ℂ)).congr_left
        fun z => ?_
      ring
    exact (TauCeti.orderLE_zero_of_isBigO_pow h).mono zero_le_one
  have h := h₁.add (hpoly.mul h₂)
  rw [TauCeti.orderLE_def] at h ⊢
  intro A hA
  refine (h A hA).congr_left fun z => ?_
  simp only [Multiset.empty_eq_zero]
  rw [show -((z / 2) ^ 2) = -(z ^ 2 / 4) by ring,
    regularizedHGFun_zero_singleton_eq_mul_add_mul (c : ℂ),
    show (c : ℂ) + 2 = (c : ℂ) + 1 + 1 by ring]
  push_cast
  rfl

/-- The complete positive-zero product of the entire normalized Bessel function.
Andrews–Askey–Roy, §4.14. The hypothesis excludes omitted zeros and repetitions. -/
theorem hasProd_normalized_besselJ {nu : ℝ} (hnu : -1 < nu) {j : ℕ → ℝ}
    (hj : StrictMono j) (hjpositive : ∀ k, 0 < j k)
    (hjzero : ∀ k, Complex.besselJ nu (j k) = 0)
    (hjcomplete : ∀ x : ℝ, 0 < x → Complex.besselJ nu x = 0 → ∃ k, j k = x) (z : ℂ) :
    HasProd (fun k => 1 - z ^ 2 / (j k : ℂ) ^ 2)
      (Complex.Gamma (nu + 1) * Complex.regularizedHGFun ∅ {(nu : ℂ) + 1} (-((z / 2) ^ 2))) := by
  classical
  let c : ℝ := nu + 1
  let F : ℂ → ℂ := fun w => Gamma ((nu : ℂ) + 1) *
    regularizedHGFun (∅ : Multiset ℂ) {(nu : ℂ) + 1} (-((w / 2) ^ 2))
  have hc : 0 < c := by dsimp only [c]; linarith
  have hg : Gamma ((nu : ℂ) + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hc)
  have hA (w : ℂ) : AnalyticAt ℂ F w := by
    have hw : AnalyticAt ℂ (fun p : ℂ => -((p / 2) ^ 2)) w := by fun_prop
    have h := (analyticAt_regularized0F1 ((nu : ℂ) + 1) (-((w / 2) ^ 2))).comp
      (f := fun p : ℂ => -((p / 2) ^ 2)) hw
    exact analyticAt_const.mul h
  have hF : Differentiable ℂ F := fun w => (hA w).differentiableAt
  have hF₀ : F 0 = 1 := by
    simp only [F, zero_div, zero_pow two_ne_zero, neg_zero, regularizedHGFun_zero,
      regularizedHGFunCoeff_empty, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, one_mul,
      add_zero, one_div, mul_inv_cancel₀ hg]
  have hEven (w : ℂ) : F (-w) = F w := by simp only [F, neg_div, neg_sq]
  have hOrder : TauCeti.OrderLE F 1 := by
    have hcast : (c : ℂ) = (nu : ℂ) + 1 := by dsimp only [c]; push_cast; rfl
    dsimp only [F]
    rw [← hcast]
    exact (orderLE_regularizedBesselKernel hc).const_mul (Gamma (c : ℂ))
  have hld : logDeriv F 0 = 0 := by
    have h : deriv (fun w => F (-w)) 0 = deriv F 0 := congrFun (congrArg deriv (funext hEven)) 0
    rw [deriv_comp_neg, neg_zero] at h
    have hd : deriv F 0 = 0 := by linear_combination -h / 2
    rw [logDeriv_apply, hd, zero_div]
  have hzeroB {w : ℂ} (hw : w ≠ 0) : F w = 0 ↔ besselJ nu w = 0 := by
    have hp : (w / 2) ^ (nu : ℂ) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hw two_ne_zero))
    dsimp only [F]
    rw [besselJ_eq_regularized, show -(w ^ 2 / 4) = -((w / 2) ^ 2) by ring,
      mul_eq_zero_iff_left hg, mul_eq_zero_iff_left hp]
  have hzero_iff (w : ℂ) : F w = 0 ↔ ∃ k : ℕ, w = (j k : ℂ) ∨ w = -(j k : ℂ) := by
    constructor
    · intro hw
      have hw0 : w ≠ 0 := fun h => by simp only [h, hF₀, one_ne_zero] at hw
      have hwK := (mul_eq_zero.mp hw).resolve_left hg
      have him := im_eq_zero_of_normalized_besselJ_eq_zero hnu hw0 hwK
      have hwR : (w.re : ℂ) = w := Complex.ext (ofReal_re _) (by simp only [ofReal_im, him])
      have hr0 : w.re ≠ 0 := fun h => hw0 (by rw [← hwR, h, ofReal_zero])
      rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · have hpos' : 0 < -w.re := neg_pos.mpr hneg
        have hw' : F ((-w.re : ℝ) : ℂ) = 0 := by rw [ofReal_neg, hwR, hEven]; exact hw
        obtain ⟨k, hk⟩ := hjcomplete (-w.re) hpos'
          ((hzeroB (ofReal_ne_zero.mpr hpos'.ne')).mp hw')
        exact ⟨k, Or.inr (by rw [hk, ofReal_neg, neg_neg, hwR])⟩
      · obtain ⟨k, hk⟩ := hjcomplete w.re hpos
          ((hzeroB (ofReal_ne_zero.mpr hpos.ne')).mp (hwR.symm ▸ hw))
        exact ⟨k, Or.inl (by rw [hk, hwR])⟩
    · rintro ⟨k, rfl | rfl⟩
      · exact (hzeroB (ofReal_ne_zero.mpr (hjpositive k).ne')).mpr (hjzero k)
      · exact (hEven (j k)).trans
          ((hzeroB (ofReal_ne_zero.mpr (hjpositive k).ne')).mpr (hjzero k))
  let D := MeromorphicOn.divisor F Set.univ
  have hm : MeromorphicOn F Set.univ := fun w _ => (hA w).meromorphicAt
  have hD (w : ℂ) : D w = if F w = 0 then 1 else 0 := by
    by_cases hw : F w = 0
    · have hw0 : w ≠ 0 := fun h => by simp only [h, hF₀, one_ne_zero] at hw
      have hK := (mul_eq_zero.mp hw).resolve_left hg
      have hdf := deriv_normalized_besselJ_ne_zero_of_eq_zero ((nu : ℂ)) hw0 hK
      have hF' : deriv F w ≠ 0 := by
        dsimp only [F]
        rw [deriv_const_mul_field]
        exact mul_ne_zero hg hdf
      have horder := (hA w).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hw hF'
      simp only [D, ite_eq_left hw,
        hm.divisor_eq_analyticOrderNatAt (hA w) (mem_univ w),
        analyticOrderNatAt, horder, ENat.toNat_one, Nat.cast_one]
    · simpa only [D, ite_eq_right hw] using (hA w).divisor_apply_eq_zero
        (U := Set.univ) hw
  have hDS (w : ℂ) : w ∈ D.support ↔ F w = 0 := by
    rw [Function.mem_support, hD]
    split <;> simp_all
  let w (p : ℕ × Bool) : ℂ := if p.2 then (j p.1 : ℂ) else -(j p.1 : ℂ)
  have hw (p : ℕ × Bool) : w p ∈ D.support := by
    apply (hDS _).2
    apply (hzero_iff _).2
    exact ⟨p.1, by rcases p with ⟨k, b⟩; cases b <;> simp [w]⟩
  let e : ℕ × Bool → D.support := fun p => ⟨w p, hw p⟩
  have hnorm (p : ℕ × Bool) : ‖w p‖ = j p.1 := by
    rcases p with ⟨k, b⟩
    cases b <;> simp [w, Real.norm_eq_abs, abs_of_pos (hjpositive k)]
  have hsign (p : ℕ × Bool) : 0 < (w p).re ↔ p.2 = true := by
    rcases p with ⟨k, b⟩
    cases b <;> simp [w, hjpositive k, not_lt_of_ge (hjpositive k).le]
  have he : Function.Bijective e := by
    constructor
    · intro p q h
      have hwq : w p = w q := congrArg Subtype.val h
      have hpq : p.1 = q.1 :=
        hj.injective ((hnorm p).symm.trans ((congrArg norm hwq).trans (hnorm q)))
      have hpq' : p.2 = true ↔ q.2 = true := by
        rw [← hsign p, ← hsign q, hwq]
      exact Prod.ext hpq (Bool.eq_iff_iff.mpr hpq')
    · intro w₀
      obtain ⟨k, h | h⟩ := (hzero_iff (w₀ : ℂ)).mp ((hDS w₀).mp w₀.property)
      · exact ⟨(k, true), Subtype.ext (by simpa only [e, w, ite_true] using h.symm)⟩
      · exact ⟨(k, false), Subtype.ext (by simpa only [e, w, Bool.false_eq_true, ite_false]
          using h.symm)⟩
  let E : (ℕ × Bool) ≃ D.support := Equiv.ofBijective e he
  have hsum := hOrder.summable_divisor_toNat_mul_norm_inv_sq hF (by norm_num)
  have hprod := TauCeti.hasProd_divisorProductOne hsum z
  have hsub : Function.mulSupport
      (fun ρ : ℂ => weierstrassFactor 1 (ρ⁻¹ * z) ^ (D ρ).toNat) ⊆ D.support := by
    intro ρ hρ
    by_contra h
    have hzero := Function.notMem_support.mp h
    exact hρ (by simp only [hzero, Int.toNat_zero, pow_zero])
  have hP : HasProd (fun p : ℕ × Bool =>
      weierstrassFactor 1 ((w p)⁻¹ * z)) (TauCeti.divisorProductOne F z) := by
    have h := E.hasProd_iff.mpr ((hasProd_subtype_iff_of_mulSupport_subset hsub).mpr hprod)
    refine h.congr_fun fun p => ?_
    have hp : F (w p) = 0 := (hDS _).mp (hw p)
    simp only [Function.comp_def, E, Equiv.ofBijective_apply, e, hD, hp, ite_true,
      Int.toNat_one, pow_one]
  have hPaired : HasProd (fun k => 1 - z ^ 2 / (j k : ℂ) ^ 2)
      (TauCeti.divisorProductOne F z) := by
    apply hP.prod_fiberwise
    intro k
    have h := hasProd_fintype (fun b : Bool => weierstrassFactor 1 ((w (k, b))⁻¹ * z))
    rw [Fintype.prod_bool] at h
    simp only [w, ite_true, Bool.false_eq_true, ite_false] at h
    have hpair :
        weierstrassFactor 1 ((j k : ℂ)⁻¹ * z) * weierstrassFactor 1 ((-(j k : ℂ))⁻¹ * z) =
          1 - z ^ 2 / (j k : ℂ) ^ 2 := by
      rw [weierstrassFactor_one_left, weierstrassFactor_one_left, inv_neg, neg_mul,
        mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      have hk : (j k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hjpositive k).ne'
      field_simp [hk]
      ring
    rw [hpair] at h
    exact h
  have hF₀_ne : F 0 ≠ 0 := by rw [hF₀]; exact one_ne_zero
  -- Apply TauCeti's order-one Hadamard theorem to the normalized entire kernel.
  have hHad := hOrder.eq_mul_cexp_logDeriv_mul_divisorProductOne hF hF₀_ne z
  simp only [hF₀, hld, zero_mul, exp_zero, one_mul] at hHad
  rw [← hHad] at hPaired
  exact hPaired

end DLMF.Bessel
