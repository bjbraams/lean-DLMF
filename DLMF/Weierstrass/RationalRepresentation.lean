/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Weierstrass.EllipticFunctionsAndInvariants
import DLMF.Weierstrass.Basic.LatticesAndSigma
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Rational representation of elliptic functions

Temme, *Special Functions* (1996), Exercise 12.6, p. 331. A common polynomial denominator expresses
the
meromorphic identity without evaluating independently singular factors.
A polynomial in `℘` clears the poles away from the lattice. For an even elliptic
function, subtracting powers of `℘` cancels the principal part at a lattice point.
The odd part divided by `℘′` is even, giving the second polynomial numerator.
-/

public noncomputable section
open Complex Filter PeriodPair Polynomial Set
open scoped Topology

namespace DLMF.Weierstrass

/-- Compact set of representatives modulo a period lattice. -/
private theorem exists_compact_lattice_representatives (L : PeriodPair) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ z : ℂ, ∃ l ∈ L.lattice, z + l ∈ K := by
  let b := L.latticeBasis
  let B := b.ofZLatticeBasis ℝ
  refine ⟨B.parallelepiped, B.parallelepiped.isCompact, fun z => ?_⟩
  let l : L.lattice := b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => ⌊B.repr z i⌋)
  refine ⟨(-l : L.lattice), (-l).2, ?_⟩
  simp [parallelepiped_basis_eq, l, B, Int.floor_le, Int.lt_floor_add_one, le_of_lt,
    add_comm (1 : ℝ)]

/-- Only finitely many failures of analyticity on a compact set for a meromorphic function. -/
private theorem finite_bad_analytic_points {f : ℂ → ℂ} (hf : Meromorphic f)
    {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | ¬ AnalyticAt ℂ f z}.Finite := by
  by_contra hn
  have hi : {z ∈ K | ¬ AnalyticAt ℂ f z}.Infinite := hn
  obtain ⟨z, _, hacc⟩ := hi.exists_accPt_of_subset_isCompact hK (fun _ hz => hz.1)
  have he := accPt_iff_frequently_nhdsNE.mp hacc
  have ha := (hf z).eventually_analyticAt
  exact ((he.and_eventually ha).exists).elim (fun _ h => h.1.2 h.2)

/-- The meromorphic order of a periodic function is invariant under translation by periods. -/
private theorem meromorphicOrderAt_periodic (L : PeriodPair) {f : ℂ → ℂ}
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    meromorphicOrderAt f (z + l) = meromorphicOrderAt f z := by
  have h := meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt
    (f := f) (c := l) (x := z)
  rw [show (fun w => f (w + l)) = f from funext (fun w => hper w l hl)] at h
  exact h.symm

/-- A polynomial in Weierstrass P is meromorphic. -/
private theorem meromorphic_polynomial_weierstrassP (L : PeriodPair) (C : Polynomial ℂ) :
    Meromorphic (fun z => C.eval (℘[L] z)) := by
  induction C using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    change Meromorphic ((fun z => p.eval (℘[L] z)) + fun z => q.eval (℘[L] z))
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    change Meromorphic ((fun _ : ℂ => a) * (℘[L] ^ n))
    exact (Meromorphic.const a).mul (L.meromorphic_weierstrassP.pow (n := n))

/-- A polynomial in Weierstrass P is analytic away from lattice points. -/
private theorem analyticAt_polynomial_weierstrassP (L : PeriodPair) (C : Polynomial ℂ)
    {z : ℂ} (hz : z ∉ L.lattice) : AnalyticAt ℂ (fun w => C.eval (℘[L] w)) z := by
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
    (L.analyticOnNhd_weierstrassP z hz).aeval_polynomial C

/-- An analytic zero has order at least one. -/
private theorem one_le_order_of_analytic_zero {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z)
    (hz : f z = 0) : (1 : WithTop ℤ) ≤ meromorphicOrderAt f z := by
  have hp : 0 < meromorphicOrderAt f z := by
    apply (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).mp
    rw [← hz]
    exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases h : meromorphicOrderAt f z = ⊤
  · rw [h]; exact le_top
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← hk] at hp ⊢
  have hk' : (0 : ℤ) < k := WithTop.coe_lt_coe.mp hp
  exact WithTop.coe_le_coe.mpr (by omega : (1 : ℤ) ≤ k)

/-- Nonnegative pole multiplicity from the negative meromorphic order. -/
private def poleOrder (f : ℂ → ℂ) (z : ℂ) : ℕ :=
  (-(meromorphicOrderAt f z).untopD 0).toNat

/-- At a pole the meromorphic order is the negative of its multiplicity. -/
private theorem neg_poleOrder_eq_order {f : ℂ → ℂ} {z : ℂ} (h : meromorphicOrderAt f z < 0) :
    ((-(poleOrder f z : ℤ) : ℤ) : WithTop ℤ) = meromorphicOrderAt f z := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
  rw [← hk] at h ⊢
  have h' : (k : ℤ) < 0 := WithTop.coe_lt_coe.mp h
  simp only [poleOrder, ← hk, WithTop.untopD_coe, Int.toNat_of_nonneg (by omega : 0 ≤ -k),
    neg_neg]

/-- Clear poles away from lattice points by a polynomial in Weierstrass P. -/
private theorem exists_polynomial_clears_elliptic_poles (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) :
    ∃ C : Polynomial ℂ, C ≠ 0 ∧
      ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt (fun w => C.eval (℘[L] w) * f w) z := by
  classical
  obtain ⟨K, hK, hRep⟩ := exists_compact_lattice_representatives L
  let S := (finite_bad_analytic_points hf hK).toFinset
  let Q (v : ℂ) : Polynomial ℂ := (X - C (℘[L] v)) ^ poleOrder f v
  let P := ∏ v ∈ S, Q v
  have hPn : P ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  refine ⟨P, hPn, fun z hz => ?_⟩
  have hPA := analyticAt_polynomial_weierstrassP L P hz
  change 0 ≤ meromorphicOrderAt ((fun w => P.eval (℘[L] w)) * f) z
  rw [meromorphicOrderAt_mul hPA.meromorphicAt (hf z)]
  by_cases ho : 0 ≤ meromorphicOrderAt f z
  · exact add_nonneg hPA.meromorphicOrderAt_nonneg ho
  obtain ⟨l, hl, hvK⟩ := hRep z
  let v := z + l
  have hOrd := meromorphicOrderAt_periodic L hper z hl
  have hV : v ∈ S := by
    apply (finite_bad_analytic_points hf hK).mem_toFinset.mpr
    exact ⟨hvK, fun h => ho (hOrd ▸ h.meromorphicOrderAt_nonneg)⟩
  have hPv : ℘[L] v = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
  have hPord : (((poleOrder f v : ℕ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w => P.eval (℘[L] w)) z := by
    have H (u : ℂ) : AnalyticAt ℂ (fun w => (℘[L] w - ℘[L] u) ^ poleOrder f u) z :=
      ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).pow _
    have he : (fun w => P.eval (℘[L] w)) =
        fun w => ∏ u ∈ S, (℘[L] w - ℘[L] u) ^ poleOrder f u := by
      funext w
      simp [P, Q, Polynomial.eval_prod]
    rw [he, meromorphicOrderAt_fun_prod (fun u _ => (H u).meromorphicAt)]
    calc
      _ ≤ meromorphicOrderAt (fun w => (℘[L] w - ℘[L] v) ^ poleOrder f v) z := by
        let G (w : ℂ) := ℘[L] w - ℘[L] v
        have hG : AnalyticAt ℂ G z := (L.analyticOnNhd_weierstrassP z hz).fun_sub analyticAt_const
        change _ ≤ meromorphicOrderAt (G ^ poleOrder f v) z
        have hOne := one_le_order_of_analytic_zero hG (sub_eq_zero.mpr hPv.symm)
        have hPow (n : ℕ) : (((n : ℕ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (G ^ n) z := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, meromorphicOrderAt_mul (hG.pow n).meromorphicAt hG.meromorphicAt,
              Nat.cast_succ, WithTop.coe_add, WithTop.coe_one]
            exact add_le_add ih hOne
        exact hPow _
      _ ≤ _ := Finset.single_le_sum (fun u _ => (H u).meromorphicOrderAt_nonneg) hV
  have hneg : meromorphicOrderAt f v < 0 := hOrd.symm ▸ lt_of_not_ge ho
  calc
    0 = (((poleOrder f v : ℕ) : ℤ) : WithTop ℤ) + meromorphicOrderAt f z := by
      rw [← hOrd, ← neg_poleOrder_eq_order hneg, ← WithTop.coe_add, add_neg_cancel,
        WithTop.coe_zero]
    _ ≤ _ := by gcongr

/-- Negation preserves approach to zero through nonzero points. -/
private theorem tendsto_neg_nhdsNE (z : ℂ) :
    Tendsto (fun u : ℂ => -u) (𝓝[≠] z) (𝓝[≠] (-z)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds, ?_⟩
  have h : ∀ᶠ u in 𝓝[≠] z, u ≠ z := self_mem_nhdsWithin
  exact h.mono (fun _ hu he => hu (neg_injective he))

/-- The order at zero of an even meromorphic function has even parity. -/
private theorem even_order_of_even_meromorphic {f : ℂ → ℂ} {m : ℤ}
    (hf : MeromorphicAt f 0) (he : ∀ z, f (-z) = f z) (hm : meromorphicOrderAt f 0 = m) :
    Even m := by
  obtain ⟨G, hG, hG₀, hE⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have hn : Tendsto (fun z : ℂ => -z) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [neg_zero] using tendsto_neg_nhdsNE 0
  have hne : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hEq : G =ᶠ[𝓝[≠] (0 : ℂ)] fun z => (-1 : ℂ) ^ m * G (-z) := by
    filter_upwards [hE, hn.eventually hE, hne] with z h₁ h₂ hz
    apply mul_left_cancel₀ (zpow_ne_zero m hz)
    calc
      _ = f z := by simpa only [sub_zero, smul_eq_mul] using h₁.symm
      _ = f (-z) := (he z).symm
      _ = (-z) ^ m * G (-z) := by simpa only [sub_zero, smul_eq_mul] using h₂
      _ = _ := by rw [show -z = (-1 : ℂ) * z by ring, mul_zpow]; ring
  have ht := hG.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds
    (s := ({(0 : ℂ)} : Set ℂ)ᶜ))
  have hLim := (ht.comp hn).const_mul ((-1 : ℂ) ^ m)
  have heq : G 0 = (-1 : ℂ) ^ m * G 0 := tendsto_nhds_unique (ht.congr' hEq) hLim
  have hSign : (-1 : ℂ) ^ m = 1 := mul_right_cancel₀ hG₀ (by simpa only [one_mul] using heq.symm)
  by_contra hm'
  rw [neg_one_zpow_eq_ite, ite_eq_right hm'] at hSign
  norm_num at hSign

/-- Even pole multiplicity at the origin for an even elliptic function. -/
private theorem pole_order_of_even_elliptic {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) (he : ∀ z, f (-z) = f z)
    (h : meromorphicOrderAt f 0 < 0) :
    ∃ k : ℕ, 0 < k ∧ meromorphicOrderAt f 0 = ((-(2 * (k : ℤ)) : ℤ) : WithTop ℤ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
  have hm₀ : m < 0 := WithTop.coe_lt_coe.mp (hm ▸ h)
  obtain ⟨j, hj⟩ := even_order_of_even_meromorphic hf he hm.symm
  have hJ : 0 ≤ -j := by omega
  refine ⟨(-j).toNat, ?_, ?_⟩
  · omega
  · rw [← hm, Int.toNat_of_nonneg hJ]
    congr 1
    omega

/-- Subtract a scaled power of Weierstrass P to raise the order at zero. -/
private theorem exists_sub_weierstrassP_pow_order_gt (L : PeriodPair) {f : ℂ → ℂ} {k : ℕ}
    (hf : MeromorphicAt f 0)
    (ho : meromorphicOrderAt f 0 = ((-(2 * (k : ℤ)) : ℤ) : WithTop ℤ)) :
    ∃ c : ℂ, meromorphicOrderAt f 0 <
      meromorphicOrderAt (fun z => f z - c * ℘[L] z ^ k) 0 := by
  let m : ℤ := -(2 * (k : ℤ))
  obtain ⟨G, hA, _, hF⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  obtain ⟨Q, hQ, hQne, hP⟩ := (meromorphicOrderAt_eq_int_iff (L.meromorphic_weierstrassP 0)).mp
    (show meromorphicOrderAt ℘[L] (0 : ℂ) = ((-2 : ℤ) : WithTop ℤ) from
      L.order_weierstrassP 0 (zero_mem _))
  let c : ℂ := G 0 / Q 0 ^ k
  let T (z : ℂ) := G z - c * Q z ^ k
  have hTa : AnalyticAt ℂ T 0 := hA.sub (analyticAt_const.mul (hQ.pow _))
  have hT₀ : T 0 = 0 := by
    simp only [T, c, div_mul_cancel₀ _ (pow_ne_zero _ hQne), sub_self]
  have hRep : (fun z => f z - c * ℘[L] z ^ k) =ᶠ[𝓝[≠] (0 : ℂ)] fun z => z ^ m * T z := by
    filter_upwards [hF, hP] with z hz hp
    simp only [sub_zero, smul_eq_mul] at hz hp
    rw [hz, hp, mul_pow]
    have he : (z ^ (-2 : ℤ)) ^ k = z ^ m := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
    rw [he]
    unfold T
    ring
  refine ⟨c, ?_⟩
  rw [meromorphicOrderAt_congr hRep, ho]
  let R (z : ℂ) := z ^ m
  have hR : MeromorphicAt R 0 := analyticAt_id.meromorphicAt.zpow m
  have hOrdR : meromorphicOrderAt R (0 : ℂ) = (m : WithTop ℤ) := by
    change meromorphicOrderAt ((fun z : ℂ => z) ^ m) 0 = _
    simpa only [sub_zero] using
      (meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := m))
  change (m : WithTop ℤ) < meromorphicOrderAt (R * T) 0
  rw [meromorphicOrderAt_mul hR hTa.meromorphicAt, hOrdR]
  calc
    (m : WithTop ℤ) < ((m + 1 : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr (by omega)
    _ ≤ _ := by
      rw [WithTop.coe_add, WithTop.coe_one]
      gcongr
      exact one_le_order_of_analytic_zero hTa hT₀

/-- Polynomial representation of a pole-free elliptic function. -/
private theorem exists_polynomial_of_no_elliptic_poles (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z)
    (hout : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z)
    (h0 : 0 ≤ meromorphicOrderAt f 0) :
    ∃ C : Polynomial ℂ, ∀ z, AnalyticAt ℂ f z → f z = C.eval (℘[L] z) := by
  have H (z : ℂ) : 0 ≤ meromorphicOrderAt f z := by
    by_cases hz : z ∈ L.lattice
    · simpa only [zero_add] using
        (show 0 ≤ meromorphicOrderAt f (0 + z) by
          rw [meromorphicOrderAt_periodic L hper 0 hz]
          exact h0)
    · exact hout z hz
  obtain ⟨c, hc⟩ := exists_eq_const_of_periodic_of_order_nonneg L hf hper H
  exact ⟨C c, fun z hz => by rw [Polynomial.eval_C]; exact hc z hz⟩

/-- Polynomial representation of an even elliptic function with poles only on the lattice. -/
private theorem exists_polynomial_of_even_lattice_pole (L : PeriodPair) (n : ℕ) {f : ℂ → ℂ}
    (hf : Meromorphic f) (he : ∀ z, f (-z) = f z)
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z)
    (hout : ∀ z ∉ L.lattice, 0 ≤ meromorphicOrderAt f z)
    (hn : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f 0) :
    ∃ C : Polynomial ℂ, ∀ z ∉ L.lattice, AnalyticAt ℂ f z → f z = C.eval (℘[L] z) := by
  induction n generalizing f with
  | zero =>
    have h0 : 0 ≤ meromorphicOrderAt f 0 := by simpa only [Nat.cast_zero, neg_zero,
      WithTop.coe_zero] using hn
    obtain ⟨P, hP⟩ := exists_polynomial_of_no_elliptic_poles L hf hper hout h0
    exact ⟨P, fun z _ hz => hP z hz⟩
  | succ n ih =>
    by_cases h0 : 0 ≤ meromorphicOrderAt f 0
    · obtain ⟨P, hP⟩ := exists_polynomial_of_no_elliptic_poles L hf hper hout h0
      exact ⟨P, fun z _ hz => hP z hz⟩
    obtain ⟨k, _, hk⟩ := pole_order_of_even_elliptic (hf 0) he (lt_of_not_ge h0)
    obtain ⟨c, hc⟩ := exists_sub_weierstrassP_pow_order_gt L (hf 0) hk
    let Q (z : ℂ) := c * ℘[L] z ^ k
    let G (z : ℂ) := f z - Q z
    have hQ : Meromorphic Q := (Meromorphic.const c).mul (L.meromorphic_weierstrassP.pow (n := k))
    have hG : Meromorphic G := hf.sub hQ
    have hQa (z : ℂ) (hz : z ∉ L.lattice) : AnalyticAt ℂ Q z :=
      analyticAt_const.mul ((L.analyticOnNhd_weierstrassP z hz).pow _)
    have hGe (z : ℂ) : G (-z) = G z := by simp only [G, Q, he, weierstrassP_neg]
    have hGp (z l : ℂ) (hl : l ∈ L.lattice) : G (z + l) = G z := by
      unfold G Q
      rw [hper _ _ hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
    have hGo (z : ℂ) (hz : z ∉ L.lattice) : 0 ≤ meromorphicOrderAt G z := by
      have hB := meromorphicOrderAt_add (hf z) (hQa z hz).neg.meromorphicAt
      have hh : 0 ≤ min (meromorphicOrderAt f z) (meromorphicOrderAt (-Q) z) :=
        le_min (hout z hz) (hQa z hz).neg.meromorphicOrderAt_nonneg
      unfold G
      exact (hh.trans hB).trans_eq (congrArg (fun F => meromorphicOrderAt F z)
        (sub_eq_add_neg f Q).symm)
    have hGt : ((-(n.succ : ℤ) : ℤ) : WithTop ℤ) < meromorphicOrderAt G 0 :=
      hn.trans_lt hc
    have hGn : ((-(n : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G 0 := by
      cases hM : meromorphicOrderAt G 0 with
      | top => exact le_top
      | coe p =>
        rw [hM] at hGt
        have hp := WithTop.coe_lt_coe.mp hGt
        exact WithTop.coe_le_coe.mpr (by omega)
    obtain ⟨P, hP⟩ := ih hG hGe hGp hGo hGn
    refine ⟨P + monomial k c, fun z hz ha => ?_⟩
    have hGa : AnalyticAt ℂ G z := ha.sub (hQa z hz)
    calc
      f z = G z + c * ℘[L] z ^ k := by unfold G Q; ring
      _ = _ := by rw [hP z hz hGa, Polynomial.eval_add, Polynomial.eval_monomial]

/-- Rational representation of an even elliptic function in Weierstrass P. -/
private theorem exists_rational_even_elliptic (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (he : ∀ z, f (-z) = f z)
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) :
    ∃ A C : Polynomial ℂ, C ≠ 0 ∧
      ∀ z ∉ L.lattice, AnalyticAt ℂ f z → C.eval (℘[L] z) ≠ 0 →
        f z = A.eval (℘[L] z) / C.eval (℘[L] z) := by
  obtain ⟨C, hC, hO⟩ := exists_polynomial_clears_elliptic_poles L hf hper
  let G (z : ℂ) := C.eval (℘[L] z) * f z
  have hG : Meromorphic G := (meromorphic_polynomial_weierstrassP L C).mul hf
  have hGe (z : ℂ) : G (-z) = G z := by simp only [G, he, weierstrassP_neg]
  have hGp (z l : ℂ) (hl : l ∈ L.lattice) : G (z + l) = G z := by
    unfold G
    rw [hper _ _ hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
  have hB : ((-(poleOrder G 0 : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt G 0 := by
    by_cases hneg : meromorphicOrderAt G 0 < 0
    · exact (neg_poleOrder_eq_order hneg).le
    · apply le_trans _ (le_of_not_gt hneg)
      exact WithTop.coe_le_coe.mpr (by omega : -(poleOrder G 0 : ℤ) ≤ 0)
  obtain ⟨A, hA⟩ := exists_polynomial_of_even_lattice_pole L _ hG hGe hGp hO hB
  refine ⟨A, C, hC, fun z hz ha hval => (eq_div_iff hval).mpr ?_⟩
  have He := hA z hz ((analyticAt_polynomial_weierstrassP L C hz).mul ha)
  simpa only [G, mul_comm] using He

/-- Cubic polynomial in the Weierstrass differential equation. -/
private def weierstrassCubic (L : PeriodPair) : Polynomial ℂ :=
  C 4 * X ^ 3 - C L.g₂ * X - C L.g₃

/-- The Weierstrass cubic is nonzero. -/
private theorem weierstrassCubic_ne_zero (L : PeriodPair) : weierstrassCubic L ≠ 0 := by
  intro h
  have E := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  norm_num [weierstrassCubic, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at E

/-- Find a regular point off the lattice avoiding the roots of a polynomial in P. -/
private theorem exists_regular_point_eval_ne_zero (L : PeriodPair) {f : ℂ → ℂ}
    (hf : Meromorphic f) (C : Polynomial ℂ) (hC : C ≠ 0) :
    ∃ z, z ∉ L.lattice ∧ AnalyticAt ℂ f z ∧ C.eval (℘[L] z) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := C.roots.toFinset.finite_toSet.exists_notMem
  have hCx : C.eval x ≠ 0 := fun h =>
    hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hC).mpr h))
  obtain ⟨w, hw, hP⟩ := L.exists_weierstrassP_eq x
  have hL : ∀ᶠ u in 𝓝[≠] w, u ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
  have he : ∀ᶠ u in 𝓝[≠] w, C.eval (℘[L] u) ≠ 0 :=
    ((analyticAt_polynomial_weierstrassP L C hw).continuousAt.eventually_ne
      (by rw [hP]; exact hCx)).filter_mono nhdsWithin_le_nhds
  exact (hL.and ((hf w).eventually_analyticAt.and he)).exists

/-- Every elliptic function is rational in `℘` and `℘'`,
Temme Exercise 12.6. The common regular locus is stated
explicitly because a meromorphic function's assigned values at its poles are arbitrary. -/
theorem exists_polynomial_weierstrass_representation (L : PeriodPair) (f : ℂ → ℂ)
    (hf : Meromorphic f) (hper : ∀ w ∈ L.lattice, Function.Periodic f w) :
    ∃ A B C : Polynomial ℂ, C ≠ 0 ∧
      (∃ z, z ∉ L.lattice ∧ AnalyticAt ℂ f z ∧ C.eval (℘[L] z) ≠ 0) ∧
      ∀ z, z ∉ L.lattice → AnalyticAt ℂ f z → C.eval (℘[L] z) ≠ 0 →
        f z = (A.eval (℘[L] z) + deriv (fun w => ℘[L] w) z * B.eval (℘[L] z)) /
          C.eval (℘[L] z) := by
  let E (z : ℂ) := (f z + f (-z)) / 2
  let O (z : ℂ) := (f z - f (-z)) / (2 * ℘'[L] z)
  have hneg : Meromorphic (fun z => f (-z)) := fun z =>
    (hf (-z)).comp_analyticAt (by fun_prop)
  have hEm : Meromorphic E := (hf.add hneg).div (Meromorphic.const 2)
  have hOm : Meromorphic O :=
    (hf.sub hneg).div ((Meromorphic.const 2).mul L.meromorphic_derivWeierstrassP)
  have hEe (z : ℂ) : E (-z) = E z := by simp only [E, neg_neg, add_comm]
  have hOe (z : ℂ) : O (-z) = O z := by
    simp only [O, neg_neg, derivWeierstrassP_neg]
    rw [show f (-z) - f z = -(f z - f (-z)) by ring, mul_neg, neg_div_neg_eq]
  have hnegPer (z w : ℂ) (hw : w ∈ L.lattice) : f (-(z + w)) = f (-z) := by
    rw [neg_add]
    exact hper (-w) (neg_mem hw) (-z)
  obtain ⟨AE, CE, hCE, hE⟩ := exists_rational_even_elliptic L hEm hEe
    (fun z l hl => by simp only [E, hper l hl z, hnegPer z l hl])
  obtain ⟨AO, CO, hCO, hO⟩ := exists_rational_even_elliptic L hOm hOe
    (fun z l hl => by simp only [O, hper l hl z, hnegPer z l hl, L.derivWeierstrassP_add_coe z ⟨l,
      hl⟩])
  let D := weierstrassCubic L
  let A := AE * (CO * D)
  let B := AO * (CE * D)
  let C := CE * CO * D
  have hC : C ≠ 0 := mul_ne_zero (mul_ne_zero hCE hCO) (weierstrassCubic_ne_zero L)
  let R (z : ℂ) := (A.eval (℘[L] z) + ℘'[L] z * B.eval (℘[L] z)) / C.eval (℘[L] z)
  have hEq (z : ℂ) (hz : z ∉ L.lattice) (ha : AnalyticAt ℂ f z)
      (hna : AnalyticAt ℂ f (-z)) (hCz : C.eval (℘[L] z) ≠ 0) : f z = R z := by
    have hc : (CE.eval (℘[L] z) * CO.eval (℘[L] z)) * D.eval (℘[L] z) ≠ 0 := by
      simpa only [C, Polynomial.eval_mul] using hCz
    have hCe := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
    have hCo := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
    have hDi := right_ne_zero_of_mul hc
    have hDr := L.derivWeierstrassP_sq z hz
    have hDval : D.eval (℘[L] z) = ℘'[L] z ^ 2 := by
      simpa only [D, weierstrassCubic, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using hDr.symm
    have hd : ℘'[L] z ≠ 0 := fun h => hDi (by rw [hDval, h, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have hN : AnalyticAt ℂ (fun z => f (-z)) z := hna.comp (by fun_prop)
    have hEa : AnalyticAt ℂ E z := (ha.add hN).div_const
    have he := hE z hz hEa hCe
    have ho := hO z hz ((ha.sub hN).div
      (analyticAt_const.mul (L.analyticOnNhd_derivWeierstrassP z hz))
      (mul_ne_zero (by norm_num) hd)) hCo
    calc
      f z = E z + ℘'[L] z * O z := by
        unfold E O
        field_simp [hd]
        ring
      _ = R z := by
        rw [he, ho]
        simp only [R, A, B, C, Polynomial.eval_mul]
        field_simp [hCe, hCo, hDi]
  refine ⟨A, B, C, hC, exists_regular_point_eval_ne_zero L hf C hC, ?_⟩
  intro z hz hA hCv
  have hR : AnalyticAt ℂ R z :=
    ((analyticAt_polynomial_weierstrassP L A hz).add
      ((L.analyticOnNhd_derivWeierstrassP z hz).mul
        (analyticAt_polynomial_weierstrassP L B hz))).div
      (analyticAt_polynomial_weierstrassP L C hz) hCv
  have hL : ∀ᶠ u in 𝓝[≠] z, u ∉ L.lattice :=
    mem_nhdsWithin_of_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hE : f =ᶠ[𝓝[≠] z] R := by
    filter_upwards [hL, (hf z).eventually_analyticAt,
      (tendsto_neg_nhdsNE z).eventually (hf (-z)).eventually_analyticAt,
      ((analyticAt_polynomial_weierstrassP L C hz).continuousAt.eventually_ne
        hCv).filter_mono nhdsWithin_le_nhds] with u hu ha hna hCvu
    exact hEq u hu ha hna hCvu
  rw [PeriodPair.deriv_weierstrassP]
  change f z = R z
  exact tendsto_nhds_unique ((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hE)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end DLMF.Weierstrass
