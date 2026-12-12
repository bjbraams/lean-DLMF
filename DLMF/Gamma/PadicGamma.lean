/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.Basic.PadicGamma

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Continuity and congruences for Morita's gamma function

Statements from Andrews, Askey and Roy, *Special Functions*, §1.12, pp. 45–46, for odd prime `p`.
-/

public section

open Finset Filter PadicInt
open scoped Classical Topology

namespace DLMF.Gamma

/-- Recurrence of the integer product skipping multiples of the prime. -/
private theorem padicGammaInteger_succ (p n : ℕ) :
    padicGammaInteger p (n + 1) = -(if p ∣ n then 1 else (n : ℤ)) * padicGammaInteger p n := by
  cases n with
  | zero => simp [padicGammaInteger]
  | succ n =>
    simp only [padicGammaInteger, pow_succ (-1 : ℤ) (n + 1),
      prod_Ico_succ_top (show 1 ≤ n + 1 by omega)]
    ring

/-- The product of all units modulo a positive power of an odd prime is minus one. -/
private theorem prod_units_zmod_prime_pow (p r : ℕ) [NeZero (p ^ r)]
    (hp : p.Prime) (hp₂ : p ≠ 2) (hr : 0 < r) :
    (∏ x : (ZMod (p ^ r))ˣ, x) = -1 := by
  let : IsCyclic (ZMod (p ^ r))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp₂ r
  let U := (ZMod (p ^ r))ˣ
  have hpN : p ≤ p ^ r := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p hr.ne')
  have hpN₂ : 2 < p ^ r := (lt_of_le_of_ne hp.two_le hp₂.symm).trans_le hpN
  have hne : (-1 : U) ≠ 1 := by
    intro h
    have H := congrArg (fun x : U => (x : ZMod (p ^ r))) h
    rw [Units.val_neg, Units.val_one] at H
    rcases ZMod.neg_one_eq_one_iff.mp H with H | H <;> omega
  have hsq : ({x : U | x ^ 2 = 1} : Finset U) = {1, -1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [insert_subset_iff]
    · have hcard := IsCyclic.card_pow_eq_one_le (α := U) (n := 2) (by omega)
      have hmem : (1 : U) ∉ ({-1} : Finset U) := by simpa only [mem_singleton] using hne.symm
      rw [card_insert_of_notMem hmem, card_singleton]
      exact hcard
  have hInv (x : U) (hx : x ∈ (univ.erase (-1 : U))) (hx₁ : x ≠ 1) : x⁻¹ ≠ x := by
    intro he
    have hh : x ^ 2 = 1 := calc
      _ = x⁻¹ * x := by rw [pow_two, he]
      _ = _ := inv_mul_cancel x
    have hm : x ∈ ({1, -1} : Finset U) := hsq ▸ (mem_filter.mpr ⟨mem_univ _, hh⟩)
    simp only [mem_insert, mem_singleton] at hm
    exact hm.elim hx₁ (ne_of_mem_erase hx)
  have hProd : (∏ x ∈ univ.erase (-1 : U), x) = 1 :=
    prod_involution (fun x _ => x⁻¹) (by simp) hInv
      (fun x hx => by simpa [inv_eq_iff_eq_inv] using hx) (by simp)
  rw [← insert_erase (mem_univ (-1 : U)), prod_insert (notMem_erase _ _), hProd, mul_one]

/-- The integer Gamma product is one modulo the odd prime power at that power. -/
private theorem padicGammaInteger_prime_pow (p r : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hr : 0 < r) :
    (padicGammaInteger p (p ^ r) : ZMod (p ^ r)) = 1 := by
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let U := (ZMod (p ^ r))ˣ
  let s := (range (p ^ r)).filter fun j => ¬ p ∣ j
  have hUnits (x : U) : (x : ZMod (p ^ r)).val ∈ s := by
    have hCast := ZMod.natCast_zmod_val (x : ZMod (p ^ r))
    have hcop := (ZMod.isUnit_iff_coprime _ _).mp (hCast.symm ▸ x.isUnit)
    have hcop' : p.Coprime (x : ZMod (p ^ r)).val :=
      hcop.symm.coprime_dvd_left (dvd_pow_self p hr.ne')
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hp.coprime_iff_not_dvd.1 hcop'⟩
  have hUnit (j : ℕ) (hj : j ∈ s) : IsUnit (j : ZMod (p ^ r)) :=
    (ZMod.isUnit_iff_coprime j _).2
      ((hp.coprime_iff_not_dvd.2 (mem_filter.mp hj).2).symm.pow_right _)
  have hprod : ∏ j ∈ s, (j : ZMod (p ^ r)) = -1 := by
    have hprodU := congrArg (Units.coeHom (ZMod (p ^ r)))
      (prod_units_zmod_prime_pow p r hp hp₂ hr)
    simp only [map_prod, Units.coeHom_apply, Units.val_neg, Units.val_one] at hprodU
    rw [← hprodU]
    symm
    refine prod_bij (fun x _ => (x : ZMod (p ^ r)).val)
      (fun x _ => hUnits x) ?_ ?_ ?_
    · intro x _ y _ hxy
      exact Units.ext ((ZMod.val_injective _).eq_iff.mp hxy)
    · intro j hj
      refine ⟨(hUnit j hj).unit, mem_univ _, ?_⟩
      rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)]
    · intro x _
      exact (ZMod.natCast_zmod_val (x : ZMod (p ^ r))).symm
  have hP : (∏ j ∈ Ico 1 (p ^ r), if p ∣ j then (1 : ZMod (p ^ r)) else j) = -1 := by
    rw [← hprod]
    dsimp only [s]
    rw [prod_filter]
    simp only [ite_not]
    refine prod_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) ?_
    intro j hj hj'
    have h0 : j = 0 := by
      have hh := mem_range.mp hj
      simp only [mem_Ico] at hj'
      omega
    subst j
    simp
  rw [padicGammaInteger]
  push_cast
  rw [hP, (hp.odd_of_ne_two hp₂).pow.neg_one_pow]
  simp

/-- Periodicity of the integer Gamma product modulo an odd prime power. -/
private theorem padicGammaInteger_period (p r : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (n : ℕ) :
    (padicGammaInteger p (n + p ^ r) : ZMod (p ^ r)) = padicGammaInteger p n := by
  cases r with
  | zero =>
    let : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ r =>
    have hdvd : p ∣ p ^ (r + 1) := dvd_pow_self p (by omega)
    induction n with
    | zero =>
      simpa [padicGammaInteger] using padicGammaInteger_prime_pow p (r + 1) hp hp₂ (by omega)
    | succ n ih =>
      rw [show n.succ + p ^ (r + 1) = (n + p ^ (r + 1)) + 1 by omega,
        padicGammaInteger_succ, padicGammaInteger_succ]
      simp only [Int.cast_mul, Int.cast_neg, ih]
      congr 2
      have hh : p ∣ n + p ^ (r + 1) ↔ p ∣ n := (Nat.dvd_add_iff_left hdvd).symm
      by_cases hn : p ∣ n
      · rw [ite_eq_left (hh.2 hn), ite_eq_left hn]
      · rw [ite_eq_right (not_congr hh |>.2 hn), ite_eq_right hn]
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
        refine ⟨-1, ?_⟩
        push_cast
        ring

/-- Reduce the input of the integer product modulo an odd prime power. -/
private theorem padicGammaInteger_mod (p r : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (n : ℕ) :
    (padicGammaInteger p n : ZMod (p ^ r)) = padicGammaInteger p (n % p ^ r) := by
  have hPeriod (k a : ℕ) : (padicGammaInteger p (a + p ^ r * k) : ZMod (p ^ r)) =
      padicGammaInteger p a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, padicGammaInteger_period p r hp hp₂, ih]
  conv_lhs => rw [← Nat.mod_add_div n (p ^ r)]
  exact hPeriod _ _


/-- Characterize equality modulo a prime power by the p-adic distance. -/
private theorem toZModPow_eq_iff_norm_sub_le (p : ℕ) [Fact p.Prime]
    (r : ℕ) (x y : ℤ_[p]) :
    toZModPow r x = toZModPow r y ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
  rw [norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Higher natural approximations reduce to lower approximations. -/
private theorem padicGamma_appr_mod (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) {r n : ℕ} (h : r ≤ n) :
    x.appr n % p ^ r = x.appr r := by
  have he := ((Nat.modEq_iff_dvd' (appr_mono x h)).2 (dvd_appr_sub_appr x r n h)).symm
  change x.appr n % p ^ r = x.appr r % p ^ r at he
  rw [he, Nat.mod_eq_of_lt (appr_lt x r)]

/-- Compatibility of integer Gamma values on successive approximations for odd primes. -/
private theorem padicGammaInteger_toZModPow_appr_of_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (x : ℤ_[p]) {r n : ℕ} (h : r ≤ n) :
    toZModPow r (padicGammaInteger p (x.appr n) : ℤ_[p]) =
      (padicGammaInteger p (x.appr r) : ZMod (p ^ r)) := by
  rw [map_intCast, padicGammaInteger_mod p r Fact.out hp, padicGamma_appr_mod p x h]

/-- Natural approximations converge to the p-adic integer. -/
private theorem padicGamma_tendsto_appr (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    Tendsto (fun n : ℕ => (x.appr n : ℤ_[p])) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_pow_neg_lt p hε
  refine ⟨r, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have h1 := (norm_le_pow_iff_mem_span_pow _ n).2 (appr_spec n x)
  exact (h1.trans (zpow_le_zpow_right₀
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (neg_le_neg (by exact_mod_cast hn)))).trans_lt hr

/-- Equal residues give equal approximations at the same precision. -/
private theorem padicGamma_appr_eq_of_toZModPow (p : ℕ) [Fact p.Prime] (r : ℕ)
    {x y : ℤ_[p]} (h : toZModPow r x = toZModPow r y) : x.appr r = y.appr r := by
  have hh : (x.appr r : ZMod (p ^ r)) = (y.appr r : ZMod (p ^ r)) := h
  have := congrArg ZMod.val hh
  simpa only [ZMod.val_natCast_of_lt (appr_lt x r), ZMod.val_natCast_of_lt (appr_lt y r)] using this

/-- The integer products along canonical approximations converge to Morita's gamma.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem tendsto_padicGammaInteger_appr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (x : ℤ_[p]) :
    Tendsto (fun n : ℕ => (padicGammaInteger p (x.appr n) : ℤ_[p])) atTop
      (𝓝 (padicGamma p x)) := by
  let g (n : ℕ) : ℤ_[p] := padicGammaInteger p (x.appr n)
  have hc : CauchySeq g := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨r, hr⟩ := exists_pow_neg_lt p hε
    refine ⟨r, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have h : toZModPow r (g n) = toZModPow r (g m) :=
      (padicGammaInteger_toZModPow_appr_of_le p hp x hn).trans
        (padicGammaInteger_toZModPow_appr_of_le p hp x hm).symm
    exact ((toZModPow_eq_iff_norm_sub_le p r _ _).1 h).trans_lt hr
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto g atTop (𝓝 (limUnder atTop g))
  rw [hy.limUnder_eq]
  exact hy

/-- The residue of the limit is already determined by the truncation at that modulus. -/
private theorem toZModPow_padicGamma (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (x : ℤ_[p]) (r : ℕ) :
    toZModPow r (padicGamma p x) = (padicGammaInteger p (x.appr r) : ZMod (p ^ r)) := by
  have hε : 0 < (p : ℝ) ^ (-(r : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_padicGammaInteger_appr p hp x) _ hε
  let k := max N r
  have hk := hN k (le_max_left _ _)
  rw [dist_eq_norm] at hk
  exact ((toZModPow_eq_iff_norm_sub_le p r _ _).2 hk.le).symm.trans
    (padicGammaInteger_toZModPow_appr_of_le p hp x (le_max_right _ _))

/-- For odd primes the p-adic Gamma function preserves congruences. -/
private theorem padicGamma_residue_congr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ)
    {x y : ℤ_[p]} (hxy : toZModPow r x = toZModPow r y) :
    toZModPow r (padicGamma p x) = toZModPow r (padicGamma p y) := by
  rw [toZModPow_padicGamma p hp, toZModPow_padicGamma p hp,
    padicGamma_appr_eq_of_toZModPow p r hxy]


/-- Morita's gamma interpolates the integer signed products.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem padicGamma_natCast (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    padicGamma p (n : ℤ_[p]) = (padicGammaInteger p n : ℤ_[p]) := by
  apply (PadicInt.ext_of_toZModPow).1
  intro r
  rw [toZModPow_padicGamma p hp, map_intCast, padicGammaInteger_mod p r Fact.out hp n]
  have hval (x : ℤ_[p]) : (toZModPow r x).val = x.appr r :=
    ZMod.val_natCast_of_lt (appr_lt x r)
  have hn := hval (n : ℤ_[p])
  rw [map_natCast, ZMod.val_natCast] at hn
  rw [hn]

/-- Morita's gamma is continuous on the p-adic integers.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem continuous_padicGamma (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Continuous (padicGamma p) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨r, hr⟩ := exists_pow_neg_lt p hε
  have hpos : 0 < (p : ℝ) ^ (-(r : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine ⟨_, hpos, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have he := (toZModPow_eq_iff_norm_sub_le p r y x).2 hy.le
  exact ((toZModPow_eq_iff_norm_sub_le p r _ _).1
    (padicGamma_residue_congr p hp r he)).trans_lt hr

/-- A natural number is a p-adic unit exactly when the prime does not divide it. -/
private theorem padicGamma_isUnit_natCast_iff (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsUnit (n : ℤ_[p]) ↔ ¬ p ∣ n := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff,
    (Fact.out : p.Prime).coprime_iff_not_dvd]

/-- A p-adic integer is a unit exactly when its first residue is nonzero. -/
private theorem padicGamma_isUnit_iff_toZModPow (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ toZModPow 1 x ≠ 0 := by
  have hk : RingHom.ker (toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) = Ideal.span {(p : ℤ_[p])} := by
    rw [ker_toZModPow, pow_one]
  rw [← not_iff_not, PadicInt.not_isUnit_iff, not_not, norm_lt_one_iff_dvd,
    ← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker]


/-- Every value of Morita's gamma is a unit.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem isUnit_padicGamma (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (x : ℤ_[p]) :
    IsUnit (padicGamma p x) := by
  have hu (n : ℕ) : IsUnit (padicGammaInteger p n : ℤ_[p]) := by
    simp only [padicGammaInteger, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_prod, Int.cast_ite, Int.cast_natCast]
    refine (isUnit_one.neg.pow n).mul (IsUnit.prod_iff.mpr (fun j _ => ?_))
    split_ifs with hj
    · exact isUnit_one
    · exact (padicGamma_isUnit_natCast_iff p j).2 hj
  apply PadicInt.isUnit_iff.mpr
  have ht := (continuous_norm.tendsto (padicGamma p x)).comp
    (tendsto_padicGammaInteger_appr p hp x)
  have hl : Tendsto (fun n => ‖(padicGammaInteger p (x.appr n) : ℤ_[p])‖) atTop (𝓝 1) := by
    simpa only [PadicInt.isUnit_iff.mp (hu _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  exact tendsto_nhds_unique ht hl

/-- The p-adic gamma functional equation distinguishes units from the maximal ideal.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem padicGamma_add_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (x : ℤ_[p]) :
    (IsUnit x → padicGamma p (x + 1) = -x * padicGamma p x) ∧
      (¬IsUnit x → padicGamma p (x + 1) = -padicGamma p x) := by
  let a (n : ℕ) : ℤ_[p] := x.appr n
  have ha : Tendsto a atTop (𝓝 x) := padicGamma_tendsto_appr p x
  have hG := (continuous_padicGamma p hp).tendsto (x + 1)
  have hP := (continuous_padicGamma p hp).tendsto x
  have h₁ : Tendsto (fun n => padicGamma p (a n + 1)) atTop (𝓝 (padicGamma p (x + 1))) :=
    hG.comp (ha.add tendsto_const_nhds)
  have h₂ : Tendsto (fun n => padicGamma p (a n)) atTop (𝓝 (padicGamma p x)) := hP.comp ha
  have hU : ∀ᶠ n in atTop, IsUnit (a n) ↔ IsUnit x := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ((p : ℝ) ^ (-(1 : ℤ)))
      (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    filter_upwards [eventually_ge_atTop N] with n hn
    have H := hN n hn
    rw [dist_eq_norm] at H
    rw [padicGamma_isUnit_iff_toZModPow p, padicGamma_isUnit_iff_toZModPow p,
      (toZModPow_eq_iff_norm_sub_le p 1 _ _).2 H.le]
  have hrec (n : ℕ) :
      padicGamma p (a n + 1) =
        -(if p ∣ x.appr n then 1 else a n) * padicGamma p (a n) := by
    dsimp only [a]
    rw [← Nat.cast_succ, padicGamma_natCast p hp, padicGamma_natCast p hp, padicGammaInteger_succ]
    push_cast
    rfl
  constructor
  · intro hx
    apply tendsto_nhds_unique h₁ ((ha.neg.mul h₂).congr' ?_)
    filter_upwards [hU] with n hn
    rw [hrec, ite_eq_right ((padicGamma_isUnit_natCast_iff p _).1 (hn.mpr hx))]
  · intro hx
    apply tendsto_nhds_unique h₁ (h₂.neg.congr' ?_)
    filter_upwards [hU] with n hn
    have hdiv : p ∣ x.appr n := by
      by_contra hnd
      exact hx (hn.mp ((padicGamma_isUnit_natCast_iff p _).mpr hnd))
    rw [hrec, ite_eq_left hdiv, neg_one_mul]

/-- Congruent inputs have congruent gamma values at the same modulus.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem padicGamma_congr (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ)
    {x y : ℤ_[p]} (hxy : PadicInt.toZModPow r x = PadicInt.toZModPow r y) :
    PadicInt.toZModPow r (padicGamma p x) = PadicInt.toZModPow r (padicGamma p y) := by
  exact padicGamma_residue_congr p hp r hxy

/-- The continuous interpolation of the integer signed products is unique.
Andrews–Askey–Roy, *Special Functions*, §1.12. -/
theorem eq_padicGamma_of_continuous (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {f : ℤ_[p] → ℤ_[p]} (hf : Continuous f)
    (hinterp : ∀ n : ℕ, 0 < n → f n = (padicGammaInteger p n : ℤ_[p])) :
    f = padicGamma p := by
  funext x
  let a (n : ℕ) := (x - 1).appr n + 1
  have ha : Tendsto (fun n => (a n : ℤ_[p])) atTop (𝓝 x) := by
    simpa only [a, Nat.cast_add, Nat.cast_one, sub_add_cancel] using
      (padicGamma_tendsto_appr p (x - 1)).add (tendsto_const_nhds (x := (1 : ℤ_[p])))
  have he (n : ℕ) : f (a n) = padicGamma p (a n) := by
    rw [hinterp _ (by dsimp only [a]; omega), padicGamma_natCast p hp]
  exact tendsto_nhds_unique ((hf.tendsto x).comp ha)
    (((continuous_padicGamma p hp).tendsto x).comp ha |>.congr'
      (Eventually.of_forall fun n => (he n).symm))


end DLMF.Gamma
