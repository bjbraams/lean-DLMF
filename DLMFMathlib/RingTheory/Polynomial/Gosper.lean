/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Order.Int.LeastGreatest

/-!
# Gosper's polynomial antidifference criterion

Andrews, Askey and Roy, *Special Functions*, §3.10, pp. 163–166.
A rational certificate is represented by numerator and denominator polynomials.
This keeps both shifted denominators and every cancellation explicit.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Dispersion step of Gosper's algorithm: if `a / b` is a reduced rational solution of the
shifted equation `q(x+1) y(x) - r(x) y(x-1) = p(x)` and `q(x)` is coprime to every
nonnegative shift `r(x+j)`, then the denominator `b` is a unit. -/
theorem isUnit_of_gosper_dispersion (p q r a b : K[X]) (hab : IsCoprime a b) (hb : b ≠ 0)
    (hcoprime : ∀ j : ℕ, IsCoprime q (r.comp (X + C (j : K))))
    (h : q.comp (X + 1) * a * b.comp (X - 1) - r * a.comp (X - 1) * b =
      p * b * b.comp (X - 1)) : IsUnit b := by
  by_contra hu
  let L := AlgebraicClosure K
  have hroot (f g : K[X]) (hfg : IsCoprime f g) (w : L) (hf : aeval w f = 0)
      (hg : aeval w g = 0) : False := by
    obtain ⟨s, t, hst⟩ := hfg
    have := congrArg (aeval w) hst
    simp [hf, hg] at this
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero L b
    (fun h0 => hu (isUnit_iff_degree_eq_zero.2 h0))
  have hev (w : L) := congrArg (aeval w) h
  simp only [map_sub, map_mul, aeval_comp, map_add, aeval_X, map_one] at hev
  have hinj : Function.Injective fun j : ℤ => z + (j : L) := fun j k hjk => by
    have h1 : algebraMap K L j = algebraMap K L k := by
      simpa only [map_intCast] using add_left_cancel hjk
    exact_mod_cast (algebraMap K L).injective h1
  have hfin : {j : ℤ | aeval (z + j) b = 0}.Finite :=
    ((b.rootSet_finite L).preimage hinj.injOn).subset fun j hj =>
      (mem_rootSet.2 ⟨hb, hj⟩ : _)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨B', hB'⟩ := hfin.bddBelow
  obtain ⟨M, hM, hMmax⟩ := Int.exists_greatest_of_bdd (P := fun j => aeval (z + j) b = 0)
    ⟨B, fun j hj => hB hj⟩ ⟨0, by simpa using hz⟩
  obtain ⟨m, hm, hmmin⟩ := Int.exists_least_of_bdd (P := fun j => aeval (z + j) b = 0)
    ⟨B', fun j hj => hB' hj⟩ ⟨0, by simpa using hz⟩
  have hm0 : m ≤ 0 := hmmin 0 (by simpa using hz)
  have hM0 : 0 ≤ M := hMmax 0 (by simpa using hz)
  have hq : aeval (z + m + 1) q = 0 := by
    have e := hev (z + m)
    have ha : aeval (z + m) a ≠ 0 := fun ha => hroot a b hab _ ha hm
    have hb1 : aeval (z + m - 1) b ≠ 0 := fun h1 => by
      have := hmmin (m - 1) (by simpa [add_sub_assoc] using h1)
      omega
    rw [hm] at e
    simpa [ha, hb1] using e
  have hr : aeval (z + M + 1) r = 0 := by
    have e := hev (z + M + 1)
    have ha : aeval (z + M + 1 - 1) a ≠ 0 := fun ha =>
      hroot a b hab _ ha (by simpa using hM)
    have hb1 : aeval (z + M + 1) b ≠ 0 := fun h1 => by
      have := hMmax (M + 1) (by simpa [add_assoc] using h1)
      omega
    rw [show z + M + 1 - 1 = z + M by ring, hM] at e
    simp only [add_sub_cancel_right] at ha
    simpa [ha, hb1] using e
  refine hroot q _ (hcoprime (M - m).toNat) (z + m + 1) hq ?_
  have hc : ((M - m).toNat : ℤ) = M - m := Int.toNat_of_nonneg (by omega)
  have : z + m + 1 + (((M - m).toNat : ℕ) : L) = z + M + 1 := by
    rw [← Int.cast_natCast, hc]; push_cast; ring
  simpa [aeval_comp, this] using hr

/-- Gosper's normalized rational antidifference exists precisely when the polynomial
certificate equation is solvable. Andrews–Askey–Roy, *Special Functions*, §3.10,
pp. 163–166. The dispersion condition is imposed for
all nonnegative integer shifts, and the rational identity is cleared of denominators. -/
theorem exists_gosper_rational_iff_polynomial (p q r : K[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hcoprime : ∀ j : ℕ, IsCoprime q (r.comp (X + C (j : K)))) :
    (∃ u v : K[X], v ≠ 0 ∧
      p * q * u * v.comp (X - 1) -
          p.comp (X - 1) * r * u.comp (X - 1) * v =
        p * q * v * v.comp (X - 1)) ↔
      ∃ f : K[X], p = q.comp (X + 1) * f - r * f.comp (X - 1) := by
  have hq1 : (q.comp (X + 1)).comp (X - 1) = q := by
    rw [comp_assoc]; simp
  constructor
  · classical
    rintro ⟨u, v, hv, h⟩
    set Q := q.comp (X + 1)
    have hQ : Q ≠ 0 := fun h0 => hq (by rw [← hq1, h0, zero_comp])
    obtain ⟨d, a, b, ha, hb, hd, hab⟩ : ∃ d a b : K[X], p * u = d * a ∧
        v * Q = d * b ∧ d ≠ 0 ∧ IsCoprime a b := by
      have hB : v * Q ≠ 0 := mul_ne_zero hv hQ
      obtain ⟨a, ha⟩ := gcd_dvd_left (p * u) (v * Q)
      obtain ⟨b, hb⟩ := gcd_dvd_right (p * u) (v * Q)
      have hd := gcd_ne_zero_of_right (a := p * u) hB
      have hab := isCoprime_div_gcd_div_gcd (p := p * u) hB
      nth_rw 1 [ha] at hab
      nth_rw 3 [hb] at hab
      rw [mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ hd] at hab
      exact ⟨_, a, b, ha, hb, hd, hab⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hv hQ (by rw [hb, mul_zero])
    have hred : Q * a * b.comp (X - 1) - r * a.comp (X - 1) * b =
        p * b * b.comp (X - 1) := by
      have hdd : d * d.comp (X - 1) ≠ 0 := by
        refine mul_ne_zero hd fun h0 => hd ?_
        have := congrArg (fun f => f.comp (X + 1)) h0
        simpa [comp_assoc] using this
      refine mul_right_cancel₀ hdd ?_
      have hA' := congrArg (fun f => f.comp (X - 1)) ha
      have hB' := congrArg (fun f => f.comp (X - 1)) hb
      simp only [mul_comp, hq1] at hA' hB'
      linear_combination Q * h + (-Q * b.comp (X - 1) * d.comp (X - 1)) * ha
        + (-Q * p * u) * hB' + (r * b * d) * hA'
        + (r * p.comp (X - 1) * u.comp (X - 1)) * hb
        + (p * b.comp (X - 1) * d.comp (X - 1)) * hb + (p * v * Q) * hB'
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1
      (isUnit_of_gosper_dispersion p q r a b hab hb0 hcoprime hred)
    have hc' : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc.ne_zero, C_1]
    refine ⟨C c⁻¹ * a, ?_⟩
    simp only [C_comp, mul_comp] at hred ⊢
    linear_combination (-(C c⁻¹ ^ 2)) * hred + (C c⁻¹ * (Q * a - r * a.comp (X - 1))
      - p * (1 + C c * C c⁻¹)) * hc'
  · rintro ⟨f, hf⟩
    refine ⟨q.comp (X + 1) * f, p, hp, ?_⟩
    rw [mul_comp, hq1]
    linear_combination (-(p * p.comp (X - 1) * q)) * hf

end Polynomial
