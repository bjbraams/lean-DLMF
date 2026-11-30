/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.NumberTheory.Basic.Characters
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import TauCeti.NumberTheory.DirichletCharacter.LocalFactor
import TauCeti.NumberTheory.DirichletCharacter.OddPrimePower.Quadratic
import TauCeti.NumberTheory.MulChar.Real

/-!
# Dirichlet and quadratic characters (DLMF §§27.8–27.9)

Dirichlet characters, their orthogonality and primitivity (DLMF §27.8), the Legendre and Jacobi
symbols (§27.9), and the finite Fourier coefficients of §27.10.

## Main definitions

* `finiteFourierCoeff`: the finite Fourier coefficients (DLMF 27.10.3).

## Main results

* `IsDirichletCharacterFn.exists_dirichletCharacter`: DLMF's characters are Mathlib's
  `DirichletCharacter ℂ k`.
* `card_dirichletCharacter`, `sum_dirichletCharacter_mul_conj`: the number `φ(k)` of characters
  and orthogonality (DLMF 27.8.6).
* `isPrimitiveByDivisors_iff`, `isPrimitive_of_prime`, `DirichletCharacter.eq_mul_principal`:
  primitivity and the factorization DLMF 27.8.8.
* `real_character_eq_jacobiSym`: the real characters for odd moduli.
* `legendreSym_neg_one`, `legendreSym_two`, `legendreSym_reciprocity`: DLMF 27.9.1–27.9.3, and
  `jacobiSym_neg_one`, `jacobiSym_two`, `jacobiSym_reciprocity` for the Jacobi symbol.

## Implementation notes

DLMF defines a Dirichlet character mod `k` as a function on the positive integers with the
four properties 27.8.1–27.8.4 (`IsDirichletCharacterFn`). Mathlib's
`DirichletCharacter ℂ k` (a multiplicative character of `ZMod k`) is the same object:
`DirichletCharacter.isDirichletCharacterFn` shows that `n ↦ χ n` has the four properties.
Mathlib's `legendreSym p a` and `jacobiSym a P` (`J(a | P)`) are DLMF's `(a|p)` and `(a|P)`.

The odd-modulus classification uses Tau Ceti's `MulChar.isQuadratic_iff_forall_im_eq_zero`,
`DirichletCharacter.prod_changeLevel_localFactor`, and
`MulChar.IsQuadratic.apply_intCast_eq_legendreSym`.
-/

public noncomputable section

open Finset Complex ArithmeticFunction
open scoped ArithmeticFunction.Moebius Real

namespace DLMF.NumberTheory

/-! ### §27.8 Dirichlet characters -/

/-- A function with the properties 27.8.1–27.8.4 only depends on `n mod k` (`n ≥ 1`). -/
private lemma isDirichletCharacterFn_apply_eq_mod_add {k : ℕ} (hk : 0 < k) {f : ℕ → ℂ}
    (hf : IsDirichletCharacterFn k f)
    {a : ℕ} (ha : 0 < a) : f a = f (a % k + k) := by
  have hq : ∀ r, 0 < r → ∀ q, f (r + k * q) = f r := by
    intro r hr q
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, ← add_assoc, hf.2.2.1 _ (by positivity), ih]
  rcases Nat.eq_zero_or_pos (a % k) with h0 | hpos
  · have hdiv : 1 ≤ a / k :=
      (Nat.one_le_div_iff hk).mpr (Nat.le_of_dvd ha (Nat.dvd_of_mod_eq_zero h0))
    have h1 : a = k + k * (a / k - 1) := by
      have := Nat.div_add_mod a k
      rw [h0, add_zero] at this
      calc a = k * (a / k) := this.symm
        _ = k * (1 + (a / k - 1)) := by congr 1; omega
        _ = k + k * (a / k - 1) := by ring
    rw [h0, zero_add]
    conv_lhs => rw [h1]
    rw [hq k hk]
  · have := Nat.mod_add_div a k
    conv_lhs => rw [← this]
    rw [hq _ hpos, hf.2.2.1 _ hpos]

/-- §27.8 after 27.8.4: conversely, every function with the four properties is a Mathlib
Dirichlet character (for `k ≥ 1`). -/
@[dlmf 27.8]
theorem IsDirichletCharacterFn.exists_dirichletCharacter {k : ℕ} (hk : 0 < k) {f : ℕ → ℂ}
    (hf : IsDirichletCharacterFn k f) :
    ∃ χ : DirichletCharacter ℂ k, ∀ n, 0 < n → f n = χ n := by
  have : NeZero k := ⟨hk.ne'⟩
  have hval : ∀ n : ℕ, ((n : ZMod k)).val = n % k := fun n ↦ ZMod.val_natCast k n
  let χ : DirichletCharacter ℂ k :=
    { toFun := fun x ↦ f (x.val + k)
      map_one' := by
        show f ((1 : ZMod k).val + k) = 1
        rw [show (1 : ZMod k) = ((1 : ℕ) : ZMod k) by simp, hval,
          ← isDirichletCharacterFn_apply_eq_mod_add hk hf one_pos, hf.1]
      map_mul' := by
        intro x y
        show f ((x * y).val + k) = f (x.val + k) * f (y.val + k)
        rw [← hf.2.1 _ _ (by omega) (by omega),
            isDirichletCharacterFn_apply_eq_mod_add hk hf (a := (x.val + k) * _)
          (by positivity), ZMod.val_mul]
        congr 2
        rw [Nat.mul_mod (x.val + k), Nat.add_mod_right, Nat.add_mod_right, ← Nat.mul_mod]
      map_nonunit' := by
        intro x hx
        show f (x.val + k) = 0
        apply hf.2.2.2 _ (by omega)
        rw [Nat.gcd_add_self_left]
        intro h
        apply hx
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
        exact h }
  refine ⟨χ, fun n hn ↦ ?_⟩
  show f n = f ((n : ZMod k).val + k)
  rw [hval, ← isDirichletCharacterFn_apply_eq_mod_add hk hf hn]

/-- §27.8 after 27.8.5: `χ(n) ≠ 0` iff `(n, k) = 1`, and then `χ(n)^{φ(k)} = 1`. -/
@[dlmf 27.8]
theorem DirichletCharacter.apply_ne_zero_iff {k : ℕ} (χ : DirichletCharacter ℂ k)
    (n : ℕ) : (χ n ≠ 0 ↔ n.Coprime k) ∧ (n.Coprime k → χ n ^ k.totient = 1) := by
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · by_contra hc
    exact h (MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime]))
  · exact (((ZMod.isUnit_iff_coprime n k).mpr h).map χ).ne_zero
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n k).mpr h
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]

/-- §27.8 after 27.8.5: there are exactly `φ(k)` Dirichlet characters mod `k`. -/
@[dlmf 27.8]
theorem card_dirichletCharacter (k : ℕ) [NeZero k] :
    Nat.card (DirichletCharacter ℂ k) = k.totient := by
  have : NeZero ((Monoid.exponent (ZMod k)ˣ : ℕ) : ℂ) :=
    ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k

/-- The conjugate character (proof of `DirichletCharacter.exists_conj`). -/
private lemma dirichletCharacter_exists_conj {k : ℕ} (χ : DirichletCharacter ℂ k) :
    ∃ ψ : DirichletCharacter ℂ k, ∀ n : ℕ, ψ n = starRingEnd ℂ (χ n) :=
  ⟨star χ, fun n ↦ by rw [MulChar.star_apply]; rfl⟩

/-- §27.8 after 27.8.5: the complex conjugate of a character mod `k` is a character mod `k`. -/
@[dlmf 27.8]
theorem DirichletCharacter.exists_conj {k : ℕ} (χ : DirichletCharacter ℂ k) :
    ∃ ψ : DirichletCharacter ℂ k, ∀ n : ℕ, ψ n = starRingEnd ℂ (χ n) :=
  dirichletCharacter_exists_conj χ

/-- DLMF 27.8.6 (proof). -/
private lemma sum_dirichletCharacter_mul_conj_eq_ite (k : ℕ) [NeZero k] (m n : ℕ)
    (hn : n.Coprime k) :
    ∑ χ : DirichletCharacter ℂ k, χ m * starRingEnd ℂ (χ n) =
      if m ≡ n [MOD k] then (k.totient : ℂ) else 0 := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n k).mpr hn
  have hconj : ∀ χ : DirichletCharacter ℂ k,
      starRingEnd ℂ (χ n) = χ ((u⁻¹ : (ZMod k)ˣ) : ZMod k) := by
    intro χ
    have h1 : starRingEnd ℂ (χ n) = χ⁻¹ n := MulChar.star_apply' χ _
    rw [h1, ← hu, MulChar.inv_apply_eq_inv']
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  simp_rw [hconj, ← map_mul]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  rw [← ZMod.natCast_eq_natCast_iff, ← hu]
  constructor
  · intro h
    have := congrArg (· * (u : ZMod k)) h
    simpa [mul_assoc] using this
  · intro h
    rw [h]; simp

/-- DLMF 27.8.6, orthogonality: for `(n, k) = 1`,
`∑_χ χ(m) χ̄(n) = φ(k)` if `m ≡ n (mod k)` and `0` otherwise. -/
@[dlmf 27.8.E6]
theorem sum_dirichletCharacter_mul_conj (k : ℕ) [NeZero k] (m n : ℕ) (hn : n.Coprime k) :
    ∑ χ : DirichletCharacter ℂ k, χ m * starRingEnd ℂ (χ n) =
      if m ≡ n [MOD k] then (k.totient : ℂ) else 0 :=
  sum_dirichletCharacter_mul_conj_eq_ite k m n hn

/-- `χ(a) = χ₀(a)` for the primitive character `χ₀` and `(a, k) = 1`. -/
private lemma dirichletCharacter_apply_eq_primitiveCharacter {k : ℕ}
    (χ : DirichletCharacter ℂ k) (a : ℕ)
    (ha : a.Coprime k) : χ a = χ.primitiveCharacter a := by
  have := χ.primitiveCharacter_apply_of_isCoprime (a := (a : ℤ))
    (Nat.isCoprime_iff_coprime.mpr ha)
  simpa using this.symm

/-- `χ(a) = 1` when `(a, k) = 1` and `a ≡ 1` modulo the conductor. -/
private lemma dirichletCharacter_apply_eq_one_of_modEq_conductor {k : ℕ}
    (χ : DirichletCharacter ℂ k) (a : ℕ)
    (ha : a.Coprime k) (hmod : a ≡ 1 [MOD χ.conductor]) : χ a = 1 := by
  rw [dirichletCharacter_apply_eq_primitiveCharacter χ a ha]
  have : (a : ZMod χ.conductor) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hmod
  rw [this, map_one]

/-- DLMF primitivity agrees with Mathlib's (proof). -/
private lemma isPrimitiveByDivisors_iff_isPrimitive {k : ℕ} [NeZero k]
    (χ : DirichletCharacter ℂ k) :
    IsPrimitiveByDivisors χ ↔ χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  constructor
  · intro h
    by_contra hne
    have hd := χ.conductor_dvd_level
    have hlt : χ.conductor < k :=
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hd) hne
    obtain ⟨a, ha1, hak, hχa⟩ := h _ hd hlt
    exact hχa (dirichletCharacter_apply_eq_one_of_modEq_conductor χ a hak ha1)
  · intro hc d hd hdk
    by_contra hcon
    push Not at hcon
    have hf : χ.FactorsThrough d := by
      refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr fun x hx ↦ ?_
      rw [MonoidHom.mem_ker] at hx ⊢
      have hval : ((x : ZMod k).val : ZMod d) = 1 := by
        have := congrArg (fun y : (ZMod d)ˣ ↦ (y : ZMod d)) hx
        simp only [ZMod.unitsMap_val, Units.val_one] at this
        rwa [ZMod.cast_eq_val] at this
      have h1 := hcon (x : ZMod k).val (by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]; exact hval)
        (ZMod.val_coe_unit_coprime x)
      rw [ZMod.natCast_zmod_val] at h1
      ext
      rw [MulChar.coe_toUnitHom, h1, Units.val_one]
    have h1 := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hf
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact NeZero.ne k (zero_dvd_iff.mp hd))
    have := Nat.le_of_dvd hd0 h1
    omega

/-- DLMF's primitivity is Mathlib's `DirichletCharacter.IsPrimitive` (conductor = level). -/
@[dlmf 27.8]
theorem isPrimitiveByDivisors_iff {k : ℕ} [NeZero k] (χ : DirichletCharacter ℂ k) :
    IsPrimitiveByDivisors χ ↔ χ.IsPrimitive :=
  isPrimitiveByDivisors_iff_isPrimitive χ

/-- Nonprincipal characters to a prime modulus are primitive (proof). -/
private lemma dirichletCharacter_isPrimitive_of_prime {k : ℕ} (hk : k.Prime)
    (χ : DirichletCharacter ℂ k)
    (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero k := ⟨hk.ne_zero⟩
  rcases (Nat.dvd_prime hk).mp χ.conductor_dvd_level with h | h
  · exact absurd ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h) hχ
  · exact h

/-- §27.8: for prime `k`, every nonprincipal character mod `k` is primitive. -/
@[dlmf 27.8]
theorem isPrimitive_of_prime {k : ℕ} (hk : k.Prime) (χ : DirichletCharacter ℂ k) (hχ : χ ≠ 1) :
    χ.IsPrimitive :=
  dirichletCharacter_isPrimitive_of_prime hk χ hχ

/-- DLMF 27.8.8 (proof), with `χ₀` the primitive character. -/
private lemma isInducedModulus_conductor_and_exists_eq_mul_one {k : ℕ}
    (χ : DirichletCharacter ℂ k) :
    IsInducedModulus χ χ.conductor ∧ ∃ χ₀ : DirichletCharacter ℂ χ.conductor,
      ∀ n : ℕ, χ n = χ₀ n * (1 : DirichletCharacter ℂ k) n := by
  refine ⟨⟨χ.conductor_dvd_level,
      fun a ha hmod ↦ dirichletCharacter_apply_eq_one_of_modEq_conductor χ a ha hmod⟩,
    χ.primitiveCharacter, fun n ↦ ?_⟩
  · rw [principalCharacter_apply]
    split_ifs with h
    · rw [mul_one, dirichletCharacter_apply_eq_primitiveCharacter χ n h]
    · rw [mul_zero]
      exact MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

/-- DLMF 27.8.8: every character is `χ = χ₀ χ₁` with `χ₀` a character mod an induced modulus
`d` (here the conductor) and `χ₁` the principal character mod `k`. -/
@[dlmf 27.8.E8]
theorem DirichletCharacter.eq_mul_principal {k : ℕ} (χ : DirichletCharacter ℂ k) :
    IsInducedModulus χ χ.conductor ∧ ∃ χ₀ : DirichletCharacter ℂ χ.conductor,
      ∀ n : ℕ, χ n = χ₀ n * (1 : DirichletCharacter ℂ k) n :=
  isInducedModulus_conductor_and_exists_eq_mul_one χ

/-- Multiplicativity of the Jacobi symbol over a finite product of nonzero moduli. -/
private lemma jacobiSym_prod_right (n : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    jacobiSym n (∏ p ∈ s, p) = ∏ p ∈ s, jacobiSym n p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp0 := hs p (Finset.mem_insert_self _ _)
    have hs0 (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right' n hp0
      (Finset.prod_ne_zero_iff.mpr hs0), ih hs0]

/-- §27.8 after 27.8.8: for odd `k`, the real characters mod `k` are the principal character
and the quadratic characters `n ↦ (n|P) χ₁(n)`, `P ∣ k` (§27.9). -/
@[dlmf 27.8]
theorem real_character_eq_jacobiSym {k : ℕ} [NeZero k] (hk : Odd k)
    (χ : DirichletCharacter ℂ k) (hχ : ∀ n : ℕ, (χ n).im = 0) :
    ∃ P : ℕ, P ∣ k ∧ ∀ n : ℕ, χ n = (jacobiSym n P : ℂ) * (1 : DirichletCharacter ℂ k) n := by
  classical
  -- TauCeti identifies real characters with quadratic characters and classifies the
  -- quadratic factors at odd prime powers.
  have hquad : χ.IsQuadratic := MulChar.isQuadratic_iff_forall_im_eq_zero.mpr fun a => by
    rw [RCLike.im_eq_complex_im, ← ZMod.natCast_zmod_val a]
    exact hχ a.val
  let selected := k.primeFactors.filter fun p => DirichletCharacter.localFactor p χ ≠ 1
  have hsub : selected ⊆ k.primeFactors := Finset.filter_subset _ _
  refine ⟨∏ p ∈ selected, p,
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans k.prod_primeFactors_dvd, ?_⟩
  intro n
  by_cases hn : n.Coprime k
  · have hcop : IsCoprime (n : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    let u := ZMod.unitOfIsCoprime (n : ℤ) hcop
    have hu : ((u : (ZMod k)ˣ) : ZMod k) = (n : ZMod k) := by
      simpa only [u, Int.cast_natCast] using ZMod.coe_unitOfIsCoprime (n : ℤ) hcop
    have heval (ψ : DirichletCharacter ℂ k) :
        ψ u = (MulChar.mulEquivToUnitHom ψ u : ℂ) := by simp
    have hprod := congrArg (fun ψ : DirichletCharacter ℂ k =>
        (MulChar.mulEquivToUnitHom ψ u : ℂ)) (DirichletCharacter.prod_changeLevel_localFactor χ)
    simp only [map_prod, MonoidHom.finsetProd_apply, Units.coe_prod] at hprod
    simp_rw [← heval, hu] at hprod
    rw [← hprod, MulChar.one_apply ((ZMod.isUnit_iff_coprime n k).mpr hn), mul_one,
      jacobiSym_prod_right _ _ (fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).ne_zero),
      Int.cast_prod]
    dsimp only [selected]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hpOdd : p ≠ 2 := fun h => hk.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have : Fact p.Prime := ⟨hpPrime⟩
    by_cases hlocal : DirichletCharacter.localFactor p χ = 1
    · rw [ite_eq_right (not_not_intro hlocal), hlocal, DirichletCharacter.changeLevel_one]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n k).mpr hn)
    · rw [ite_eq_left hlocal, ← jacobiSym.legendreSym.to_jacobiSym]
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (DirichletCharacter.localFactor p χ) (Nat.ordProj_dvd k p) hcop
      rw [Int.cast_natCast, Int.cast_natCast] at h
      rw [h]
      have hs := (hquad.localFactor p).apply_intCast_eq_legendreSym hpOdd hlocal (n : ℤ)
      simpa only [Int.cast_natCast] using hs
  · have hnu := (ZMod.isUnit_iff_coprime n k).not.mpr hn
    rw [χ.map_nonunit hnu, MulChar.map_nonunit _ hnu, mul_zero]

/-! ### §27.9 Quadratic characters -/

/-- §27.9: the Legendre symbol `(n|p)` for an odd prime `p` is `0` if `p ∣ n`, `1` if
`x² ≡ n (mod p)` is solvable and `p ∤ n`, `-1` otherwise (Mathlib's `legendreSym`). -/
@[dlmf 27.9]
theorem legendreSym_cases (p : ℕ) [Fact p.Prime] (n : ℤ) :
    ((n : ZMod p) = 0 → legendreSym p n = 0) ∧
      ((n : ZMod p) ≠ 0 → (legendreSym p n = 1 ↔ IsSquare (n : ZMod p))) ∧
      (legendreSym p n = -1 ↔ ¬ IsSquare (n : ZMod p)) :=
  ⟨fun h ↦ (legendreSym.eq_zero_iff p n).mpr h, fun h ↦ legendreSym.eq_one_iff p h,
    legendreSym.eq_neg_one_iff p⟩

/-- §27.9: `(n|p)` is a Dirichlet character mod `p`. -/
@[dlmf 27.9]
theorem isDirichletCharacterFn_legendreSym (p : ℕ) [Fact p.Prime] :
    IsDirichletCharacterFn p fun n ↦ (legendreSym p n : ℂ) := by
  refine ⟨by simp [legendreSym.at_one], fun m n _ _ ↦ ?_, fun n _ ↦ ?_, fun n _ hn ↦ ?_⟩
  · push_cast; rw [legendreSym.mul]; push_cast; ring
  · show (legendreSym p ((n + p : ℕ) : ℤ) : ℂ) = legendreSym p (n : ℤ)
    rw [legendreSym.mod p ((n + p : ℕ) : ℤ), legendreSym.mod p (n : ℤ)]
    push_cast
    rw [Int.add_emod_right]
  · have hp : p ∣ n := by
      have := Nat.gcd_dvd_right n p
      rcases (Nat.dvd_prime Fact.out).mp this with h | h
      · exact absurd h hn
      · exact h ▸ Nat.gcd_dvd_left n p
    have : ((n : ℤ) : ZMod p) = 0 := by
      push_cast; exact (ZMod.natCast_eq_zero_iff n p).mpr hp
    simp [(legendreSym.eq_zero_iff p n).mpr this]

/-- DLMF 27.9.1: `(-1|p) = (-1)^{(p-1)/2}` for an odd prime `p`. -/
@[dlmf 27.9.E1]
theorem legendreSym_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1) ^ ((p - 1) / 2) := by
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow
    ((Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp)]
  have := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp
  congr 1
  omega

/-- `(-1)^{(P²-1)/8} = χ₈(P)` for odd `P`. -/
private lemma neg_one_pow_sq_sub_one_div_eight_eq_χ₈ {P : ℕ} (hP : P % 2 = 1) :
    ((-1 : ℤ) ^ ((P ^ 2 - 1) / 8)) = ZMod.χ₈ P := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight, neg_one_pow_eq_pow_mod_two, ← Nat.mod_mul_right_div_self]
  have hx : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : (P ^ 2 - 1) % (8 * 2) = ((P % 16) ^ 2 % 16 + 15) % 16 := by
    rw [← Nat.pow_mod]; omega
  rw [h3, show P % 2 = P % 16 % 2 by omega, show P % 8 = P % 16 % 8 by omega]
  have hr : P % 16 < 16 := Nat.mod_lt _ (by norm_num)
  have hr2 : P % 16 % 2 = 1 := by omega
  generalize P % 16 = r at hr hr2 ⊢
  interval_cases r <;> simp_all

/-- DLMF 27.9.2: `(2|p) = (-1)^{(p²-1)/8}` for an odd prime `p`. -/
@[dlmf 27.9.E2]
theorem legendreSym_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8) := by
  rw [legendreSym.at_two hp, neg_one_pow_sq_sub_one_div_eight_eq_χ₈
    ((Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp)]

/-- DLMF 27.9.3, the quadratic reciprocity law: `(p|q)(q|p) = (-1)^{(p-1)(q-1)/4}` for distinct
odd primes `p, q`. -/
@[dlmf 27.9.E3]
theorem legendreSym_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2)
    (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) * (q - 1) / 4) := by
  rw [legendreSym.quadratic_reciprocity hp hq hpq]
  obtain ⟨a, rfl⟩ := (Nat.Prime.eq_two_or_odd' (Fact.out : p.Prime)).resolve_left hp
  obtain ⟨b, rfl⟩ := (Nat.Prime.eq_two_or_odd' (Fact.out : q.Prime)).resolve_left hq
  congr 1
  rw [show 2 * a + 1 - 1 = 2 * a by omega, show 2 * b + 1 - 1 = 2 * b by omega,
    show 2 * a * (2 * b) = 4 * (a * b) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1 <;> omega

/-- §27.9: the Jacobi symbol `(n|P)` for odd `P = ∏ p_r^{a_r}` is `∏ (n|p_r)^{a_r}`, with
`(n|1) = 1` (Mathlib's `jacobiSym`): it is `1` at `P = 1`, the Legendre symbol at primes, and
multiplicative in `P`. -/
@[dlmf 27.9]
theorem jacobiSym_cases (n : ℤ) :
    jacobiSym n 1 = 1 ∧ (∀ p : ℕ, (hp : p.Prime) → jacobiSym n p = @legendreSym p ⟨hp⟩ n) ∧
      ∀ P Q : ℕ, P ≠ 0 → Q ≠ 0 → jacobiSym n (P * Q) = jacobiSym n P * jacobiSym n Q :=
  ⟨jacobiSym.one_right n, fun p hp ↦ (@jacobiSym.legendreSym.to_jacobiSym p ⟨hp⟩ n).symm,
    fun _ _ hP hQ ↦ jacobiSym.mul_right' n hP hQ⟩

/-- §27.9: for odd `P`, `(n|P)` is a Dirichlet character mod `P`. -/
@[dlmf 27.9]
theorem isDirichletCharacterFn_jacobiSym {P : ℕ} (hP : Odd P) :
    IsDirichletCharacterFn P fun n ↦ (jacobiSym n P : ℂ) := by
  have hP0 : P ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hP)
  have : NeZero P := ⟨hP0⟩
  refine ⟨by simp [jacobiSym.one_left], fun m n _ _ ↦ ?_, fun n _ ↦ ?_, fun n _ hn ↦ ?_⟩
  · push_cast; rw [jacobiSym.mul_left]; push_cast; ring
  · show (jacobiSym ((n + P : ℕ) : ℤ) P : ℂ) = (jacobiSym (n : ℤ) P : ℂ)
    rw [jacobiSym.mod_left' (a₁ := ((n + P : ℕ) : ℤ)) (a₂ := (n : ℤ))
      (by push_cast; exact Int.add_emod_right _ _)]
  · have : jacobiSym n P = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      rw [Int.gcd_natCast_natCast]; exact hn)
    simp [this]

/-- §27.9: 27.9.1 holds for the Jacobi symbol, `(-1|P) = (-1)^{(P-1)/2}`, `P` odd. -/
@[dlmf 27.9.E1]
theorem jacobiSym_neg_one {P : ℕ} (hP : Odd P) : jacobiSym (-1) P = (-1) ^ ((P - 1) / 2) := by
  rw [jacobiSym.at_neg_one hP, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hP)]
  congr 1
  have := Nat.odd_iff.mp hP
  omega

/-- §27.9: 27.9.2 holds for the Jacobi symbol, `(2|P) = (-1)^{(P²-1)/8}`, `P` odd. -/
@[dlmf 27.9.E2]
theorem jacobiSym_two {P : ℕ} (hP : Odd P) : jacobiSym 2 P = (-1) ^ ((P ^ 2 - 1) / 8) := by
  rw [jacobiSym.at_two hP, neg_one_pow_sq_sub_one_div_eight_eq_χ₈ (Nat.odd_iff.mp hP)]

/-- §27.9: 27.9.3 holds for relatively prime odd `P, Q`:
`(P|Q)(Q|P) = (-1)^{(P-1)(Q-1)/4}`. -/
@[dlmf 27.9.E3]
theorem jacobiSym_reciprocity {P Q : ℕ} (hP : Odd P) (hQ : Odd Q) (hPQ : P.Coprime Q) :
    jacobiSym P Q * jacobiSym Q P = (-1) ^ ((P - 1) * (Q - 1) / 4) := by
  rw [jacobiSym.quadratic_reciprocity hP hQ, mul_assoc, ← sq,
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hPQ.symm), mul_one]
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨b, rfl⟩ := hQ
  congr 1
  rw [show 2 * a + 1 - 1 = 2 * a by omega, show 2 * b + 1 - 1 = 2 * b by omega,
    show 2 * a * (2 * b) = 4 * (a * b) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1 <;> omega

/-! ### §27.10 Periodic number-theoretic functions -/

/-- DLMF 27.10.3: the finite Fourier coefficients `g(m) = k⁻¹ ∑_{n=1}^k f(n) e^{-2πimn/k}`. -/
@[expose,
  dlmf 27.10.E3]
def finiteFourierCoeff (k : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  (k : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 k, f n * Complex.exp (-(2 * π * I * m * n / k))

end DLMF.NumberTheory
