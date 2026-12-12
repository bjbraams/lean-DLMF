/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.InceSpecReduction
public import Mathlib.Algebra.Polynomial.Roots
import DLMF.Mathieu.Basic.InceParity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ince polynomials: zero counts and Sturm comparison (DLMF §28.31(ii))

* The number of zeros in `[0, π)` of a nontrivial cosine (sine) Ince polynomial solution of
  degree `p` is at most `p` (polynomial in `e^{iz}`) and has the parity of `p` (reflection
  `x ↦ π - x`); for sine polynomials it is at least `1`.
* **Sturm comparison** on `[0, ½π]` with Dirichlet/Neumann ends (weighted Wronskian,
  weight `e^{-ξ cos 2x / 2}`): for real `η₁ < η₂` the second solution has more zeros.
* `inceC_spec_of_eigen`, `inceS_spec_of_eigen`: the specifications from the existence of
  `|K|` distinct real eigenvalues.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.Mathieu
/-! ### Bound on the number of zeros -/

/-- `cos(k z) = (w^k + w^{p-k} / w^p) / 2` with `w = e^{iz}`, in polynomial form. -/
theorem cos_natCast_mul_eq_pow {p k : ℕ} (hk : k ≤ p) (z : ℂ) :
    Complex.exp (z * I) ^ p * Complex.cos (k * z) =
      (Complex.exp (z * I) ^ (p + k) + Complex.exp (z * I) ^ (p - k)) / 2 := by
  have hw : Complex.exp (z * I) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (k * z * I) = Complex.exp (z * I) ^ k := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h2 : Complex.exp (-(k * z) * I) = (Complex.exp (z * I) ^ k)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
  rw [Complex.cos, h1, h2, pow_add, pow_sub₀ _ hw hk]
  field_simp

/-- `sin(k z)` in polynomial form in `w = e^{iz}`. -/
theorem sin_natCast_mul_eq_pow {p k : ℕ} (hk : k ≤ p) (z : ℂ) :
    Complex.exp (z * I) ^ p * Complex.sin (k * z) =
      (Complex.exp (z * I) ^ (p + k) - Complex.exp (z * I) ^ (p - k)) / (2 * I) := by
  have hw : Complex.exp (z * I) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (k * z * I) = Complex.exp (z * I) ^ k := by
    rw [← Complex.exp_nat_mul]; ring_nf
  have h2 : Complex.exp (-(k * z) * I) = (Complex.exp (z * I) ^ k)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
  rw [Complex.sin, h1, h2, pow_add, pow_sub₀ _ hw hk]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

open Polynomial in
/-- A cosine Ince polynomial of degree `p` is `w^{-p} P(w)`, `w = e^{iz}`, for a polynomial `P`
of degree at most `2p`. -/
theorem IsInceCosPoly.exists_poly {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * p ∧
      ∀ z, P.eval (Complex.exp (z * I)) = Complex.exp (z * I) ^ p * f z := by
  obtain ⟨A, hA⟩ := hf
  have hk : ∀ k ∈ inceFrequencies p, k ≤ p := fun k hk => (mem_inceFrequencies.mp hk).1
  refine ⟨∑ k ∈ inceFrequencies p, C ((A k : ℂ) / 2) * (X ^ (p + k) + X ^ (p - k)), ?_,
    fun z => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk' => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_) <;>
      refine (natDegree_X_pow_le _).trans ?_ <;> have := hk k hk' <;> omega
  · rw [hA, Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [mul_left_comm, cos_natCast_mul_eq_pow (hk k hk')]
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X]
    ring

open Polynomial in
/-- A sine Ince polynomial of degree `p` is `w^{-p} P(w)`, `w = e^{iz}`, for a polynomial `P`
of degree at most `2p`. -/
theorem IsInceSinPoly.exists_poly {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * p ∧
      ∀ z, P.eval (Complex.exp (z * I)) = Complex.exp (z * I) ^ p * f z := by
  obtain ⟨B, hB⟩ := hf
  have hk : ∀ k ∈ inceFrequencies p, k ≤ p := fun k hk => (mem_inceFrequencies.mp hk).1
  refine ⟨∑ k ∈ inceFrequencies p, C ((B k : ℂ) / (2 * I)) * (X ^ (p + k) - X ^ (p - k)), ?_,
    fun z => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk' => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
      refine (natDegree_X_pow_le _).trans ?_ <;> have := hk k hk' <;> omega
  · rw [hB, Finset.mul_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [mul_left_comm, sin_natCast_mul_eq_pow (hk k hk')]
    simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X]
    ring

/-- `x ↦ e^{ix}` is injective on `[0, 2π)`. -/
theorem injOn_exp_mul_I : InjOn (fun x : ℝ => Complex.exp (x * I)) (Ico 0 (2 * Real.pi)) := by
  intro x hx y hy h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h1 : (x : ℂ) = y + n * (2 * Real.pi) := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-I) * hn + (↑x - ↑y - ↑n * (2 * ↑Real.pi)) * hI
  have h2 : x = y + n * (2 * Real.pi) := by exact_mod_cast h1
  have hπ := Real.pi_pos
  have h3 : -1 < (n : ℝ) := by
    by_contra h'
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have h4 : (n : ℝ) < 1 := by
    by_contra h'
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hn0 : n = 0 := by
    have : -1 < n := by exact_mod_cast h3
    have : n < 1 := by exact_mod_cast h4
    omega
  rw [h2, hn0]; simp

open Polynomial in
/-- A function of the form `w^{-p} P(w)`, `w = e^{iz}`, `P ≠ 0` of degree at most `2p`, has
finitely many zeros in `[0, 2π)`, at most `2p`. -/
theorem zeros_Ico_two_pi_le {f : ℂ → ℂ} {p : ℕ} {P : ℂ[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ 2 * p)
    (heval : ∀ z, P.eval (Complex.exp (z * I)) = Complex.exp (z * I) ^ p * f z) :
    {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0}.Finite ∧
      {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0}.ncard ≤ 2 * p := by
  classical
  have hmaps : ∀ x ∈ {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0},
      (fun x : ℝ => Complex.exp (x * I)) x ∈ (P.roots.toFinset : Set ℂ) := fun x hx => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, heval, hx.2,
      mul_zero]
  have hinj : InjOn (fun x : ℝ => Complex.exp (x * I))
      {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0} := injOn_exp_mul_I.mono fun x hx => hx.1
  refine ⟨Finite.of_finite_image ((P.roots.toFinset.finite_toSet).subset
    (image_subset_iff.mpr hmaps)) hinj, ?_⟩
  calc _ ≤ (P.roots.toFinset : Set ℂ).ncard := ncard_le_ncard_of_injOn _ hmaps hinj
    _ = P.roots.toFinset.card := ncard_coe_finset _
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 2 * p := hdeg

/-- Half count: if the zeros of `f` are invariant under translation by `π` and those in
`[0, 2π)` are finitely many, at most `2p`, then those in `[0, π)` are at most `p`. -/
theorem zerosIco_le_of_add_pi {f : ℂ → ℂ} {p : ℕ}
    (hπ : ∀ x : ℝ, f (x + Real.pi) = 0 ↔ f x = 0)
    (hfin : {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0}.Finite)
    (hle : {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0}.ncard ≤ 2 * p) :
    {x : ℝ | x ∈ Ico 0 Real.pi ∧ f x = 0}.Finite ∧ zerosIco f ≤ p := by
  set S := {x : ℝ | x ∈ Ico 0 Real.pi ∧ f x = 0}
  set T := {x : ℝ | x ∈ Ico 0 (2 * Real.pi) ∧ f x = 0}
  have hp := Real.pi_pos
  have hST : S ⊆ T := fun x hx => ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, hx.2⟩
  have hS'T : (· + Real.pi) '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, by
      simp only [Complex.ofReal_add]; exact (hπ x).mpr hx.2⟩
  have hSf : S.Finite := hfin.subset hST
  have hdis : Disjoint S ((· + Real.pi) '' S) := by
    rw [disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    linarith [hx.1.2, hy.1.1]
  have hS' : ((· + Real.pi) '' S).ncard = S.ncard :=
    ncard_image_of_injective _ (add_left_injective _)
  refine ⟨hSf, ?_⟩
  have h2 := ncard_le_ncard (union_subset hST hS'T) hfin
  rw [ncard_union_eq hdis hSf (hSf.image _), hS'] at h2
  rw [zerosIco_def]
  exact (by omega : S.ncard ≤ p)

/-- `cos(kπ) = (-1)^k` and `sin(kπ) = 0` over `ℂ`. -/
theorem cos_sin_natCast_mul_pi'' (k : ℕ) :
    Complex.cos (k * Real.pi) = (-1) ^ k ∧ Complex.sin (k * Real.pi) = 0 := by
  constructor
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
  · rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, Real.sin_nat_mul_pi]; simp

/-- `(-1)^k = (-1)^p` for `k ≡ p (mod 2)`. -/
theorem neg_one_pow_eq_of_mod_two' {k p : ℕ} (h : k % 2 = p % 2) :
    (-1 : ℂ) ^ k = (-1) ^ p := by
  rw [neg_one_pow_eq_pow_mod_two (n := k), neg_one_pow_eq_pow_mod_two (n := p), h]

/-- A cosine Ince polynomial satisfies `f(z + π) = (-1)^p f(z)`. -/
theorem IsInceCosPoly.add_pi' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (z : ℂ) :
    f (z + Real.pi) = (-1) ^ p * f z := by
  obtain ⟨A, hA⟩ := hf
  rw [hA, hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi'' k
  rw [mul_add, Complex.cos_add, hc, hs,
    neg_one_pow_eq_of_mod_two' (Finset.mem_filter.mp hk).2]; ring

/-- A sine Ince polynomial satisfies `f(z + π) = (-1)^p f(z)`. -/
theorem IsInceSinPoly.add_pi' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (z : ℂ) :
    f (z + Real.pi) = (-1) ^ p * f z := by
  obtain ⟨B, hB⟩ := hf
  rw [hB, hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hc, hs⟩ := cos_sin_natCast_mul_pi'' k
  rw [mul_add, Complex.sin_add, hc, hs,
    neg_one_pow_eq_of_mod_two' (Finset.mem_filter.mp hk).2]; ring

/-- Zeros invariant under translation by `π`, from `f(z + π) = (-1)^p f(z)`. -/
theorem add_pi_eq_zero_iff {f : ℂ → ℂ} {p : ℕ} (h : ∀ z, f (z + Real.pi) = (-1) ^ p * f z)
    (x : ℝ) : f (x + Real.pi) = 0 ↔ f x = 0 := by
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]

/-- A polynomial in `e^{iz}` representing a nontrivial function is nonzero. -/
theorem poly_ne_zero_of_eval {f : ℂ → ℂ} {p : ℕ} {P : Polynomial ℂ}
    (heval : ∀ z, P.eval (Complex.exp (z * I)) = Complex.exp (z * I) ^ p * f z)
    (hne : ∃ z, f z ≠ 0) : P ≠ 0 := by
  rintro rfl
  obtain ⟨z, hz⟩ := hne
  have h := heval z
  rw [Polynomial.eval_zero] at h
  exact hz ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _)))

/-- **Zero bound (cosine case).** A nontrivial cosine Ince polynomial of degree `p` has finitely
many zeros in `[0, π)`, at most `p`. -/
theorem IsInceCosPoly.zerosIco_le {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f)
    (hne : ∃ z, f z ≠ 0) :
    {x : ℝ | x ∈ Ico 0 Real.pi ∧ f x = 0}.Finite ∧ zerosIco f ≤ p := by
  obtain ⟨P, hdeg, heval⟩ := hf.exists_poly
  obtain ⟨h1, h2⟩ := zeros_Ico_two_pi_le (poly_ne_zero_of_eval heval hne) hdeg heval
  exact zerosIco_le_of_add_pi (add_pi_eq_zero_iff hf.add_pi') h1 h2

/-- **Zero bound (sine case).** A nontrivial sine Ince polynomial of degree `p` has finitely
many zeros in `[0, π)`, at most `p`. -/
theorem IsInceSinPoly.zerosIco_le {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f)
    (hne : ∃ z, f z ≠ 0) :
    {x : ℝ | x ∈ Ico 0 Real.pi ∧ f x = 0}.Finite ∧ zerosIco f ≤ p := by
  obtain ⟨P, hdeg, heval⟩ := hf.exists_poly
  obtain ⟨h1, h2⟩ := zeros_Ico_two_pi_le (poly_ne_zero_of_eval heval hne) hdeg heval
  exact zerosIco_le_of_add_pi (add_pi_eq_zero_iff hf.add_pi') h1 h2

/-- If the zeros are symmetric about `π/2` and finite in `(0,π/2)`, their count on `[0,π)` doubles
the interior count and adds any zeros at `0` and `π/2` once each. -/
theorem ncard_zeros_Ico_eq' {u : ℝ → ℂ} (hsym : ∀ x, u (Real.pi - x) = 0 ↔ u x = 0)
    (hL : {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}.Finite) :
    {x | x ∈ Ico 0 Real.pi ∧ u x = 0}.ncard =
      2 * {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}.ncard + (if u 0 = 0 then 1 else 0) +
        (if u (Real.pi / 2) = 0 then 1 else 0) := by
  set L := {x | x ∈ Ioo 0 (Real.pi / 2) ∧ u x = 0}
  set R := (fun x => Real.pi - x) '' L
  set E₀ := {x : ℝ | x = 0 ∧ u x = 0}
  set E₁ := {x : ℝ | x = Real.pi / 2 ∧ u x = 0}
  have hπ := Real.pi_pos
  have hS : {x | x ∈ Ico 0 Real.pi ∧ u x = 0} = (L ∪ R) ∪ (E₀ ∪ E₁) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ico, mem_Ioo, L, R, E₀, E₁, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inr (Or.inl ⟨h.symm, h3⟩)
      rcases lt_trichotomy x (Real.pi / 2) with h' | h' | h'
      · exact Or.inl (Or.inl ⟨⟨h, h'⟩, h3⟩)
      · exact Or.inr (Or.inr ⟨h', h3⟩)
      · refine Or.inl (Or.inr ⟨Real.pi - x, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩)
        exact (hsym x).mpr h3
    · rintro ((⟨⟨h1, h2⟩, h3⟩ | ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩) | (⟨rfl, h3⟩ | ⟨rfl, h3⟩))
      · exact ⟨⟨h1.le, by linarith⟩, h3⟩
      · exact ⟨⟨by linarith, by linarith⟩, (hsym y).mpr h3⟩
      · exact ⟨⟨le_rfl, hπ⟩, h3⟩
      · exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hR : R.ncard = L.ncard :=
    ncard_image_of_injective _ (fun a b h => by simpa using h)
  have hE₀ : E₀.ncard = if u 0 = 0 then 1 else 0 := by
    split_ifs with h
    · rw [show E₀ = {0} from ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩,
        ncard_singleton]
    · rw [show E₀ = ∅ from ext fun x => ⟨fun hx => h (hx.1 ▸ hx.2), fun hx => hx.elim⟩,
        ncard_empty]
  have hE₁ : E₁.ncard = if u (Real.pi / 2) = 0 then 1 else 0 := by
    split_ifs with h
    · rw [show E₁ = {Real.pi / 2} from ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, hx ▸ h⟩⟩,
        ncard_singleton]
    · rw [show E₁ = ∅ from ext fun x => ⟨fun hx => h (hx.1 ▸ hx.2), fun hx => hx.elim⟩,
        ncard_empty]
  have hE₀f : E₀.Finite := (finite_singleton 0).subset fun x hx => hx.1
  have hE₁f : E₁.Finite := (finite_singleton (Real.pi / 2)).subset fun x hx => hx.1
  have hdLR : Disjoint L R := by
    rw [disjoint_left]
    rintro x ⟨⟨_, h2⟩, _⟩ ⟨y, ⟨⟨_, h4⟩, _⟩, rfl⟩
    linarith
  have hdE : Disjoint E₀ E₁ := by
    rw [disjoint_left]
    rintro x ⟨rfl, _⟩ ⟨h, _⟩
    linarith
  have hdLRE : Disjoint (L ∪ R) (E₀ ∪ E₁) := by
    rw [disjoint_left]
    rintro x (⟨⟨h1, h2⟩, _⟩ | ⟨y, ⟨⟨_, h4⟩, _⟩, rfl⟩) (⟨h5, _⟩ | ⟨h5, _⟩) <;>
      beta_reduce at * <;> linarith
  rw [hS, ncard_union_eq hdLRE (hL.union (hL.image _)) (hE₀f.union hE₁f),
    ncard_union_eq hdLR hL (hL.image _), ncard_union_eq hdE hE₀f hE₁f, hR, hE₀, hE₁]
  ring


/-- The derivative of a function symmetric about `½π` vanishes at `½π`. -/
theorem deriv_pi_div_two_eq_zero {g : ℂ → ℂ} (hg : ∀ z, g (Real.pi - z) = g z) :
    deriv g (Real.pi / 2) = 0 := by
  have h := deriv_comp_const_sub (f := g) (a := (Real.pi : ℂ)) (x := Real.pi / 2)
  rw [show (fun x => g (Real.pi - x)) = g from funext hg,
    show (Real.pi : ℂ) - Real.pi / 2 = Real.pi / 2 by ring] at h
  linear_combination h / 2

/-- A cosine Ince polynomial satisfies `f(π - z) = (-1)^p f(z)`. -/
theorem IsInceCosPoly.pi_sub'' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (z : ℂ) :
    f (Real.pi - z) = (-1) ^ p * f z := by
  rw [sub_eq_neg_add, hf.add_pi', hf.neg_eq]

/-- A sine Ince polynomial satisfies `f(π - z) = -(-1)^p f(z)`. -/
theorem IsInceSinPoly.pi_sub'' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (z : ℂ) :
    f (Real.pi - z) = -(-1) ^ p * f z := by
  rw [sub_eq_neg_add, hf.add_pi', hf.neg_eq]; ring

/-- Value at `½π` of a solution with `f(π - z) = s f(z)`: it vanishes iff `s = -1`. -/
theorem IsInceSolution.apply_pi_div_two_eq_zero_iff {ξ η p : ℂ} {f : ℂ → ℂ}
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) {s : ℂ} (hs1 : s = 1 ∨ s = -1)
    (hsym : ∀ z, f (Real.pi - z) = s * f z) : f (Real.pi / 2) = 0 ↔ s = -1 := by
  have hmid : f (Real.pi / 2) = s * f (Real.pi / 2) := by
    have := hsym (Real.pi / 2)
    rwa [show (Real.pi : ℂ) - Real.pi / 2 = Real.pi / 2 by ring] at this
  rcases hs1 with rfl | rfl
  · simp only [show (1 : ℂ) ≠ -1 by norm_num, iff_false]
    intro h0
    refine hs.deriv_ne_zero hne h0 (deriv_pi_div_two_eq_zero fun z => ?_)
    rw [hsym, one_mul]
  · simp only [iff_true]
    linear_combination hmid / 2

/-- `(-1)^p` is `1` or `-1`, according to the parity of `p`. -/
theorem neg_one_pow_cases (p : ℕ) :
    ((-1 : ℂ) ^ p = 1 ∧ p % 2 = 0) ∨ ((-1 : ℂ) ^ p = -1 ∧ p % 2 = 1) := by
  rcases Nat.even_or_odd p with h | h
  · exact Or.inl ⟨h.neg_one_pow, Nat.even_iff.mp h⟩
  · exact Or.inr ⟨h.neg_one_pow, Nat.odd_iff.mp h⟩

/-- **Admissible zero count (cosine case).** The number of zeros in `[0, π)` of a nontrivial
cosine Ince polynomial solution of degree `p` is at most `p` and has the parity of `p`. -/
theorem IsInceCosPoly.zerosIco_mem {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ} (hc : IsInceCosPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) : zerosIco f ∈ inceFrequencies p := by
  obtain ⟨hfin, hle⟩ := hc.zerosIco_le hne
  have hL : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite :=
    hfin.subset fun x hx => ⟨⟨hx.1.1.le, by linarith [hx.1.2, Real.pi_pos]⟩, hx.2⟩
  have hsym : ∀ x : ℝ, f ((Real.pi - x : ℝ) : ℂ) = 0 ↔ f x = 0 := fun x => by
    push_cast
    rw [hc.pi_sub'', mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  have hcount := ncard_zeros_Ico_eq' (u := fun x : ℝ => f x) hsym hL
  have h0 : f ((0 : ℝ) : ℂ) ≠ 0 := by simpa using hc.apply_zero_ne hs hne
  have hmid := hs.apply_pi_div_two_eq_zero_iff hne (by
    rcases neg_one_pow_cases p with h | h <;> simp [h.1]) hc.pi_sub''
  have hmid' : f ((Real.pi / 2 : ℝ) : ℂ) = 0 ↔ (-1 : ℂ) ^ p = -1 := by push_cast; exact hmid
  have e0 : (if f ((0 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by simp only [h0, ↓reduceIte]
  refine mem_inceFrequencies.mpr ⟨hle, ?_⟩
  rw [zerosIco_def, hcount, e0]
  rcases neg_one_pow_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : f ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by rw [Ne, hmid', h1]; norm_num
    have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by simp only [hm, ↓reduceIte]
    rw [e1]; omega
  · have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by
      simp only [hmid', h1, ↓reduceIte]
    rw [e1]; omega

/-- **Admissible zero count (sine case).** The number of zeros in `[0, π)` of a nontrivial sine
Ince polynomial solution of degree `p` is at least `1`, at most `p` and has the parity of
`p`. -/
theorem IsInceSinPoly.zerosIco_mem {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ} (hc : IsInceSinPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) :
    1 ≤ zerosIco f ∧ zerosIco f ∈ inceFrequencies p := by
  obtain ⟨hfin, hle⟩ := hc.zerosIco_le hne
  have hL : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite :=
    hfin.subset fun x hx => ⟨⟨hx.1.1.le, by linarith [hx.1.2, Real.pi_pos]⟩, hx.2⟩
  have hsym : ∀ x : ℝ, f ((Real.pi - x : ℝ) : ℂ) = 0 ↔ f x = 0 := fun x => by
    push_cast
    rw [hc.pi_sub'', mul_eq_zero, or_iff_right (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))]
  have hcount := ncard_zeros_Ico_eq' (u := fun x : ℝ => f x) hsym hL
  have h0 : f ((0 : ℝ) : ℂ) = 0 := by simpa using hc.apply_zero
  have hmid := hs.apply_pi_div_two_eq_zero_iff hne (by
    rcases neg_one_pow_cases p with h | h <;> simp [h.1]) hc.pi_sub''
  have hmid' : f ((Real.pi / 2 : ℝ) : ℂ) = 0 ↔ -(-1 : ℂ) ^ p = -1 := by push_cast; exact hmid
  have e0 : (if f ((0 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by simp only [h0, ↓reduceIte]
  rw [mem_inceFrequencies]
  refine ⟨?_, hle, ?_⟩ <;> rw [zerosIco_def, hcount, e0]
  · omega
  rcases neg_one_pow_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by
      simp only [hmid', h1, ↓reduceIte]
    rw [e1]; omega
  · have hm : f ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by rw [Ne, hmid', h1]; norm_num
    have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by simp only [hm, ↓reduceIte]
    rw [e1]; omega

/-! ### Sturm comparison -/

section Sturm

variable {u₁ u₂ du₁ du₂ ρ s q : ℝ → ℝ} {η₁ η₂ : ℝ}

/-- The weighted Wronskian `ρ (u₁ u₂' - u₁' u₂)` of two solutions of
`u'' = -s u' - (η - q) u`, with `ρ' = s ρ`, has derivative `(η₁ - η₂) ρ u₁ u₂`. -/
theorem hasDerivAt_wronskian (hρ : ∀ x, HasDerivAt ρ (s x * ρ x) x)
    (h₁ : ∀ x, HasDerivAt u₁ (du₁ x) x)
    (h₁' : ∀ x, HasDerivAt du₁ (-(s x * du₁ x) - (η₁ - q x) * u₁ x) x)
    (h₂ : ∀ x, HasDerivAt u₂ (du₂ x) x)
    (h₂' : ∀ x, HasDerivAt du₂ (-(s x * du₂ x) - (η₂ - q x) * u₂ x) x) (x : ℝ) :
    HasDerivAt (fun x => ρ x * (u₁ x * du₂ x - du₁ x * u₂ x))
      ((η₁ - η₂) * (ρ x * u₁ x * u₂ x)) x :=
  ((hρ x).mul (((h₁ x).mul (h₂' x)).sub ((h₁' x).mul (h₂ x)))).congr_deriv
    (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)

/-- A continuous function positive on `(a, b)` is nonnegative at `a`. -/
theorem nonneg_left_of_pos {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hu : Continuous u)
    (hpos : ∀ x ∈ Ioo a b, 0 < u x) : 0 ≤ u a :=
  ge_of_tendsto ((hu.tendsto a).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx => (hpos x hx).le)

/-- A continuous function positive on `(a, b)` is nonnegative at `b`. -/
theorem nonneg_right_of_pos {u : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hu : Continuous u)
    (hpos : ∀ x ∈ Ioo a b, 0 < u x) : 0 ≤ u b :=
  ge_of_tendsto ((hu.tendsto b).mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx => (hpos x hx).le)

/-- At a zero `a` with `u > 0` on `(a, b)`, `u'(a) ≥ 0`. -/
theorem deriv_nonneg_left {u : ℝ → ℝ} {d a b : ℝ} (hab : a < b) (hu : HasDerivAt u d a)
    (h0 : u a = 0) (hpos : ∀ x ∈ Ioo a b, 0 < u x) : 0 ≤ d := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hu).mono_left (nhdsGT_le_nhdsNE a))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun x hx => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact (div_pos (hpos x hx) (sub_pos.mpr hx.1)).le

/-- At a zero `b` with `u > 0` on `(a, b)`, `u'(b) ≤ 0`. -/
theorem deriv_nonpos_right {u : ℝ → ℝ} {d a b : ℝ} (hab : a < b) (hu : HasDerivAt u d b)
    (h0 : u b = 0) (hpos : ∀ x ∈ Ioo a b, 0 < u x) : d ≤ 0 := by
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hu).mono_left (nhdsLT_le_nhdsNE b))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx => ?_)
  rw [slope_def_field, h0, sub_zero]
  exact (div_neg_of_pos_of_neg (hpos x hx) (sub_neg.mpr hx.2)).le

/-- **Sturm comparison on an interval.** Let `u₁, u₂` solve `u'' = -s u' - (η - q) u` with
`η₁ < η₂`, both positive on `(a, b)`, and at each end of `[a, b]` either `u₁ = 0` or
`u₁' = u₂' = 0`. This is impossible. -/
theorem sturm_interval (hρ : ∀ x, HasDerivAt ρ (s x * ρ x) x) (hρpos : ∀ x, 0 < ρ x)
    (h₁ : ∀ x, HasDerivAt u₁ (du₁ x) x)
    (h₁' : ∀ x, HasDerivAt du₁ (-(s x * du₁ x) - (η₁ - q x) * u₁ x) x)
    (h₂ : ∀ x, HasDerivAt u₂ (du₂ x) x)
    (h₂' : ∀ x, HasDerivAt du₂ (-(s x * du₂ x) - (η₂ - q x) * u₂ x) x)
    (hη : η₁ < η₂) {a b : ℝ} (hab : a < b) (hp₁ : ∀ x ∈ Ioo a b, 0 < u₁ x)
    (hp₂ : ∀ x ∈ Ioo a b, 0 < u₂ x) (hA : u₁ a = 0 ∨ (du₁ a = 0 ∧ du₂ a = 0))
    (hB : u₁ b = 0 ∨ (du₁ b = 0 ∧ du₂ b = 0)) : False := by
  have hW := hasDerivAt_wronskian hρ h₁ h₁' h₂ h₂'
  have hc : Continuous fun x => (η₁ - η₂) * (ρ x * u₁ x * u₂ x) :=
    continuous_const.mul (((continuous_iff_continuousAt.mpr fun x => (hρ x).continuousAt).mul
      (continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt)).mul
      (continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
    (hc.intervalIntegrable a b)
  have hI : 0 < ∫ x in a..b, ρ x * u₁ x * u₂ x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx =>
      mul_pos (mul_pos (hρpos x) (hp₁ x hx)) (hp₂ x hx)) hab
    exact (((continuous_iff_continuousAt.mpr fun x => (hρ x).continuousAt).mul
      (continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt)).mul
      (continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt)).intervalIntegrable a b
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hu₂ : Continuous u₂ := continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt
  have hWa : ρ a * (u₁ a * du₂ a - du₁ a * u₂ a) ≤ 0 := by
    rcases hA with h | ⟨h1, h2⟩
    · have := deriv_nonneg_left hab (h₁ a) h hp₁
      have := nonneg_left_of_pos hab hu₂ hp₂
      rw [h]
      nlinarith [hρpos a, mul_nonneg (hρpos a).le (mul_nonneg this ‹0 ≤ du₁ a›)]
    · rw [h1, h2]; simp
  have hWb : 0 ≤ ρ b * (u₁ b * du₂ b - du₁ b * u₂ b) := by
    rcases hB with h | ⟨h1, h2⟩
    · have := deriv_nonpos_right hab (h₁ b) h hp₁
      have := nonneg_right_of_pos hab hu₂ hp₂
      rw [h]
      nlinarith [hρpos b, mul_nonneg (hρpos b).le (mul_nonneg this (neg_nonneg.mpr ‹du₁ b ≤ 0›))]
    · rw [h1, h2]; simp
  nlinarith [mul_pos (sub_pos.mpr hη) hI]

/-- A continuous function without zeros on `(a, b)` has constant sign there. -/
theorem pos_or_neg_of_ne_zero {u : ℝ → ℝ} {a b : ℝ} (hu : Continuous u)
    (hne : ∀ x ∈ Ioo a b, u x ≠ 0) :
    (∀ x ∈ Ioo a b, 0 < u x) ∨ (∀ x ∈ Ioo a b, u x < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩ := h
  have hsub : uIcc x y ⊆ Ioo a b := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [hx.1], by linarith [hy.2]⟩
    · exact ⟨by linarith [hy.1], by linarith [hx.2]⟩
  obtain ⟨t, ht, hut⟩ := intermediate_value_uIcc (a := x) (b := y) hu.continuousOn
    (show (0 : ℝ) ∈ uIcc (u x) (u y) from mem_uIcc.mpr (Or.inl ⟨hux, huy⟩))
  exact hne t (hsub ht) hut

/-- **Sturm comparison on an interval**, sign-free form: under the hypotheses of
`sturm_interval`, `u₁` and `u₂` cannot both be free of zeros on `(a, b)`. -/
theorem sturm_interval' (hρ : ∀ x, HasDerivAt ρ (s x * ρ x) x) (hρpos : ∀ x, 0 < ρ x)
    (h₁ : ∀ x, HasDerivAt u₁ (du₁ x) x)
    (h₁' : ∀ x, HasDerivAt du₁ (-(s x * du₁ x) - (η₁ - q x) * u₁ x) x)
    (h₂ : ∀ x, HasDerivAt u₂ (du₂ x) x)
    (h₂' : ∀ x, HasDerivAt du₂ (-(s x * du₂ x) - (η₂ - q x) * u₂ x) x)
    (hη : η₁ < η₂) {a b : ℝ} (hab : a < b) (hn₁ : ∀ x ∈ Ioo a b, u₁ x ≠ 0)
    (hn₂ : ∀ x ∈ Ioo a b, u₂ x ≠ 0) (hA : u₁ a = 0 ∨ (du₁ a = 0 ∧ du₂ a = 0))
    (hB : u₁ b = 0 ∨ (du₁ b = 0 ∧ du₂ b = 0)) : False := by
  have key : ∀ σ₁ σ₂ : ℝ, (∀ x ∈ Ioo a b, 0 < σ₁ * u₁ x) →
      (∀ x ∈ Ioo a b, 0 < σ₂ * u₂ x) → False := fun σ₁ σ₂ hp₁ hp₂ => by
    refine sturm_interval (u₁ := fun x => σ₁ * u₁ x) (u₂ := fun x => σ₂ * u₂ x)
      (du₁ := fun x => σ₁ * du₁ x) (du₂ := fun x => σ₂ * du₂ x) (q := q) (η₁ := η₁)
      (η₂ := η₂) hρ hρpos
      (fun x => (h₁ x).const_mul σ₁) (fun x => ((h₁' x).const_mul σ₁).congr_deriv (by ring))
      (fun x => (h₂ x).const_mul σ₂) (fun x => ((h₂' x).const_mul σ₂).congr_deriv (by ring))
      hη hab hp₁ hp₂ ?_ ?_
    · rcases hA with h | ⟨h1, h2⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨by simp [h1], by simp [h2]⟩
    · rcases hB with h | ⟨h1, h2⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨by simp [h1], by simp [h2]⟩
  have hc : ∀ {u du : ℝ → ℝ}, (∀ x, HasDerivAt u (du x) x) → Continuous u := fun h =>
    continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hsg : ∀ {u : ℝ → ℝ}, Continuous u → (∀ x ∈ Ioo a b, u x ≠ 0) →
      ∃ σ : ℝ, ∀ x ∈ Ioo a b, 0 < σ * u x := fun hu hn => by
    rcases pos_or_neg_of_ne_zero hu hn with h | h
    · exact ⟨1, fun x hx => by simpa using h x hx⟩
    · exact ⟨-1, fun x hx => by simpa using h x hx⟩
  obtain ⟨σ₁, hp₁⟩ := hsg (hc h₁) hn₁
  obtain ⟨σ₂, hp₂⟩ := hsg (hc h₂) hn₂
  exact key σ₁ σ₂ hp₁ hp₂

end Sturm

/-- **Interlacing count.** Let `Z₁, Z₂ ⊆ (0, L)` be finite, and suppose that between any two
consecutive nodes of `{0} ∪ Z₁ ∪ {L}` there is a point of `Z₂`. Then `|Z₂| ≥ |Z₁| + 1`. -/
theorem ncard_succ_le_of_interlace {Z₁ Z₂ : Set ℝ} {L : ℝ} (hL : 0 < L) (hZ₁ : Z₁ ⊆ Ioo 0 L)
    (hf₁ : Z₁.Finite) (hf₂ : Z₂.Finite)
    (h : ∀ a b, a ∈ insert 0 Z₁ → b ∈ insert L Z₁ → a < b → (∀ x ∈ Ioo a b, x ∉ Z₁) →
      ∃ x ∈ Ioo a b, x ∈ Z₂) : Z₁.ncard + 1 ≤ Z₂.ncard := by
  classical
  have hlt : ∀ a ∈ insert (0 : ℝ) Z₁, a < L := by
    rintro a (rfl | ha)
    · exact hL
    · exact (hZ₁ ha).2
  have key : ∀ a ∈ insert (0 : ℝ) Z₁, ∃ c ∈ Z₂, a < c ∧ ∀ z ∈ insert L Z₁, a < z → c < z := by
    intro a ha
    set B := (hf₁.insert L).toFinset.filter (fun z => a < z)
    have hB : B.Nonempty := ⟨L, by simp [B, hlt a ha]⟩
    have hm := Finset.min'_mem B hB
    simp only [B, Finset.mem_filter, Finite.mem_toFinset] at hm
    obtain ⟨c, hc, hcZ⟩ := h a (B.min' hB) ha hm.1 hm.2 (fun x hx hxZ => by
      have : B.min' hB ≤ x := Finset.min'_le B x (by simp [B, hxZ, hx.1])
      linarith [hx.2])
    refine ⟨c, hcZ, hc.1, fun z hz haz => lt_of_lt_of_le hc.2 (Finset.min'_le B z ?_)⟩
    simpa [B, haz] using hz
  choose! c hc using key
  have h0 : (0 : ℝ) ∉ Z₁ := fun h0 => lt_irrefl _ (hZ₁ h0).1
  have hmemZ : ∀ a ∈ insert (0 : ℝ) Z₁, ∀ b ∈ insert (0 : ℝ) Z₁, a < b → b ∈ Z₁ := by
    rintro a ha b (rfl | hb) hab
    · rcases ha with rfl | ha
      · exact absurd hab (lt_irrefl _)
      · linarith [(hZ₁ ha).1]
    · exact hb
  have hinj : InjOn c (insert 0 Z₁) := by
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hab
    · have := (hc a ha).2.2 b (mem_insert_of_mem _ (hmemZ a ha b hb hab)) hab
      linarith [(hc b hb).2.1]
    · have := (hc b hb).2.2 a (mem_insert_of_mem _ (hmemZ b hb a ha hab)) hab
      linarith [(hc a ha).2.1]
  have := ncard_le_ncard_of_injOn c (fun a ha => (hc a ha).1) hinj hf₂
  rwa [ncard_insert_of_notMem h0 hf₁] at this

/-- The weight `ρ(x) = e^{-ξ cos(2x)/2}` satisfies `ρ' = ξ sin(2x) ρ`. -/
theorem hasDerivAt_inceWeight (ξ x : ℝ) :
    HasDerivAt (fun x => Real.exp (-ξ * Real.cos (2 * x) / 2))
      (ξ * Real.sin (2 * x) * Real.exp (-ξ * Real.cos (2 * x) / 2)) x := by
  have h := (((Real.hasDerivAt_cos (2 * x)).comp x
    ((hasDerivAt_id x).const_mul 2)).const_mul (-ξ)).div_const 2
  refine (h.exp).congr_deriv ?_
  simp only [Function.comp_apply, mul_one]
  ring

/-- Real form of a solution of Ince's equation that is real on `ℝ`. -/
theorem IsInceSolution.real_form {ξ η : ℝ} {p : ℕ} {f : ℂ → ℂ}
    (hs : IsInceSolution ξ η p f) (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) :
    (∀ x : ℝ, HasDerivAt (fun t : ℝ => (f t).re) (deriv f x).re x) ∧
      ∀ x : ℝ, HasDerivAt (fun t : ℝ => (deriv f t).re)
        (-(ξ * Real.sin (2 * x) * (deriv f x).re) -
          (η - p * ξ * Real.cos (2 * x)) * (f x).re) x := by
  refine ⟨fun x => (hs.1 x).hasDerivAt.real_of_complex, fun x => ?_⟩
  have h := (hs.2 x).real_of_complex
  set U := (f x).re
  set D := (deriv f x).re
  have hU : (U : ℂ) = f x := hr x
  have hD : (D : ℂ) = deriv f x := deriv_ofReal_re hs.1 hr x
  have e : -(ξ * Complex.sin (2 * x) * deriv f x) - (η - p * ξ * Complex.cos (2 * x)) * f x =
      ((-(ξ * Real.sin (2 * x) * D) - (η - p * ξ * Real.cos (2 * x)) * U : ℝ) : ℂ) := by
    rw [← hU, ← hD]; push_cast; ring
  rwa [e, Complex.ofReal_re] at h

/-- **Sturm comparison for Ince's equation on `[0, ½π]`.** Two solutions real on `ℝ` with
`η₁ < η₂`, both satisfying at `0` and at `½π` the same Dirichlet (`f₁ = 0`) or Neumann
(`f₁' = f₂' = 0`) condition: the second has more zeros in `(0, ½π)` than the first. -/
theorem IsInceSolution.ncard_zeros_lt {ξ η₁ η₂ : ℝ} {p : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hs₁ : IsInceSolution ξ η₁ p f₁) (hs₂ : IsInceSolution ξ η₂ p f₂)
    (hr₁ : ∀ x : ℝ, ((f₁ x).re : ℂ) = f₁ x) (hr₂ : ∀ x : ℝ, ((f₂ x).re : ℂ) = f₂ x)
    (hη : η₁ < η₂) (hfin₁ : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f₁ x = 0}.Finite)
    (hfin₂ : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f₂ x = 0}.Finite)
    (h0 : f₁ 0 = 0 ∨ (deriv f₁ 0 = 0 ∧ deriv f₂ 0 = 0))
    (hL : f₁ ((Real.pi / 2 : ℝ) : ℂ) = 0 ∨
      (deriv f₁ ((Real.pi / 2 : ℝ) : ℂ) = 0 ∧ deriv f₂ ((Real.pi / 2 : ℝ) : ℂ) = 0)) :
    {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f₁ x = 0}.ncard <
      {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f₂ x = 0}.ncard := by
  obtain ⟨a₁, b₁⟩ := hs₁.real_form hr₁
  obtain ⟨a₂, b₂⟩ := hs₂.real_form hr₂
  have hre : ∀ (f : ℂ → ℂ) (x : ℝ), ((f x).re : ℂ) = f x → ((f x).re = 0 ↔ f x = 0) :=
    fun f x h => by rw [← h]; exact_mod_cast Iff.rfl
  have hdre : ∀ (f : ℂ → ℂ) (x : ℝ), deriv f x = 0 → (deriv f x).re = 0 := fun f x h => by
    rw [h, Complex.zero_re]
  refine Nat.lt_of_succ_le (ncard_succ_le_of_interlace (by positivity)
    (fun x hx => hx.1) hfin₁ hfin₂ fun a b ha hb hab hno => ?_)
  by_contra hno₂
  push Not at hno₂
  have hsub : ∀ x ∈ Ioo a b, x ∈ Ioo 0 (Real.pi / 2) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rcases ha with rfl | ha
      · exact hx.1
      · exact ha.1.1.trans hx.1
    · rcases hb with rfl | hb
      · exact hx.2
      · exact hx.2.trans hb.1.2
  refine sturm_interval' (hasDerivAt_inceWeight ξ) (fun x => Real.exp_pos _) a₁ b₁ a₂ b₂ hη hab
    (fun x hx h => hno x hx ⟨hsub x hx, (hre f₁ x (hr₁ x)).mp h⟩)
    (fun x hx h => hno₂ x hx ⟨hsub x hx, (hre f₂ x (hr₂ x)).mp h⟩) ?_ ?_
  · rcases ha with rfl | ha
    · rcases h0 with h | ⟨h1, h2⟩
      · left; rw [Complex.ofReal_zero, h, Complex.zero_re]
      · right; exact ⟨by simpa using hdre f₁ 0 (by simpa using h1),
          by simpa using hdre f₂ 0 (by simpa using h2)⟩
    · exact Or.inl ((hre f₁ a (hr₁ a)).mpr ha.2)
  · rcases hb with rfl | hb
    · rcases hL with h | ⟨h1, h2⟩
      · exact Or.inl ((hre f₁ _ (hr₁ _)).mpr h)
      · exact Or.inr ⟨hdre f₁ _ h1, hdre f₂ _ h2⟩
    · exact Or.inl ((hre f₁ b (hr₁ b)).mpr hb.2)

/-- Zero count of a nontrivial cosine Ince polynomial solution: twice the number of zeros in
`(0, ½π)`, plus `1` for odd `p` (the zero at `½π`). -/
theorem IsInceCosPoly.zerosIco_eq_two_mul {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ}
    (hc : IsInceCosPoly p f) (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) :
    {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite ∧
      zerosIco f = 2 * {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.ncard + p % 2 := by
  obtain ⟨hfin, -⟩ := hc.zerosIco_le hne
  have hL : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite :=
    hfin.subset fun x hx => ⟨⟨hx.1.1.le, by linarith [hx.1.2, Real.pi_pos]⟩, hx.2⟩
  have hsym : ∀ x : ℝ, f ((Real.pi - x : ℝ) : ℂ) = 0 ↔ f x = 0 := fun x => by
    push_cast
    rw [hc.pi_sub'', mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  have hcount := ncard_zeros_Ico_eq' (u := fun x : ℝ => f x) hsym hL
  have h0 : f ((0 : ℝ) : ℂ) ≠ 0 := by simpa using hc.apply_zero_ne hs hne
  have hmid := hs.apply_pi_div_two_eq_zero_iff hne (by
    rcases neg_one_pow_cases p with h | h <;> simp [h.1]) hc.pi_sub''
  have hmid' : f ((Real.pi / 2 : ℝ) : ℂ) = 0 ↔ (-1 : ℂ) ^ p = -1 := by push_cast; exact hmid
  have e0 : (if f ((0 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by simp only [h0, ↓reduceIte]
  refine ⟨hL, ?_⟩
  rw [zerosIco_def, hcount, e0]
  rcases neg_one_pow_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hm : f ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by rw [Ne, hmid', h1]; norm_num
    have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by
      simp only [hm, ↓reduceIte]
    rw [e1]; omega
  · have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by
      simp only [hmid', h1, ↓reduceIte]
    rw [e1]; omega

/-- Zero count of a nontrivial sine Ince polynomial solution: twice the number of zeros in
`(0, ½π)`, plus `1` (the zero at `0`), plus `1` for even `p` (the zero at `½π`). -/
theorem IsInceSinPoly.zerosIco_eq_two_mul {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ}
    (hc : IsInceSinPoly p f) (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) :
    {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite ∧
      zerosIco f = 2 * {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.ncard + 2 - p % 2 := by
  obtain ⟨hfin, -⟩ := hc.zerosIco_le hne
  have hL : {x : ℝ | x ∈ Ioo 0 (Real.pi / 2) ∧ f x = 0}.Finite :=
    hfin.subset fun x hx => ⟨⟨hx.1.1.le, by linarith [hx.1.2, Real.pi_pos]⟩, hx.2⟩
  have hsym : ∀ x : ℝ, f ((Real.pi - x : ℝ) : ℂ) = 0 ↔ f x = 0 := fun x => by
    push_cast
    rw [hc.pi_sub'', mul_eq_zero, or_iff_right (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num)))]
  have hcount := ncard_zeros_Ico_eq' (u := fun x : ℝ => f x) hsym hL
  have h0 : f ((0 : ℝ) : ℂ) = 0 := by simpa using hc.apply_zero
  have hmid := hs.apply_pi_div_two_eq_zero_iff hne (by
    rcases neg_one_pow_cases p with h | h <;> simp [h.1]) hc.pi_sub''
  have hmid' : f ((Real.pi / 2 : ℝ) : ℂ) = 0 ↔ -(-1 : ℂ) ^ p = -1 := by push_cast; exact hmid
  have e0 : (if f ((0 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by simp only [h0, ↓reduceIte]
  refine ⟨hL, ?_⟩
  rw [zerosIco_def, hcount, e0]
  rcases neg_one_pow_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 1 := by
      simp only [hmid', h1, ↓reduceIte]
    rw [e1]; omega
  · have hm : f ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by rw [Ne, hmid', h1]; norm_num
    have e1 : (if f ((Real.pi / 2 : ℝ) : ℂ) = 0 then 1 else 0) = 0 := by
      simp only [hm, ↓reduceIte]
    rw [e1]; omega

/-- **Sturm comparison (cosine case).** For nontrivial cosine Ince polynomial solutions with
real `η₁ < η₂`, the second has more zeros in `[0, π)`. -/
theorem IsInceCosPoly.zerosIco_lt {p : ℕ} {ξ η₁ η₂ : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hc₁ : IsInceCosPoly p f₁) (hs₁ : IsInceSolution ξ η₁ p f₁) (hne₁ : ∃ z, f₁ z ≠ 0)
    (hc₂ : IsInceCosPoly p f₂) (hs₂ : IsInceSolution ξ η₂ p f₂) (hne₂ : ∃ z, f₂ z ≠ 0)
    (hη : η₁ < η₂) : zerosIco f₁ < zerosIco f₂ := by
  obtain ⟨hf₁, he₁⟩ := hc₁.zerosIco_eq_two_mul hs₁ hne₁
  obtain ⟨hf₂, he₂⟩ := hc₂.zerosIco_eq_two_mul hs₂ hne₂
  have hlt := hs₁.ncard_zeros_lt hs₂ hc₁.ofReal_re' hc₂.ofReal_re' hη hf₁ hf₂
    (Or.inr ⟨deriv_zero_of_even' hc₁.neg_eq, deriv_zero_of_even' hc₂.neg_eq⟩) (by
      rcases neg_one_pow_cases p with ⟨h1, -⟩ | ⟨h1, -⟩
      · refine Or.inr ⟨?_, ?_⟩
        · push_cast
          exact deriv_pi_div_two_eq_zero fun z => by rw [hc₁.pi_sub'', h1, one_mul]
        · push_cast
          exact deriv_pi_div_two_eq_zero fun z => by rw [hc₂.pi_sub'', h1, one_mul]
      · left
        have := (hs₁.apply_pi_div_two_eq_zero_iff hne₁ (Or.inr h1) hc₁.pi_sub'').mpr h1
        push_cast; exact this)
  omega

/-- **Sturm comparison (sine case).** For nontrivial sine Ince polynomial solutions with real
`η₁ < η₂`, the second has more zeros in `[0, π)`. -/
theorem IsInceSinPoly.zerosIco_lt {p : ℕ} {ξ η₁ η₂ : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hc₁ : IsInceSinPoly p f₁) (hs₁ : IsInceSolution ξ η₁ p f₁) (hne₁ : ∃ z, f₁ z ≠ 0)
    (hc₂ : IsInceSinPoly p f₂) (hs₂ : IsInceSolution ξ η₂ p f₂) (hne₂ : ∃ z, f₂ z ≠ 0)
    (hη : η₁ < η₂) : zerosIco f₁ < zerosIco f₂ := by
  obtain ⟨hf₁, he₁⟩ := hc₁.zerosIco_eq_two_mul hs₁ hne₁
  obtain ⟨hf₂, he₂⟩ := hc₂.zerosIco_eq_two_mul hs₂ hne₂
  have hlt := hs₁.ncard_zeros_lt hs₂ hc₁.ofReal_re' hc₂.ofReal_re' hη hf₁ hf₂
    (Or.inl hc₁.apply_zero) (by
      rcases neg_one_pow_cases p with ⟨h1, -⟩ | ⟨h1, -⟩
      · left
        have := (hs₁.apply_pi_div_two_eq_zero_iff hne₁ (Or.inr (by rw [h1]))
          hc₁.pi_sub'').mpr (by rw [h1])
        push_cast; exact this
      · refine Or.inr ⟨?_, ?_⟩
        · push_cast
          exact deriv_pi_div_two_eq_zero fun z => by rw [hc₁.pi_sub'', h1, neg_neg, one_mul]
        · push_cast
          exact deriv_pi_div_two_eq_zero fun z => by rw [hc₂.pi_sub'', h1, neg_neg, one_mul])
  omega

/-! ### Reduction to the existence of enough eigenvalues -/

/-- **Existence by counting (sine case).** -/
theorem sin_exists_of_count {p : ℕ} {ξ : ℝ}
    (η : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℝ) (hη : Function.Injective η)
    (F : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℂ → ℂ)
    (hF : ∀ k, IsInceSinPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k))
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) :
    ∃ η' : ℝ, ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f ∧
      zerosIco f = m := by
  have hmem : ∀ {n : ℕ}, n ∈ (inceFrequencies p).filter (fun k => 1 ≤ k) ↔
      1 ≤ n ∧ n ≤ p ∧ n % 2 = p % 2 := fun {n} => by
    simp only [Finset.mem_filter, mem_inceFrequencies]; tauto
  let c : ((inceFrequencies p).filter (fun k => 1 ≤ k)) →
      ((inceFrequencies p).filter (fun k => 1 ≤ k)) := fun k => ⟨zerosIco (F k), by
    obtain ⟨h1, h2⟩ := (hF k).1.zerosIco_mem (hF k).2.2 (hF k).2.1
    exact hmem.mpr ⟨h1, mem_inceFrequencies.mp h2⟩⟩
  have hc : Function.Injective c := fun k k' h => by
    by_contra hne
    have h' : zerosIco (F k) = zerosIco (F k') := congrArg Subtype.val h
    rcases lt_or_gt_of_ne (hη.ne hne) with hlt | hlt
    · exact (((hF k).1.zerosIco_lt (hF k).2.2 (hF k).2.1 (hF k').1 (hF k').2.2 (hF k').2.1
        hlt).ne h')
    · exact (((hF k').1.zerosIco_lt (hF k').2.2 (hF k').2.1 (hF k).1 (hF k).2.2 (hF k).2.1
        hlt).ne h'.symm)
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hc) ⟨m, hmem.mpr ⟨hm1, hm, hpm⟩⟩
  exact ⟨η k, F k, (hF k).1, (hF k).2.1, (hF k).2.2, congrArg Subtype.val hk⟩

/-- **Reduction of `inceC_spec` to enough eigenvalues**: it suffices that there are
`|inceFrequencies p|` distinct real `η` with nontrivial cosine Ince polynomial solutions. -/
theorem inceC_spec_of_eigen {p : ℕ} {ξ : ℝ}
    (hE : ∃ η : inceFrequencies p → ℝ, Function.Injective η ∧
      ∃ F : inceFrequencies p → ℂ → ℂ,
        ∀ k, IsInceCosPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k))
    {m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) :
    IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re ∧
      (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) := by
  obtain ⟨η, hη, F, hF⟩ := hE
  refine inceC_spec_of_exists (fun m hm hpm => cos_exists_of_count η hη F hF
    (fun _ _ hc hne hs => hc.zerosIco_mem hs hne)
    (fun η₁ η₂ f₁ f₂ hc₁ hne₁ hs₁ hc₂ hne₂ hs₂ hne => ?_)
    hm hpm) hm hpm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hc₁.zerosIco_lt hs₁ hne₁ hc₂ hs₂ hne₂ hlt).ne
  · exact (hc₂.zerosIco_lt hs₂ hne₂ hc₁ hs₁ hne₁ hlt).ne'

/-- **Reduction of `inceS_spec` to enough eigenvalues**: it suffices that there are
`|{k ∈ inceFrequencies p | 1 ≤ k}|` distinct real `η` with nontrivial sine Ince polynomial
solutions. -/
theorem inceS_spec_of_eigen {p : ℕ} {ξ : ℝ}
    (hE : ∃ η : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℝ, Function.Injective η ∧
      ∃ F : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℂ → ℂ,
        ∀ k, IsInceSinPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k))
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) :
    IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) := by
  obtain ⟨η, hη, F, hF⟩ := hE
  exact inceS_spec_of_exists (fun m hm1 hm hpm => sin_exists_of_count η hη F hF hm1 hm hpm)
    hm1 hm hpm

end DLMF.Mathieu
