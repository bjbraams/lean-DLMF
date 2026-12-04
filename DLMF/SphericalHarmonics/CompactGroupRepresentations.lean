/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.Basic.SymmetricPowerMatrix
public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.SymmetricPower
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.LinearAlgebra.SymmetricPower.Lift

/-!
# Binary-polynomial realization of the irreducible representations of SU(2)

Andrews, Askey and Roy, *Special Functions*, §§9.13–9.15. The classification itself
is supplied by pinned TauCeti; this module connects it to the book's exact normalized
binomial and Jacobi coefficients, retaining the real-rotation phase convention.
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexConjugate

namespace DLMF.SphericalHarmonics

section BinaryCoefficient

open MvPolynomial


/-- Binomial expansion of `(a x + b y)^n (c x + d y)^k` in the monomials `x^(n+k-j) y^j`. -/
theorem add_mul_pow_mul_add_mul_pow {R : Type*} [CommSemiring R] (a b c d x y : R) (n k : ℕ) :
    (a * x + b * y) ^ n * (c * x + d * y) ^ k =
      ∑ j ∈ Finset.range (n + k + 1),
        (∑ r ∈ Finset.Icc (j - k) (min j n),
          (n.choose r : R) * (k.choose (j - r) : R) *
            a ^ (n - r) * b ^ r * c ^ (k + r - j) * d ^ (j - r)) * (x ^ (n + k - j) * y ^ j) := by
  rw [add_comm (a * x), add_comm (c * x), add_pow, add_pow, Finset.sum_mul_sum]
  have hshift : ∀ r ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (k + 1), (b * y) ^ r * (a * x) ^ (n - r) * (n.choose r : R) *
        ((d * y) ^ q * (c * x) ^ (k - q) * (k.choose q : R)) =
      ∑ j ∈ Finset.Icc r (r + k), (n.choose r : R) * (k.choose (j - r) : R) *
            a ^ (n - r) * b ^ r * c ^ (k + r - j) * d ^ (j - r) * (x ^ (n + k - j) * y ^ j) := by
    intro r hr
    have hr' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    refine Finset.sum_nbij' (· + r) (· - r) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_range, Finset.mem_Icc] at hq ⊢
      omega
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · intro q _
      simp
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      omega
    · intro q hq
      have hq' : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simp only [Nat.add_sub_cancel, show k + r - (q + r) = k - q by omega,
        show n + k - (q + r) = (n - r) + (k - q) by omega]
      rw [add_comm q r]
      ring
  rw [Finset.sum_congr rfl hshift, Finset.sum_comm' (s' := fun j => Finset.Icc (j - k) (min j n))
    (t' := Finset.range (n + k + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
  · intro r j
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega


/-- The unnormalized coefficient of `x₁^(N-j)x₂^j` in the substitution of `gᵀ` into
`x₁^(N-k)x₂^k`. -/
@[expose]
def binaryCoefficient (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (j k : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc (j - k) (min j (N - k)),
    ((N - k).choose r : ℂ) * (k.choose (j - r) : ℂ) *
      g 0 0 ^ (N - k - r) * g 1 0 ^ r * g 0 1 ^ (k + r - j) * g 1 1 ^ (j - r)

/-- Substitution of `gᵀ` into the binary monomial `x₁^(N-k)x₂^k`, expanded in the binary
monomials of degree `N`. -/
theorem polynomialAction_binaryMonomial (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) {k : ℕ}
    (hk : k ≤ N) :
    TauCeti.polynomialAction g (X 0 ^ (N - k) * X 1 ^ k : MvPolynomial (Fin 2) ℂ) =
      ∑ j ∈ Finset.range (N + 1), C (binaryCoefficient N g j k) * (X 0 ^ (N - j) * X 1 ^ j) := by
  rw [map_mul, map_pow, map_pow, TauCeti.polynomialAction_X, TauCeti.polynomialAction_X,
    Fin.sum_univ_two, Fin.sum_univ_two, add_mul_pow_mul_add_mul_pow, Nat.sub_add_cancel hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [binaryCoefficient]
  simp only [map_sum, map_mul, map_pow, map_natCast]

/-- Coefficient extraction from a combination of the binary monomials of degree `N`. -/
theorem coeff_sum_C_mul_binaryMonomial (N : ℕ) (s : ℕ → ℂ) {i : ℕ} (hi : i ≤ N) :
    (∑ j ∈ Finset.range (N + 1), C (s j) * (X 0 ^ (N - j) * X 1 ^ j) :
        MvPolynomial (Fin 2) ℂ).coeff (Finsupp.single 0 (N - i) + Finsupp.single 1 i) =
      s i := by
  simp_rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one,
    coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right]
    intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp at h1
    exact hji h1
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) h

/-- The unnormalized binary-polynomial coefficients are multiplicative. -/
theorem binaryCoefficient_mul (N : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) {j k : ℕ}
    (hj : j ≤ N) (hk : k ≤ N) :
    binaryCoefficient N (g * h) j k =
      ∑ l ∈ Finset.range (N + 1), binaryCoefficient N g j l * binaryCoefficient N h l k := by
  have H := TauCeti.polynomialAction_mul_apply g h (X 0 ^ (N - k) * X 1 ^ k)
  rw [polynomialAction_binaryMonomial N _ hk, polynomialAction_binaryMonomial N _ hk,
    map_sum] at H
  have H2 : ∑ l ∈ Finset.range (N + 1), TauCeti.polynomialAction g
      (C (binaryCoefficient N h l k) * (X 0 ^ (N - l) * X 1 ^ l)) =
      ∑ j ∈ Finset.range (N + 1), C (∑ l ∈ Finset.range (N + 1),
        binaryCoefficient N g j l * binaryCoefficient N h l k) *
          (X 0 ^ (N - j) * X 1 ^ j : MvPolynomial (Fin 2) ℂ) := by
    simp_rw [map_mul (TauCeti.polynomialAction g) (C _), algHom_C, algebraMap_eq, map_sum C,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [polynomialAction_binaryMonomial N _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  rw [H2] at H
  have := congrArg (fun p : MvPolynomial (Fin 2) ℂ =>
    p.coeff (Finsupp.single 0 (N - j) + Finsupp.single 1 j)) H
  rwa [coeff_sum_C_mul_binaryMonomial N _ hj, coeff_sum_C_mul_binaryMonomial N _ hj] at this


/-- The normalized matrix is the unnormalized coefficient with the factorial normalization. -/
theorem suTwoPolynomialMatrix_eq_binaryCoefficient (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    (j k : Fin (N + 1)) :
    suTwoPolynomialMatrix N g j k =
      (Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial /
        ((N - k.val).factorial * k.val.factorial)) : ℂ) * binaryCoefficient N g j k := rfl

/-- The factorial normalizations compose. -/
theorem sqrt_factorial_ratio_mul (N j l k : ℕ) :
    Real.sqrt (((N - j).factorial : ℝ) * j.factorial / ((N - l).factorial * l.factorial)) *
      Real.sqrt (((N - l).factorial : ℝ) * l.factorial / ((N - k).factorial * k.factorial)) =
    Real.sqrt (((N - j).factorial : ℝ) * j.factorial / ((N - k).factorial * k.factorial)) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  have : ((N - l).factorial : ℝ) * l.factorial ≠ 0 := by positivity
  field_simp

end BinaryCoefficient

/-- The explicit binary-polynomial matrix is a representation of the matrix monoid.
Andrews–Askey–Roy, *Special Functions*, §9.15. -/
theorem suTwoPolynomialMatrix_mul (N : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℂ) :
    suTwoPolynomialMatrix N (g * h) = suTwoPolynomialMatrix N g * suTwoPolynomialMatrix N h := by
  ext j k
  rw [suTwoPolynomialMatrix_eq_binaryCoefficient, Matrix.mul_apply,
    binaryCoefficient_mul N g h (Nat.lt_succ_iff.mp j.2) (Nat.lt_succ_iff.mp k.2),
    Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun l => (Real.sqrt (((N - j.val).factorial : ℝ) *
      j.val.factorial / ((N - k.val).factorial * k.val.factorial)) : ℂ) *
      (binaryCoefficient N g j l * binaryCoefficient N h l k))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [suTwoPolynomialMatrix_eq_binaryCoefficient, suTwoPolynomialMatrix_eq_binaryCoefficient,
    ← sqrt_factorial_ratio_mul N j l k]
  push_cast
  ring

section BinaryCoefficient

open MvPolynomial

/-- A diagonal matrix acts diagonally on the binary monomials. -/
theorem binaryCoefficient_diagonal (N : ℕ) (t : Fin 2 → ℂ) {j k : ℕ} (hj : j ≤ N)
    (hk : k ≤ N) :
    binaryCoefficient N (Matrix.diagonal t) j k = if j = k then t 0 ^ (N - k) * t 1 ^ k else 0 := by
  have H := polynomialAction_binaryMonomial N (Matrix.diagonal t) hk
  have H2 : TauCeti.polynomialAction (Matrix.diagonal t)
      (X 0 ^ (N - k) * X 1 ^ k : MvPolynomial (Fin 2) ℂ) =
      ∑ j ∈ Finset.range (N + 1), C (if j = k then t 0 ^ (N - k) * t 1 ^ k else 0) *
        (X 0 ^ (N - j) * X 1 ^ j) := by
    simp only [map_mul, map_pow, TauCeti.polynomialAction_X, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.isValue, ite_true, map_zero, zero_mul, add_zero, zero_add,
      one_ne_zero, zero_ne_one, ite_false]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, map_mul, map_pow]
      ring
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
  rw [H] at H2
  have := congrArg (fun p : MvPolynomial (Fin 2) ℂ =>
    p.coeff (Finsupp.single 0 (N - j) + Finsupp.single 1 j)) H2
  simpa only [coeff_sum_C_mul_binaryMonomial N _ hj] using this

/-- The binary-polynomial matrix of a diagonal matrix is diagonal, with the weights
`t₀^(N-j) t₁^j`. -/
theorem suTwoPolynomialMatrix_diagonal (N : ℕ) (t : Fin 2 → ℂ) :
    suTwoPolynomialMatrix N (Matrix.diagonal t) =
      Matrix.diagonal fun j : Fin (N + 1) => t 0 ^ (N - j.val) * t 1 ^ j.val := by
  ext j k
  rw [suTwoPolynomialMatrix_eq_binaryCoefficient,
    binaryCoefficient_diagonal N t (Nat.lt_succ_iff.mp j.2) (Nat.lt_succ_iff.mp k.2),
    Matrix.diagonal_apply]
  by_cases h : j = k
  · subst h
    have : ((N - j.val).factorial : ℝ) * j.val.factorial ≠ 0 := by positivity
    simp [div_self this]
  · simp [h, Fin.val_ne_of_ne h]

end BinaryCoefficient

/-- The identity acts trivially on normalized binary polynomials.
Andrews–Askey–Roy, *Special Functions*, §9.14. -/
theorem suTwoPolynomialMatrix_one (N : ℕ) : suTwoPolynomialMatrix N 1 = 1 := by
  rw [← Matrix.diagonal_one, suTwoPolynomialMatrix_diagonal]
  simp

section BinaryCoefficient

open MvPolynomial

/-- The linear form `v₀ X₀ + v₁ X₁` of a vector `v`. -/
noncomputable def binaryLinearForm : (Fin 2 → ℂ) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun v := ∑ i, C (v i) * X i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [smul_eq_C_mul, mul_assoc]

/-- The product of the linear forms of `N` vectors, a symmetric multilinear map. -/
noncomputable def binaryProduct (N : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin N => Fin 2 → ℂ) (MvPolynomial (Fin 2) ℂ) :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin N) (MvPolynomial (Fin 2) ℂ)).compLinearMap
    fun _ => binaryLinearForm

/-- The product of linear forms, evaluated. -/
theorem binaryProduct_apply (N : ℕ) (v : Fin N → Fin 2 → ℂ) :
    binaryProduct N v = ∏ i, binaryLinearForm (v i) := by
  simp [binaryProduct]

/-- The product of linear forms is symmetric. -/
theorem binaryProduct_domDomCongr (N : ℕ) (e : Equiv.Perm (Fin N)) :
    (binaryProduct N).domDomCongr e = binaryProduct N := by
  refine MultilinearMap.ext fun v => ?_
  simp only [MultilinearMap.domDomCongr_apply, binaryProduct_apply]
  exact Equiv.prod_comp e (fun i => binaryLinearForm (v i))

/-- The polynomial of a symmetric tensor. -/
noncomputable def symPowerToPolynomial (N : ℕ) : Sym[ℂ]^N(Fin 2 → ℂ) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  SymmetricPower.lift (binaryProduct N) (binaryProduct_domDomCongr N)

/-- The polynomial of a pure symmetric tensor is the product of its linear forms. -/
theorem symPowerToPolynomial_tprod (N : ℕ) (v : Fin N → Fin 2 → ℂ) :
    symPowerToPolynomial N (⨂ₛ[ℂ] i, v i) = ∏ i, binaryLinearForm (v i) := by
  rw [symPowerToPolynomial, SymmetricPower.lift_tprod, binaryProduct_apply]

/-- The polynomial map intertwines `Symᴺ(ℂ²)` with substitution. -/
theorem symPowerToPolynomial_symPower (N : ℕ) (g : TauCeti.SU2) (x : Sym[ℂ]^N(Fin 2 → ℂ)) :
    symPowerToPolynomial N (TauCeti.SU2.symPower N g x) =
      TauCeti.polynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ) (symPowerToPolynomial N x) := by
  have h := LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin N) (Fin 2 → ℂ))
    (f := (symPowerToPolynomial N).comp (TauCeti.SU2.symPower N g))
    (g := (TauCeti.polynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ)).toLinearMap.comp
      (symPowerToPolynomial N)) fun v => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [TauCeti.SU2.symPower_apply_tprod, symPowerToPolynomial_tprod,
      symPowerToPolynomial_tprod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [binaryLinearForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TauCeti.polynomialAction_sum_C_mul_X]
  exact congrArg (fun f : Sym[ℂ]^N(Fin 2 → ℂ) →ₗ[ℂ] _ => f x) h

/-- The polynomial of a symmetric tensor of degree `N` is homogeneous of degree `N`. -/
theorem isHomogeneous_symPowerToPolynomial (N : ℕ) (x : Sym[ℂ]^N(Fin 2 → ℂ)) :
    (symPowerToPolynomial N x).IsHomogeneous N := by
  have h : Submodule.span ℂ (Set.range (SymmetricPower.tprod ℂ (ι := Fin N)
      (M := Fin 2 → ℂ))) ≤
      (homogeneousSubmodule (Fin 2) ℂ N).comap (symPowerToPolynomial N) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, mem_homogeneousSubmodule]
    rw [symPowerToPolynomial_tprod]
    have := IsHomogeneous.prod Finset.univ (fun i => binaryLinearForm (v i)) (fun _ => 1)
      fun i _ => IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (v i j) j
    simpa using this
  rw [SymmetricPower.span_tprod_eq_top] at h
  exact h Submodule.mem_top


/-- A binary form of degree `N` is the combination of the binary monomials with its
coefficients. -/
theorem eq_sum_binaryMonomial_of_isHomogeneous {N : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.IsHomogeneous N) :
    p = ∑ j ∈ Finset.range (N + 1),
      C (p.coeff (Finsupp.single 0 (N - j) + Finsupp.single 1 j)) * (X 0 ^ (N - j) * X 1 ^ j) := by
  ext t
  simp_rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one,
    coeff_sum, coeff_monomial]
  have ht (j : ℕ) (hj : j ≤ N) : Finsupp.single 0 (N - j) + Finsupp.single 1 j = t ↔
      j = t 1 ∧ t 0 + t 1 = N := by
    constructor
    · rintro rfl
      simp
      omega
    · rintro ⟨rfl, h⟩
      ext i
      fin_cases i
      · simp; omega
      · simp
  by_cases hN : t 0 + t 1 = N
  · rw [Finset.sum_eq_single (t 1)]
    · have h := (ht (t 1) (by omega)).mpr ⟨rfl, hN⟩
      simp only [h, ↓reduceIte]
    · intro j hj hjt
      have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h : ¬ (Finsupp.single 0 (N - j) + Finsupp.single 1 j = t) :=
        fun h => hjt ((ht j hj').mp h).1
      simp only [h, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [hp.coeff_eq_zero (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; exact hN)]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h : ¬ (Finsupp.single 0 (N - j) + Finsupp.single 1 j = t) :=
      fun h => hN ((ht j hj').mp h).2
    simp only [h, ↓reduceIte]


/-- The coefficients of a substituted binary form of degree `N`. -/
theorem coeff_polynomialAction_of_isHomogeneous (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous N) {j : ℕ} (hj : j ≤ N) :
    (TauCeti.polynomialAction g p).coeff (Finsupp.single 0 (N - j) + Finsupp.single 1 j) =
      ∑ k ∈ Finset.range (N + 1), binaryCoefficient N g j k *
        p.coeff (Finsupp.single 0 (N - k) + Finsupp.single 1 k) := by
  set a : ℕ → ℂ := fun k => p.coeff (Finsupp.single 0 (N - k) + Finsupp.single 1 k)
  have H : TauCeti.polynomialAction g p = ∑ i ∈ Finset.range (N + 1),
      C (∑ k ∈ Finset.range (N + 1), binaryCoefficient N g i k * a k) *
        (X 0 ^ (N - i) * X 1 ^ i : MvPolynomial (Fin 2) ℂ) := by
    conv_lhs => rw [eq_sum_binaryMonomial_of_isHomogeneous hp, map_sum]
    simp_rw [map_mul (TauCeti.polynomialAction g) (C _), algHom_C, algebraMap_eq]
    simp only [map_sum C, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [polynomialAction_binaryMonomial N _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    ring
  rw [H, coeff_sum_C_mul_binaryMonomial N _ hj]

/-- Normalized coordinates of a binary form in the monomial basis. -/
noncomputable def binaryCoordinates (N : ℕ) :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (Fin (N + 1) → ℂ) :=
  LinearMap.pi fun j => (Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial) : ℂ) •
    lcoeff ℂ (Finsupp.single 0 (N - j.val) + Finsupp.single 1 j.val)

/-- The normalized coordinates, entrywise. -/
theorem binaryCoordinates_apply (N : ℕ) (p : MvPolynomial (Fin 2) ℂ) (j : Fin (N + 1)) :
    binaryCoordinates N p j = (Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial) : ℂ) *
      p.coeff (Finsupp.single 0 (N - j.val) + Finsupp.single 1 j.val) := by
  simp [binaryCoordinates]

/-- The normalized coordinates intertwine substitution with the binary-polynomial matrix. -/
theorem binaryCoordinates_polynomialAction (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ)
    {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous N) :
    binaryCoordinates N (TauCeti.polynomialAction g p) =
      (suTwoPolynomialMatrix N g).mulVec (binaryCoordinates N p) := by
  funext j
  rw [binaryCoordinates_apply, coeff_polynomialAction_of_isHomogeneous N g hp
    (Nat.lt_succ_iff.mp j.2), Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (Real.sqrt (((N - j.val).factorial : ℝ) *
      j.val.factorial) : ℂ) * (binaryCoefficient N g j k *
        p.coeff (Finsupp.single 0 (N - k) + Finsupp.single 1 k)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [suTwoPolynomialMatrix_eq_binaryCoefficient, binaryCoordinates_apply]
  have hk : ((N - k.val).factorial : ℝ) * k.val.factorial ≠ 0 := by positivity
  have hs : Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial /
      ((N - k.val).factorial * k.val.factorial)) *
      Real.sqrt (((N - k.val).factorial : ℝ) * k.val.factorial) =
      Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hk]
  have hs' := congrArg (fun x : ℝ => (x : ℂ)) hs
  push_cast at hs'
  linear_combination (binaryCoefficient N g j k *
    p.coeff (Finsupp.single 0 (N - k.val) + Finsupp.single 1 k.val)) * hs'.symm


/-- Every binary monomial of degree `N` is the polynomial of a pure symmetric tensor. -/
theorem exists_symPowerToPolynomial_eq_binaryMonomial (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    ∃ x : Sym[ℂ]^N(Fin 2 → ℂ), symPowerToPolynomial N x = X 0 ^ (N - j) * X 1 ^ j := by
  refine ⟨⨂ₛ[ℂ] i, (if (i : ℕ) < N - j then Pi.single 0 1 else Pi.single 1 1 : Fin 2 → ℂ), ?_⟩
  rw [symPowerToPolynomial_tprod]
  have hL (i : Fin N) : binaryLinearForm
      (if (i : ℕ) < N - j then Pi.single 0 1 else Pi.single 1 1 : Fin 2 → ℂ) =
      if (i : ℕ) < N - j then X 0 else X 1 := by
    split_ifs <;> simp [binaryLinearForm, Fin.sum_univ_two]
  simp only [hL]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Fin.card_filter_val_lt]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun i : Fin N => (i : ℕ) < N - j)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at hc
  rw [show (Finset.univ.filter fun i : Fin N => ¬ (i : ℕ) < N - j).card = j by omega,
    show min N (N - j) = N - j by omega]

/-- The normalized coordinates of a binary monomial. -/
theorem binaryCoordinates_binaryMonomial (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    binaryCoordinates N (X 0 ^ (N - j) * X 1 ^ j) =
      (Real.sqrt (((N - j).factorial : ℝ) * j.factorial) : ℂ) • Pi.single ⟨j, by omega⟩ 1 := by
  funext i
  rw [binaryCoordinates_apply, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    coeff_monomial, one_mul]
  by_cases h : i = ⟨j, by omega⟩
  · subst h
    simp
  · split_ifs with hc
    · exfalso
      have h1 := DFunLike.congr_fun hc 1
      simp at h1
      exact h (Fin.ext (by simpa using h1.symm))
    rw [mul_zero]
    simp [Pi.single_eq_of_ne h]

end BinaryCoefficient

/-- The binary-polynomial representation is equivalent to the canonical symmetric power.
Andrews–Askey–Roy, *Special Functions*, §§9.13–9.14.
The target basis is the normalized monomial basis; no equivalence of unnormalized
weight-basis coordinates is asserted. -/
theorem exists_equiv_suTwoPolynomialMatrix (N : ℕ) :
    ∃ e : Sym[ℂ]^N(Fin 2 → ℂ) ≃ₗ[ℂ] (Fin (N + 1) → ℂ),
      ∀ (g : TauCeti.SU2) (v : Sym[ℂ]^N(Fin 2 → ℂ)),
        e (TauCeti.SU2.symPower N g v) =
          (suTwoPolynomialMatrix N (g : Matrix (Fin 2) (Fin 2) ℂ)).mulVec (e v) := by
  obtain ⟨f, hf⟩ : ∃ f : Sym[ℂ]^N(Fin 2 → ℂ) →ₗ[ℂ] (Fin (N + 1) → ℂ),
      ∀ x, f x = binaryCoordinates N (symPowerToPolynomial N x) :=
    ⟨binaryCoordinates N ∘ₗ symPowerToPolynomial N, fun _ => rfl⟩
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ (Fin (N + 1))).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, hx⟩ := exists_symPowerToPolynomial_eq_binaryMonomial N (Nat.lt_succ_iff.mp j.2)
    have h0 : (Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ⟨(Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial) : ℂ)⁻¹ • x, ?_⟩
    rw [map_smul, hf, hx, binaryCoordinates_binaryMonomial N
      (Nat.lt_succ_iff.mp j.2), smul_smul, inv_mul_cancel₀ h0, one_smul, Pi.basisFun_apply]
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [TauCeti.SU2.finrank_symPower, Module.finrank_fin_fun])).mpr hsurj
  refine ⟨LinearEquiv.ofBijective f (show Function.Bijective f from ⟨hinj, hsurj⟩), fun g v => ?_⟩
  simp only [LinearEquiv.ofBijective_apply]
  rw [hf, hf,
    symPowerToPolynomial_symPower, binaryCoordinates_polynomialAction N _
    (isHomogeneous_symPowerToPolynomial N v)]

/-- The normalized binomial weights are symmetric under the index swap used for the adjoint. -/
theorem sqrt_factorial_ratio_mul_choose {N j k r : ℕ} (hj : j ≤ N) (hk : k ≤ N)
    (h1 : j ≤ k + r) (h2 : r ≤ j) (h3 : r ≤ N - k) :
    Real.sqrt (((N - j).factorial : ℝ) * j.factorial / ((N - k).factorial * k.factorial)) *
        (((N - k).choose r : ℝ) * (k.choose (j - r) : ℝ)) =
      Real.sqrt (((N - k).factorial : ℝ) * k.factorial / ((N - j).factorial * j.factorial)) *
        (((N - j).choose (k + r - j) : ℝ) * (j.choose (k - (k + r - j)) : ℝ)) := by
  set A : ℝ := ((N - j).factorial : ℝ) * j.factorial with hA
  set B : ℝ := ((N - k).factorial : ℝ) * k.factorial with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  rw [Nat.cast_choose ℝ h3, Nat.cast_choose ℝ (show j - r ≤ k by omega),
    Nat.cast_choose ℝ (show k + r - j ≤ N - j by omega),
    Nat.cast_choose ℝ (show k - (k + r - j) ≤ j by omega),
    show N - k - r = N - j - (k + r - j) by omega, show k - (j - r) = k + r - j by omega,
    show k - (k + r - j) = j - r by omega, show j - (j - r) = r by omega]
  have hsA : Real.sqrt (A / B) = Real.sqrt A / Real.sqrt B := Real.sqrt_div' A hB0.le
  have hsB : Real.sqrt (B / A) = Real.sqrt B / Real.sqrt A := Real.sqrt_div' B hA0.le
  rw [hsA, hsB]
  have hA1 : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA0).ne'
  have hB1 : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB0).ne'
  field_simp
  rw [Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le, hA, hB]
  ring


/-- The normalized binary-polynomial matrix commutes with the conjugate transpose. -/
theorem suTwoPolynomialMatrix_conjTranspose (N : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) :
    suTwoPolynomialMatrix N gᴴ = (suTwoPolynomialMatrix N g)ᴴ := by
  ext j k
  have hj : j.val ≤ N := Nat.lt_succ_iff.mp j.2
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.2
  rw [Matrix.conjTranspose_apply, suTwoPolynomialMatrix_eq_binaryCoefficient,
    suTwoPolynomialMatrix_eq_binaryCoefficient, binaryCoefficient, binaryCoefficient,
    Complex.star_def, map_mul, Complex.conj_ofReal, map_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Matrix.conjTranspose_apply, Complex.star_def, map_mul, map_pow, map_natCast]
  refine Finset.sum_nbij' (fun r => k.val + r - j.val) (fun s => j.val + s - k.val)
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc] at hr ⊢
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs ⊢
    omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    omega
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    omega
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    have key := sqrt_factorial_ratio_mul_choose (r := r) hj hk (by omega) (by omega) (by omega)
    rw [show k.val - (k.val + r - j.val) = j.val - r by omega] at key ⊢
    rw [show N - j.val - (k.val + r - j.val) = N - k.val - r by omega,
      show j.val + (k.val + r - j.val) - k.val = r by omega]
    have key' := congrArg (fun x : ℝ => (x : ℂ)) key
    push_cast at key'
    linear_combination (conj (g 0 0) ^ (N - k.val - r) * conj (g 0 1) ^ r *
      conj (g 1 0) ^ (k.val + r - j.val) * conj (g 1 1) ^ (j.val - r)) * key'

/-- Normalized monomials give a unitary matrix on SU(2).
Andrews–Askey–Roy, *Special Functions*, Lemma 9.13.1 and §9.15.
-/
theorem suTwoPolynomialMatrix_conjTranspose_mul (N : ℕ) (g : TauCeti.SU2) :
    (suTwoPolynomialMatrix N (g : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
        suTwoPolynomialMatrix N (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * g = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.2)
  rw [← suTwoPolynomialMatrix_conjTranspose, ← suTwoPolynomialMatrix_mul, hg,
    suTwoPolynomialMatrix_one]

/-- `(a-b+1)_b / b! = binom(a, b)` for natural `a, b`, including `b > a`. -/
theorem pochhammer_sub_add_one_div_factorial (a b : ℕ) :
    DLMF.Hypergeometric.pochhammer ((a : ℂ) - b + 1) b / b.factorial = a.choose b := by
  rw [DLMF.Hypergeometric.pochhammer, ← descPochhammer_eval_eq_ascPochhammer,
    descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  push_cast
  field_simp

/-- The continued Jacobi polynomial at the integer parameters of the `SU(2)` matrix
coefficients is a sum of products of binomial coefficients. -/
theorem jacobiExtended_binary (N j k : ℕ) (hk : k ≤ N) (x : ℂ) :
    DLMF.OrthogonalPolynomials.jacobiExtended ((k : ℂ) - j) ((N : ℂ) - j - k) j x =
      ((2 : ℂ) ^ j)⁻¹ * ∑ m ∈ Finset.range (j + 1),
        (k.choose m : ℂ) * ((N - k).choose (j - m) : ℂ) * (x - 1) ^ (j - m) * (x + 1) ^ m := by
  rw [DLMF.OrthogonalPolynomials.jacobiExtended_def]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show (k : ℂ) - j + j - m + 1 = (k : ℂ) - m + 1 by ring,
    show (N : ℂ) - j - k + m + 1 = ((N - k : ℕ) : ℂ) - ((j - m : ℕ) : ℂ) + 1 by
      push_cast [Nat.cast_sub hk, Nat.cast_sub hm']; ring,
    pochhammer_sub_add_one_div_factorial, pochhammer_sub_add_one_div_factorial]

/-- The power bookkeeping in the rotation matrix entries. -/
theorem rotation_term_zpow {s c : ℂ} (hs : s ≠ 0) (hc : c ≠ 0) {N j k r : ℕ} (hr1 : r ≤ j)
    (hr2 : r ≤ N - k) (hr3 : j ≤ k + r) (hk : k ≤ N) :
    (-1 : ℂ) ^ ((k : ℤ) - j) * s ^ ((k : ℤ) - j) * c ^ ((N : ℤ) - j - k) *
        ((-1) ^ r * s ^ (2 * r) * c ^ (2 * (j - r))) =
      c ^ (N - k - r) * s ^ r * (-s) ^ (k + r - j) * c ^ (j - r) := by
  have h1 : (-1 : ℂ) ^ ((k : ℤ) - j) * (-1) ^ r = (-1) ^ (k + r - j) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1
    push_cast [Nat.cast_sub hr3]
    ring
  have h2 : s ^ ((k : ℤ) - j) * s ^ (2 * r) = s ^ r * s ^ (k + r - j) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hs, ← zpow_add₀ hs]
    congr 1
    push_cast [Nat.cast_sub hr3]
    ring
  have h3 : c ^ ((N : ℤ) - j - k) * c ^ (2 * (j - r)) = c ^ (N - k - r) * c ^ (j - r) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hc, ← zpow_add₀ hc]
    congr 1
    push_cast [Nat.cast_sub hr1, Nat.cast_sub hk, Nat.cast_sub hr2]
    ring
  rw [neg_pow s]
  calc _ = ((-1 : ℂ) ^ ((k : ℤ) - j) * (-1) ^ r) * (s ^ ((k : ℤ) - j) * s ^ (2 * r)) *
        (c ^ ((N : ℤ) - j - k) * c ^ (2 * (j - r))) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

/-- Half-angle forms of `cos θ ∓ 1`. -/
theorem cos_sub_one_add_one (θ : ℝ) :
    (Real.cos θ : ℂ) - 1 = -2 * (Real.sin (θ / 2) : ℂ) ^ 2 ∧
      (Real.cos θ : ℂ) + 1 = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 := by
  have hcos := Real.cos_sq (θ / 2)
  have hsin := Real.sin_sq_add_cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hcos
  constructor
  · exact_mod_cast (by linarith : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2)
  · exact_mod_cast (by linarith : Real.cos θ + 1 = 2 * Real.cos (θ / 2) ^ 2)

/-- Reflection of a binomial-product sum onto the summation range of `binaryCoefficient`. -/
theorem sum_range_choose_mul_eq_sum_Icc (N j k : ℕ) (A B : ℂ) :
    ∑ m ∈ Finset.range (j + 1),
        (k.choose m : ℂ) * ((N - k).choose (j - m) : ℂ) * A ^ (j - m) * B ^ m =
      ∑ r ∈ Finset.Icc (j - k) (min j (N - k)), (k.choose (j - r) : ℂ) *
        ((N - k).choose (j - (j - r)) : ℂ) * A ^ (j - (j - r)) * B ^ (j - r) := by
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  symm
  refine Finset.sum_subset (fun r hr => ?_) fun r hr hr' => ?_
  · simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢
    omega
  · simp only [Finset.mem_Icc, Finset.mem_range, not_and_or, not_le] at hr hr'
    rcases hr' with h | h
    · rw [Nat.choose_eq_zero_of_lt (n := k) (by omega)]
      simp
    · rw [Nat.choose_eq_zero_of_lt (n := N - k) (by omega)]
      simp

/-- Jacobi-polynomial entries for the real rotation convention.
Andrews–Askey–Roy, *Special Functions*, §9.14.
Integer powers may be negative, so endpoints are excluded; `jacobiExtended` retains
the polynomial continuation at negative integer parameters. -/
theorem suTwoPolynomialMatrix_rotation (N : ℕ) (j k : Fin (N + 1))
    {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    suTwoPolynomialMatrix N
        !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
           (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] j k =
      (-1 : ℂ) ^ ((k.val : ℤ) - j.val) *
        (Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial /
          ((N - k.val).factorial * k.val.factorial)) : ℂ) *
        (Real.sin (θ / 2) : ℂ) ^ ((k.val : ℤ) - j.val) *
        (Real.cos (θ / 2) : ℂ) ^ ((N : ℤ) - j.val - k.val) *
        DLMF.OrthogonalPolynomials.jacobiExtended ((k.val : ℂ) - j.val)
          ((N : ℂ) - j.val - k.val) j.val (Real.cos θ : ℂ) := by
  have hk : k.val ≤ N := Nat.lt_succ_iff.mp k.2
  set s : ℂ := (Real.sin (θ / 2) : ℂ)
  set c : ℂ := (Real.cos (θ / 2) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith)).ne'
  have hc : c ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  obtain ⟨hm, hp⟩ := cos_sub_one_add_one θ
  rw [jacobiExtended_binary N j k hk, hm, hp, suTwoPolynomialMatrix_eq_binaryCoefficient,
    binaryCoefficient]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [sum_range_choose_mul_eq_sum_Icc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [Finset.mem_Icc] at hr
  have key := rotation_term_zpow hs hc (N := N) (j := j.val) (k := k.val) (r := r)
    (by omega) (by omega) (by omega) hk
  have hpow : ((2 : ℂ) ^ j.val)⁻¹ * ((k.val.choose (j.val - r) : ℂ) * ((N - k.val).choose r : ℂ) *
      (-2 * s ^ 2) ^ r * (2 * c ^ 2) ^ (j.val - r)) =
      (k.val.choose (j.val - r) : ℂ) * ((N - k.val).choose r : ℂ) *
        ((-1) ^ r * s ^ (2 * r) * c ^ (2 * (j.val - r))) := by
    have h2 : (2 : ℂ) ^ j.val = 2 ^ r * 2 ^ (j.val - r) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h2, mul_pow, mul_pow, pow_mul, pow_mul, neg_pow]
    field_simp
  simp only [show j.val - (j.val - r) = r by omega]
  rw [hpow]
  linear_combination (-((Real.sqrt (((N - j.val).factorial : ℝ) * j.val.factorial /
      ((N - k.val).factorial * k.val.factorial)) : ℂ) * ((N - k.val).choose r : ℂ) *
      (k.val.choose (j.val - r) : ℂ))) * key

/-- The central sign is the parity of the homogeneous degree; this is the criterion
for descent through SU(2) → SO(3). Andrews–Askey–Roy, *Special Functions*, §9.16.
-/
theorem suTwoPolynomialMatrix_neg_one (N : ℕ) :
    suTwoPolynomialMatrix N (-1) = (-1 : ℂ) ^ N • (1 : Matrix _ _ ℂ) := by
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun _ => -1 := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_neg]
  rw [h, suTwoPolynomialMatrix_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, ← pow_add, Nat.sub_add_cancel
    (Nat.lt_succ_iff.mp j.2)]


/-- The central element `-1` of `SU(2)`. -/
@[expose]
def suTwoNegOne : TauCeti.SU2 :=
  ⟨-1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr
    (by rw [star_neg, star_one, neg_mul_neg, one_mul]), by simp [Matrix.det_neg]⟩⟩

/-- The matrix of `suTwoNegOne`. -/
theorem coe_suTwoNegOne : (suTwoNegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl

/-- The central element `-1` acts on `Symᴺ(ℂ²)` by the sign `(-1)ᴺ`. -/
theorem symPower_suTwoNegOne (N : ℕ) :
    TauCeti.SU2.symPower N suTwoNegOne = (-1 : ℂ) ^ N • LinearMap.id := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin N) (Fin 2 → ℂ)) fun v => ?_
  rw [TauCeti.SU2.symPower_apply_tprod, coe_suTwoNegOne]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, LinearMap.smul_apply, LinearMap.id_apply]
  have := (SymmetricPower.tprod ℂ (ι := Fin N) (M := Fin 2 → ℂ)).map_smul_univ
    (fun _ => (-1 : ℂ)) v
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this

/-- A symmetric-power representation descends to SO(3) precisely in even degree.
Andrews–Askey–Roy, *Special Functions*, §9.16, pp. 476–478.
The quotient map is TauCeti's canonical adjoint cover. -/
theorem exists_representation_soThree_comp_toSO3_iff_even (N : ℕ) :
    (∃ ρ : Representation ℂ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (Sym[ℂ]^N(Fin 2 → ℂ)),
      ∀ g : TauCeti.SU2, ρ (TauCeti.SU2.toSO3 g) = TauCeti.SU2.symPower N g) ↔ Even N := by
  constructor
  · rintro ⟨ρ, hρ⟩
    have h1 : TauCeti.SU2.toSO3 suTwoNegOne = 1 :=
      (TauCeti.SU2.toSO3_eq_one_iff _).mpr (Or.inr rfl)
    have h2 := hρ suTwoNegOne
    rw [h1, map_one, symPower_suTwoNegOne] at h2
    have : Nontrivial (Sym[ℂ]^N(Fin 2 → ℂ)) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [TauCeti.SU2.finrank_symPower]; omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : Sym[ℂ]^N(Fin 2 → ℂ))
    have h3 := congrArg (fun f : Module.End ℂ _ => f v) h2
    simp only [one_apply_eq_self, LinearMap.smul_apply, LinearMap.id_apply] at h3
    have h5 : ((-1 : ℂ) ^ N - 1) • v = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h3.symm
    have h4 : (-1 : ℂ) ^ N = 1 := by
      rcases smul_eq_zero.mp h5 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hv
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h4
  · intro hN
    have hker : TauCeti.SU2.toSO3.ker ≤ (TauCeti.SU2.symPower N).ker := by
      intro g hg
      rw [MonoidHom.mem_ker]
      rcases (TauCeti.SU2.toSO3_eq_one_iff g).mp hg with h | h
      · rw [show g = 1 from Subtype.ext h, map_one]
      · rw [show g = suTwoNegOne from Subtype.ext h, symPower_suTwoNegOne, hN.neg_one_pow,
          one_smul]
        rfl
    refine ⟨(QuotientGroup.lift _ (TauCeti.SU2.symPower N) hker).comp
      TauCeti.SU2.quotientKerToSO3.symm.toMulEquiv.toMonoidHom, fun g => ?_⟩
    have : TauCeti.SU2.quotientKerToSO3.symm.toMulEquiv (TauCeti.SU2.toSO3 g) =
        (g : TauCeti.SU2 ⧸ TauCeti.SU2.toSO3.ker) :=
      (ContinuousMulEquiv.symm_apply_eq _).mpr (TauCeti.SU2.quotientKerToSO3_mk g).symm
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, QuotientGroup.lift_mk]

/-- The even binary representation is the degree-k complex spherical-harmonic model.
Andrews–Askey–Roy, *Special Functions*, §9.16, pp. 476–478.
The action on a harmonic polynomial is pullback by the
inverse real rotation; the identity is given by evaluation at every real point. -/
theorem exists_equiv_symPower_harmonicSubmodule (k : ℕ) :
    ∃ e : Sym[ℂ]^(2 * k)(Fin 2 → ℂ) ≃ₗ[ℂ]
      MvPolynomial.harmonicSubmodule (Fin 3) ℂ k,
      ∀ (g : TauCeti.SU2) (v : Sym[ℂ]^(2 * k)(Fin 2 → ℂ)) (x : Fin 3 → ℝ),
        MvPolynomial.eval (fun i => (x i : ℂ))
          (e (TauCeti.SU2.symPower (2 * k) g v) : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.eval (fun i =>
          (((TauCeti.SU2.toSO3 g)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).val.mulVec
            x i : ℂ)) (e v : MvPolynomial (Fin 3) ℂ) := by
  sorry

end DLMF.SphericalHarmonics
