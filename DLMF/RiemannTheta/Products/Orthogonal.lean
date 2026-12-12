/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.RiemannTheta.Products.Lattice
import DLMF.RiemannTheta.Basic.Characteristics
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Orthogonal changes of the Riemann theta lattice

The characteristic product under an orthogonal matrix is first expressed as one
sum over the rotated integer lattice. Its cosets give the outer indexing set.
For an integer matrix, the finite sum of characters of the representatives is
zero unless the matrix lies in the rotated lattice. The surviving coefficient
is the cardinality of the representative set, equal to the row cardinality
raised to the genus. The ordinary theta identity follows by setting both
characteristics to zero.
-/

public noncomputable section

open Complex Matrix Finset
open scoped Real Classical

namespace DLMF.RiemannTheta.OrthogonalProducts

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Embed integer matrices entrywise into real matrices. -/
private abbrev integerMatrix (M : Matrix ι κ ℤ) : Matrix ι κ ℝ := M.map Int.cast

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- The real embedding of integer matrices is injective. -/
private theorem injective_integerMatrix :
    Function.Injective (integerMatrix : Matrix ι κ ℤ → Matrix ι κ ℝ) := by
  intro M N h
  ext i j
  have he := congrFun (congrFun h i) j
  exact Int.cast_injective (α := ℝ) he

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Embedding integer matrices commutes with addition. -/
private theorem integerMatrix_add (M N : Matrix ι κ ℤ) :
    integerMatrix (M + N) = integerMatrix M + integerMatrix N := by
  ext i j
  simp [integerMatrix]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Embedding integer matrices commutes with subtraction. -/
private theorem integerMatrix_sub (M N : Matrix ι κ ℤ) :
    integerMatrix (M - N) = integerMatrix M - integerMatrix N := by
  ext i j
  simp [integerMatrix]

omit [Fintype ι] [DecidableEq κ] in
/-- The rotated lattice contains zero. -/
private theorem mem_riemannKSet_zero (T : Matrix κ κ ℝ) :
    (0 : Matrix ι κ ℝ) ∈ riemannKSet ι T := by
  exact ⟨0, by simp⟩

omit [Fintype ι] [DecidableEq κ] in
/-- The rotated lattice is closed under addition. -/
private theorem mem_riemannKSet_add {T : Matrix κ κ ℝ} {M N : Matrix ι κ ℝ}
    (hM : M ∈ riemannKSet ι T) (hN : N ∈ riemannKSet ι T) : M + N ∈ riemannKSet ι T := by
  obtain ⟨a, rfl⟩ := hM
  obtain ⟨b, rfl⟩ := hN
  refine ⟨a + b, ?_⟩
  change _ = integerMatrix (a + b) * T
  rw [integerMatrix_add, Matrix.add_mul]

omit [Fintype ι] [DecidableEq κ] in
/-- The rotated lattice is closed under subtraction. -/
private theorem mem_riemannKSet_sub {T : Matrix κ κ ℝ} {M N : Matrix ι κ ℝ}
    (hM : M ∈ riemannKSet ι T) (hN : N ∈ riemannKSet ι T) : M - N ∈ riemannKSet ι T := by
  obtain ⟨a, rfl⟩ := hM
  obtain ⟨b, rfl⟩ := hN
  refine ⟨a - b, ?_⟩
  change _ = integerMatrix (a - b) * T
  rw [integerMatrix_sub, Matrix.sub_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- A real matrix is integral exactly when each entry is integral. -/
private theorem isIntegerMatrix_iff_entries (M : Matrix ι κ ℝ) :
    IsIntegerMatrix M ↔ ∀ i j, ∃ n : ℤ, M i j = (n : ℝ) := by
  constructor
  · rintro ⟨N, rfl⟩ i j
    exact ⟨N i j, rfl⟩
  · intro h
    choose N hN using h
    exact ⟨N, Matrix.ext hN⟩

omit [Fintype ι] [DecidableEq κ] in
/-- Membership in the rotated lattice can be tested row by row. -/
private theorem mem_riemannKSet_iff_rows (T : Matrix κ κ ℝ) (M : Matrix ι κ ℝ) :
    M ∈ riemannKSet ι T ↔ ∀ i, (fun j => M i j) ∈ riemannDSet T := by
  constructor
  · rintro ⟨N, rfl⟩ i
    refine ⟨fun j => N i j, funext fun j => ?_⟩
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · intro h
    choose N hN using h
    refine ⟨fun i j => N i j, Matrix.ext fun i j => ?_⟩
    have he := congrFun (hN i) j
    change M i j = ∑ k, (N i k : ℝ) * T k j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using he

/-- Class of a matrix row modulo the common lattice. -/
private def rowClass (T : Matrix κ κ ℝ) (M : riemannKSet ι T) (i : ι) :
    Quotient (riemannDSetoid T) :=
  Quotient.mk _ ⟨fun j => M.val i j, (mem_riemannKSet_iff_rows T M.val).mp M.property i⟩

/-- Associate to a matrix class its tuple of row classes. -/
private def rowClasses (T : Matrix κ κ ℝ) :
    riemannK ι T → (ι → Quotient (riemannDSetoid T)) :=
  Quotient.lift (rowClass T) (by
    intro M N h
    funext i
    apply Quotient.sound
    change IsIntegerMatrix (M.val - N.val) at h
    obtain ⟨A, hA⟩ := h
    exact ⟨fun j => A i j, funext fun j => congrFun (congrFun hA i) j⟩)

omit [Fintype ι] [DecidableEq κ] in
/-- Row classes determine a matrix class bijectively. -/
private theorem rowClasses_bijective (T : Matrix κ κ ℝ) :
    Function.Bijective (rowClasses (ι := ι) T) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro M N he
    apply Quotient.sound
    change IsIntegerMatrix (M.val - N.val)
    rw [isIntegerMatrix_iff_entries]
    intro i j
    have h := Quotient.exact (congrFun he i)
    change ∃ a : κ → ℤ, (fun j => M.val i j) - (fun j => N.val i j) =
      fun j => (a j : ℝ) at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a j, congrFun ha j⟩
  · intro q
    let M : Matrix ι κ ℝ := fun i j => (q i).out.val j
    have hM : M ∈ riemannKSet ι T :=
      (mem_riemannKSet_iff_rows T M).mpr fun i => (q i).out.property
    refine ⟨Quotient.mk _ ⟨M, hM⟩, funext fun i => ?_⟩
    change rowClass T ⟨M, hM⟩ i = q i
    exact Quotient.out_eq (q i)

omit [DecidableEq κ] in
/-- The number of coset representatives is the row index raised to the number of rows. -/
private theorem card_representatives {T : Matrix κ κ ℝ} {R : Finset (Matrix ι κ ℝ)}
    (hR : IsRiemannKRepresentatives T R) : R.card = riemannD T ^ Fintype.card ι := by
  obtain ⟨hr, hq⟩ := hR
  let e := Equiv.ofBijective _ hq
  let f := Equiv.ofBijective (rowClasses (ι := ι) T) (rowClasses_bijective T)
  have he := Nat.card_congr (e.trans f)
  rw [Nat.card_eq_fintype_card (α := R), Fintype.card_coe, Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι), ← riemannD_def] at he
  exact he

/-- Identify the integer matrices with their rotated lattice. -/
private def rotationEquiv {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1) :
    Matrix ι κ ℤ ≃ riemannKSet ι T :=
  Equiv.ofBijective (fun M => ⟨integerMatrix M * T, ⟨M, rfl⟩⟩) (by
    constructor
    · intro M N h
      have he := congrArg (fun X : riemannKSet ι T => X.val * Tᵀ) h
      have he' : (integerMatrix M * T) * Tᵀ = (integerMatrix N * T) * Tᵀ := he
      simp only [Matrix.mul_assoc, hT, Matrix.mul_one] at he'
      exact injective_integerMatrix he'
    · rintro ⟨M, N, rfl⟩
      exact ⟨N, rfl⟩)

/-- Matrices in the intersection of the two integer lattices. -/
private abbrev commonIntegerMatrix (T : Matrix κ κ ℝ) :=
  {M : Matrix ι κ ℤ // integerMatrix M ∈ riemannKSet ι T}

/-- Parametrize the rotated lattice by cosets of the common lattice. -/
private def latticeCosetEquiv {T : Matrix κ κ ℝ} {R : Finset (Matrix ι κ ℝ)}
    (hR : IsRiemannKRepresentatives T R) :
    R × commonIntegerMatrix (ι := ι) T ≃ riemannKSet ι T := by
  let hr := hR.choose
  have hinj := hR.choose_spec.1
  have hsurj := hR.choose_spec.2
  refine Equiv.ofBijective
    (fun p => ⟨integerMatrix p.2.val + p.1.val,
      mem_riemannKSet_add p.2.property (hr _ p.1.property)⟩) ?_
  constructor
  · intro p q h
    have he : integerMatrix p.2.val + p.1.val = integerMatrix q.2.val + q.1.val :=
      congrArg Subtype.val h
    have hA : p.1 = q.1 := by
      apply hinj
      apply Quotient.sound
      change IsIntegerMatrix (p.1.val - q.1.val)
      refine ⟨q.2.val - p.2.val, ?_⟩
      change p.1.val - q.1.val = integerMatrix (q.2.val - p.2.val)
      rw [integerMatrix_sub]
      apply (eq_sub_iff_add_eq).mpr
      calc
        _ = (integerMatrix p.2.val + p.1.val) - q.1.val := by abel
        _ = (integerMatrix q.2.val + q.1.val) - q.1.val := congrArg (· - q.1.val) he
        _ = _ := add_sub_cancel_right _ _
    apply Prod.ext hA
    apply Subtype.ext
    apply injective_integerMatrix
    rw [hA] at he
    exact add_right_cancel he
  · intro X
    obtain ⟨A, hA⟩ := hsurj (Quotient.mk _ X)
    have hD := Quotient.exact hA.symm
    change IsIntegerMatrix (X.val - A.val) at hD
    obtain ⟨M, hM⟩ := hD
    change X.val - A.val = integerMatrix M at hM
    have hK : integerMatrix M ∈ riemannKSet ι T := by
      rw [← hM]
      exact mem_riemannKSet_sub X.property (hr _ A.property)
    refine ⟨(A, ⟨M, hK⟩), Subtype.ext ?_⟩
    change integerMatrix M + A.val = X.val
    rw [← hM, sub_add_cancel]

/-- Trace pairing of two rectangular matrices. -/
private def tracePair {K : Type*} [NonUnitalNonAssocSemiring K] (M N : Matrix ι κ K) : K :=
  Matrix.trace (Mᵀ * N)

omit [DecidableEq κ] in
/-- Express the trace pairing as a sum of entrywise products. -/
private theorem tracePair_eq_sum {K : Type*} [NonUnitalNonAssocSemiring K] (M N : Matrix ι κ K) :
    tracePair M N = ∑ j, ∑ i, M i j * N i j := by
  simp [tracePair, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Common right multiplication by an orthogonal matrix preserves the trace pairing. -/
private theorem tracePair_mul_right {K : Type*} [CommSemiring K] (M N : Matrix ι κ K)
    {T : Matrix κ κ K} (hT : T * Tᵀ = 1) :
    tracePair (M * T) (N * T) = tracePair M N := by
  unfold tracePair
  rw [Matrix.transpose_mul]
  calc
    _ = Matrix.trace (Tᵀ * ((Mᵀ * N) * T)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (((Mᵀ * N) * T) * Tᵀ) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc, hT, Matrix.mul_one]

omit [DecidableEq κ] in
/-- Transfer a right matrix factor across the trace pairing by transposing it. -/
private theorem tracePair_mul_transpose (M N : Matrix ι κ ℝ) (T : Matrix κ κ ℝ) :
    tracePair M (N * T) = tracePair (M * Tᵀ) N := by
  rw [tracePair, tracePair, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- Additivity of the trace pairing in the second argument. -/
private theorem tracePair_add_right {K : Type*} [NonUnitalNonAssocSemiring K] (M N P :
  Matrix ι κ K) :
    tracePair M (N + P) = tracePair M N + tracePair M P := by
  simp only [tracePair, Matrix.mul_add, Matrix.trace_add]

omit [DecidableEq κ] in
/-- Subtraction in the second argument of the trace pairing. -/
private theorem tracePair_sub_right (M N P : Matrix ι κ ℝ) :
    tracePair M (N - P) = tracePair M N - tracePair M P := by
  simp only [tracePair, Matrix.mul_sub, Matrix.trace_sub]

omit [DecidableEq κ] in
/-- The trace pairing of integer matrices is integral. -/
private theorem tracePair_integer (M N : Matrix ι κ ℤ) :
    tracePair (integerMatrix M) (integerMatrix N) = (tracePair M N : ℤ) := by
  simp only [tracePair_eq_sum, integerMatrix, Matrix.map_apply]
  push_cast
  rfl

omit [DecidableEq κ] in
/-- The complex trace pairing extends the real pairing. -/
private theorem complexTracePair_ofReal (M N : Matrix ι κ ℝ) :
    tracePair (realMatrixToComplex M) (realMatrixToComplex N) = ((tracePair M N : ℝ) : ℂ) := by
  simp only [tracePair_eq_sum, Matrix.map_apply]
  push_cast
  rfl


/-- Exponential character associated with the trace pairing. -/
private def latticeCharacter (M B : Matrix ι κ ℝ) : ℂ :=
  cexp (2 * π * I * (tracePair M B : ℝ))

/-- The exponential of 2πia equals one for real a exactly when a is integral. -/
private theorem exp_real_eq_one_iff {a : ℝ} :
    cexp (2 * π * I * (a : ℂ)) = 1 ↔ ∃ n : ℤ, a = n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hc : (a : ℂ) = (n : ℂ) := by
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero)
        (hn.trans (mul_comm _ _))
    exact ⟨n, by exact_mod_cast hc⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

omit [DecidableEq κ] in
/-- Translation in the second argument factors the lattice character. -/
private theorem latticeCharacter_add (M U V : Matrix ι κ ℝ) :
    latticeCharacter M (U + V) = latticeCharacter M U * latticeCharacter M V := by
  rw [latticeCharacter, tracePair_add_right]
  push_cast
  rw [mul_add, Complex.exp_add]
  rfl

omit [DecidableEq κ] in
/-- The character of an integer matrix is independent of the chosen representative. -/
private theorem latticeCharacter_congr (M : Matrix ι κ ℤ) {U V : Matrix ι κ ℝ}
    (h : IsIntegerMatrix (U - V)) :
    latticeCharacter (integerMatrix M) U = latticeCharacter (integerMatrix M) V := by
  obtain ⟨N, hN⟩ := h
  have h₁ : latticeCharacter (integerMatrix M) (U - V) = 1 := by
    change U - V = integerMatrix N at hN
    rw [latticeCharacter, hN, tracePair_integer]
    exact exp_real_eq_one_iff.mpr ⟨tracePair M N, rfl⟩
  conv_lhs => rw [show U = (U - V) + V by abel,
    latticeCharacter_add, h₁, one_mul]

/-- Triviality of the character on the indicated lattice. -/
private theorem latticeCharacter_eq_one_of_mem {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    {M B : Matrix ι κ ℝ} (hM : M ∈ riemannKSet ι T) (hB : B ∈ riemannKSet ι T) :
    latticeCharacter M B = 1 := by
  obtain ⟨N, hN⟩ := hM
  obtain ⟨L, hL⟩ := hB
  change M = integerMatrix N * T at hN
  change B = integerMatrix L * T at hL
  rw [latticeCharacter, hN, hL, tracePair_mul_right _ _ hT, tracePair_integer]
  exact exp_real_eq_one_iff.mpr ⟨tracePair N L, rfl⟩

/-- Pairing with a matrix unit extracts its corresponding entry. -/
private theorem tracePair_single (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    tracePair M (integerMatrix (Matrix.single i j (1 : ℤ))) = M i j := by
  classical
  rw [tracePair_eq_sum, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [integerMatrix, Matrix.map_apply]
    · intro a _ ha
      simp [integerMatrix, Matrix.map_apply, Matrix.single_apply_of_row_ne ha.symm]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro a _
    simp [integerMatrix, Matrix.map_apply, Matrix.single_apply_of_col_ne _ _ hb.symm]
  · simp

/-- An element outside the dual lattice admits a character value different from one. -/
private theorem exists_latticeCharacter_ne_one {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    (M : Matrix ι κ ℤ) (hM : integerMatrix M ∉ riemannKSet ι T) :
    ∃ B ∈ riemannKSet ι T, latticeCharacter (integerMatrix M) B ≠ 1 := by
  classical
  have hT' : Tᵀ * T = 1 := mul_eq_one_comm.mp hT
  have h : ¬IsIntegerMatrix (integerMatrix M * Tᵀ) := by
    rintro ⟨N, hN⟩
    apply hM
    refine ⟨N, ?_⟩
    change integerMatrix M * Tᵀ = integerMatrix N at hN
    change integerMatrix M = integerMatrix N * T
    rw [← hN, Matrix.mul_assoc, hT', Matrix.mul_one]
  rw [isIntegerMatrix_iff_entries] at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  let N := Matrix.single i j (1 : ℤ)
  refine ⟨integerMatrix N * T, ⟨N, rfl⟩, ?_⟩
  rw [latticeCharacter, tracePair_mul_transpose, tracePair_single]
  intro he
  obtain ⟨n, hn⟩ := exp_real_eq_one_iff.mp he
  exact hij n hn

/-- Translation of classes in the lattice quotient. -/
private def latticeTranslate {T : Matrix κ κ ℝ} (W : riemannKSet ι T) :
    riemannK ι T ≃ riemannK ι T :=
  Quotient.congr
    { toFun := fun V => ⟨V.val + W.val, mem_riemannKSet_add V.property W.property⟩
      invFun := fun V => ⟨V.val - W.val, mem_riemannKSet_sub V.property W.property⟩
      left_inv := fun V => Subtype.ext (add_sub_cancel_right V.val W.val)
      right_inv := fun V => Subtype.ext (sub_add_cancel V.val W.val) }
    (by
      intro U V
      change IsIntegerMatrix (U.val - V.val) ↔ IsIntegerMatrix
        ((U.val + W.val) - (V.val + W.val))
      rw [show (U.val + W.val) - (V.val + W.val) = U.val - V.val by abel])

/-- Orthogonality sum of the lattice character over representatives. -/
private theorem sum_latticeCharacter {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    {R : Finset (Matrix ι κ ℝ)} (hR : IsRiemannKRepresentatives T R)
    (M : Matrix ι κ ℤ) :
    ∑ B ∈ R, latticeCharacter (integerMatrix M) B =
      if integerMatrix M ∈ riemannKSet ι T then (R.card : ℂ) else 0 := by
  classical
  by_cases hM : integerMatrix M ∈ riemannKSet ι T
  · rw [ite_eq_left hM]
    calc
      _ = ∑ _ ∈ R, (1 : ℂ) := sum_congr rfl fun B hB =>
        latticeCharacter_eq_one_of_mem hT hM (hR.choose B hB)
      _ = _ := by simp
  rw [ite_eq_right hM]
  obtain ⟨W, hW, hW'⟩ := exists_latticeCharacter_ne_one hT M hM
  let e : R ≃ riemannK ι T := Equiv.ofBijective _ hR.choose_spec
  let s : R ≃ R := e.trans ((latticeTranslate ⟨W, hW⟩).trans e.symm)
  have he (B : R) : e (s B) = latticeTranslate ⟨W, hW⟩ (e B) := by simp [s]
  have hχ (B : R) : latticeCharacter (integerMatrix M) (s B).val =
      latticeCharacter (integerMatrix M) B.val * latticeCharacter (integerMatrix M) W := by
    have h := Quotient.exact (he B)
    change IsIntegerMatrix ((s B).val - (B.val + W)) at h
    rw [latticeCharacter_congr M h, latticeCharacter_add]
  rw [← Finset.sum_attach]
  let S := ∑ B : R, latticeCharacter (integerMatrix M) B.val
  change S = 0
  have hsum : S * latticeCharacter (integerMatrix M) W = S := by
    change (∑ B : R, latticeCharacter (integerMatrix M) B.val) *
      latticeCharacter (integerMatrix M) W = _
    rw [Finset.sum_mul]
    simp_rw [← hχ]
    exact s.sum_comp (fun B : R => latticeCharacter (integerMatrix M) B.val)
  have hz : S * (latticeCharacter (integerMatrix M) W - 1) = 0 := by
    linear_combination hsum
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hW')


omit [DecidableEq κ] in
/-- Additivity of the trace pairing in the first argument. -/
private theorem tracePair_add_left {K : Type*} [NonUnitalNonAssocSemiring K] (M N P :
  Matrix ι κ K) :
    tracePair (M + N) P = tracePair M P + tracePair N P := by
  simp only [tracePair, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

omit [DecidableEq κ] in
/-- Symmetry of the trace pairing. -/
private theorem tracePair_comm {K : Type*} [CommSemiring K]
    (M N : Matrix ι κ K) : tracePair M N = tracePair N M := by
  simp [tracePair_eq_sum, mul_comm]

omit [DecidableEq κ] in
/-- Addition in the first argument multiplies lattice characters. -/
private theorem latticeCharacter_add_left (M U V : Matrix ι κ ℝ) :
    latticeCharacter (M + U) V = latticeCharacter M V * latticeCharacter U V := by
  rw [latticeCharacter, tracePair_add_left]
  push_cast
  rw [mul_add, Complex.exp_add]
  rfl

/-- Quadratic and linear phase for the product of theta functions. -/
private def matrixPhase (Ω : Matrix ι ι ℂ) (U V : Matrix ι κ ℂ) : ℂ :=
  (1 / 2 : ℂ) * tracePair U (Ω * U) + tracePair U V

omit [DecidableEq κ] in
/-- Decompose the matrix phase into column phases. -/
private theorem matrixPhase_eq_sum (Ω : Matrix ι ι ℂ) (U V : Matrix ι κ ℂ) :
    matrixPhase Ω U V = ∑ j, ((1 / 2 : ℂ) * ((fun i => U i j) ⬝ᵥ (Ω *ᵥ fun i => U i j)) +
      (fun i => U i j) ⬝ᵥ fun i => V i j) := by
  simp only [matrixPhase, tracePair_eq_sum, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- Simultaneous orthogonal rotation preserves the matrix phase. -/
private theorem matrixPhase_rotate (Ω : Matrix ι ι ℂ) (U V : Matrix ι κ ℂ)
    {T : Matrix κ κ ℂ} (hT : T * Tᵀ = 1) :
    matrixPhase Ω (U * T) (V * T) = matrixPhase Ω U V := by
  rw [matrixPhase, matrixPhase, ← Matrix.mul_assoc Ω U T, tracePair_mul_right _ _ hT,
    tracePair_mul_right _ _ hT]

/-- Single matrix summand of the theta product. -/
private def matrixThetaTerm (Ω : Matrix ι ι ℂ) (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ)
    (M : Matrix ι κ ℝ) : ℂ :=
  cexp (2 * π * I * matrixPhase Ω (realMatrixToComplex (M + C)) (Z + realMatrixToComplex D))

/-- Product of the theta functions indexed by columns. -/
private def thetaProduct (Ω : Matrix ι ι ℂ) (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) : ℂ :=
  ∏ j, riemannThetaChar (fun i => C i j) (fun i => D i j) (fun i => Z i j) Ω

/-- Identify an integer matrix with its family of columns. -/
private def columnsEquiv : Matrix ι κ ℤ ≃ (κ → ι → ℤ) where
  toFun M j i := M i j
  invFun C i j := C j i
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Coordinates of a column under the matrix equivalence. -/
private theorem columnsEquiv_apply (M : Matrix ι κ ℤ) (j : κ) (i : ι) :
    columnsEquiv M j i = M i j := rfl

omit [DecidableEq κ] in
/-- Combine the product of characteristic summands into one matrix summand. -/
private theorem prod_charTerm_eq (Ω : Matrix ι ι ℂ) (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ)
    (M : Matrix ι κ ℤ) :
    ∏ j, riemannThetaCharTerm (fun i => C i j) (fun i => D i j) (fun i => Z i j)
      Ω (columnsEquiv M j) = matrixThetaTerm Ω C D Z (integerMatrix M) := by
  rw [matrixThetaTerm, matrixPhase_eq_sum, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [riemannThetaCharTerm, columnsEquiv_apply, integerMatrix, Matrix.map_apply,
    Matrix.add_apply, Complex.ofReal_add, Complex.ofReal_intCast]

omit [DecidableEq κ] in
/-- The matrix series sums to the theta product. -/
private theorem hasSum_thetaProduct {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) :
    HasSum (fun M : Matrix ι κ ℤ => matrixThetaTerm Ω C D Z (integerMatrix M))
      (thetaProduct Ω C D Z) := by
  let f (j : κ) := riemannThetaCharTerm (fun i => C i j) (fun i => D i j) (fun i => Z i j) Ω
  have hn (j : κ) : Summable fun a => ‖f j a‖ :=
    summable_norm_riemannThetaCharTerm _ _ _ hΩ
  have h := TauCeti.hasSum_prod_of_summable_norm (fun j => (hn j).of_norm.hasSum) hn
  have hs := (columnsEquiv : Matrix ι κ ℤ ≃ (κ → ι → ℤ)).hasSum_iff.mpr h
  change HasSum _ (∏ j, ∑' a : ι → ℤ, f j a)
  convert hs using 1
  funext M
  exact (prod_charTerm_eq Ω C D Z M).symm

/-- Complexification preserves the orthogonality identity. -/
private theorem complexRotation_orthogonal {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1) :
    realMatrixToComplex T * (realMatrixToComplex T)ᵀ = 1 := by
  have h := congrArg Complex.ofRealHom.mapMatrix hT
  rw [map_mul, map_one] at h
  exact h

/-- Complexification preserves matrix multiplication. -/
private theorem realMatrixToComplex_mul {m n o : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n o ℝ) :
    realMatrixToComplex (A * B) = realMatrixToComplex A * realMatrixToComplex B :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Complexification preserves matrix addition. -/
private theorem realMatrixToComplex_add {m n : Type*} (A B : Matrix m n ℝ) :
    realMatrixToComplex (A + B) = realMatrixToComplex A + realMatrixToComplex B := by
  ext i j
  simp [Matrix.map_apply]

/-- Transfer the rotation of theta characteristics to the summation matrix. -/
private theorem thetaTerm_rotate (Ω : Matrix ι ι ℂ) {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) (M : Matrix ι κ ℤ) :
    matrixThetaTerm Ω (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ) (integerMatrix M) =
      matrixThetaTerm Ω C D Z (integerMatrix M * T) := by
  let U := realMatrixToComplex T
  have hU : U * Uᵀ = 1 := complexRotation_orthogonal hT
  have hU' : Uᵀ * (Uᵀ)ᵀ = 1 := by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hU
  have hA : realMatrixToComplex (integerMatrix M + C * Tᵀ) =
      realMatrixToComplex (integerMatrix M * T + C) * Uᵀ := by
    rw [realMatrixToComplex_add, realMatrixToComplex_add, realMatrixToComplex_mul,
      realMatrixToComplex_mul, Matrix.add_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    rfl
  have hB : Z * Uᵀ + realMatrixToComplex (D * Tᵀ) = (Z + realMatrixToComplex D) * Uᵀ := by
    rw [realMatrixToComplex_mul, Matrix.add_mul]
    rfl
  rw [matrixThetaTerm, matrixThetaTerm, hA, hB, matrixPhase_rotate _ _ _ hU']

/-- Phase correcting a shift of the theta characteristics. -/
private def correctionPhase (B C : Matrix ι κ ℝ) : ℂ :=
  cexp (-2 * π * I * (tracePair B C : ℝ))

/-- Relate a translated summand to the original by the correction phase. -/
private theorem thetaTerm_shift (Ω : Matrix ι ι ℂ) {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    {A B : Matrix ι κ ℝ} (hA : A ∈ riemannKSet ι T) (hB : B ∈ riemannKSet ι T)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) (M : Matrix ι κ ℤ) :
    correctionPhase B C * matrixThetaTerm Ω (A + C) (B + D) Z (integerMatrix M) =
      matrixThetaTerm Ω C D Z (integerMatrix M + A) * latticeCharacter (integerMatrix M) B := by
  have h₁ : latticeCharacter (integerMatrix M + A) B = latticeCharacter (integerMatrix M) B := by
    rw [latticeCharacter_add_left, latticeCharacter_eq_one_of_mem hT hA hB, mul_one]
  rw [← h₁, correctionPhase, matrixThetaTerm, matrixThetaTerm, latticeCharacter,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [← add_assoc, realMatrixToComplex_add B D,
    show Z + (realMatrixToComplex B + realMatrixToComplex D) =
      (Z + realMatrixToComplex D) + realMatrixToComplex B by abel,
    matrixPhase, matrixPhase, tracePair_add_right]
  have hp : tracePair (realMatrixToComplex (integerMatrix M + A + C)) (realMatrixToComplex B) =
      ((tracePair (integerMatrix M + A) B : ℝ) : ℂ) + ((tracePair B C : ℝ) : ℂ) := by
    rw [realMatrixToComplex_add (integerMatrix M + A) C, tracePair_add_left,
      complexTracePair_ofReal, complexTracePair_ofReal, tracePair_comm C B]
  rw [hp]
  ring


/-- Sum the corrected theta terms using character orthogonality. -/
private theorem sum_thetaCorrection {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι)
    {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1) {R : Finset (Matrix ι κ ℝ)}
    (hR : IsRiemannKRepresentatives T R) {A : Matrix ι κ ℝ} (hA : A ∈ R)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) :
    ∑ B ∈ R, correctionPhase B C * thetaProduct Ω (A + C) (B + D) Z =
      (R.card : ℂ) * ∑' M : commonIntegerMatrix T, matrixThetaTerm Ω C D Z (integerMatrix
        M.val + A) := by
  let F (M : Matrix ι κ ℤ) := matrixThetaTerm Ω C D Z (integerMatrix M + A)
  have hs (B : Matrix ι κ ℝ) (hB : B ∈ R) :
      HasSum (fun M => F M * latticeCharacter (integerMatrix M) B)
        (correctionPhase B C * thetaProduct Ω (A + C) (B + D) Z) := by
    simpa only [F, thetaTerm_shift Ω hT (hR.choose A hA) (hR.choose B hB) C D Z] using
      (hasSum_thetaProduct hΩ (A + C) (B + D) Z).mul_left (correctionPhase B C)
  calc
    _ = ∑ B ∈ R, ∑' M, F M * latticeCharacter (integerMatrix M) B :=
      Finset.sum_congr rfl fun B hB => (hs B hB).tsum_eq.symm
    _ = ∑' M, F M * ∑ B ∈ R, latticeCharacter (integerMatrix M) B := by
      rw [← Summable.tsum_finsetSum (fun B hB => (hs B hB).summable)]
      apply tsum_congr
      intro M
      rw [Finset.mul_sum]
    _ = (R.card : ℂ) * ∑' M : commonIntegerMatrix T, F M.val := by
      simp_rw [sum_latticeCharacter hT hR]
      have hI (M : Matrix ι κ ℤ) :
          F M * (if integerMatrix M ∈ riemannKSet ι T then (R.card : ℂ) else 0) =
            Set.indicator {N | integerMatrix N ∈ riemannKSet ι T} (fun N => (R.card : ℂ)
              * F N) M := by
        by_cases h : integerMatrix M ∈ riemannKSet ι T <;> simp [h, mul_comm]
      simp_rw [hI]
      rw [← _root_.tsum_subtype]
      exact tsum_mul_left

/-- Decompose the rotated theta product into sums over lattice cosets. -/
private theorem thetaProduct_rotate_eq_sum_cosets {Ω : Matrix ι ι ℂ}
    (hΩ : Ω ∈ siegelUpperHalfSpace ι) {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    {R : Finset (Matrix ι κ ℝ)} (hR : IsRiemannKRepresentatives T R)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) :
    thetaProduct Ω (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ) =
      ∑ A ∈ R, ∑' M : commonIntegerMatrix T,
        matrixThetaTerm Ω C D Z (integerMatrix M.val + A) := by
  let F (X : Matrix ι κ ℝ) := matrixThetaTerm Ω C D Z X
  have h := hasSum_thetaProduct hΩ (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ)
  simp_rw [thetaTerm_rotate Ω hT C D Z] at h
  have hK : HasSum (fun X : riemannKSet ι T => F X.val)
      (thetaProduct Ω (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ)) := by
    apply (rotationEquiv hT).hasSum_iff.mp
    change HasSum (fun M : Matrix ι κ ℤ => F (integerMatrix M * T)) _
    exact h
  have hRsum := (latticeCosetEquiv hR).hasSum_iff.mpr hK
  have hRsum' :
      HasSum (fun p : R × commonIntegerMatrix T => F (integerMatrix p.2.val + p.1.val))
        (thetaProduct Ω (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ)) := hRsum
  rw [← hRsum'.tsum_eq, hRsum'.summable.tsum_prod, tsum_fintype]
  rw [← Finset.sum_attach R (fun A => ∑' M : commonIntegerMatrix T, F (integerMatrix M.val + A))]
  rfl

/-- Orthogonal transformation formula for the product of theta functions. -/
private theorem thetaProduct_rotate {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι)
    {T : Matrix κ κ ℝ} (hT : T * Tᵀ = 1)
    {R : Finset (Matrix ι κ ℝ)} (hR : IsRiemannKRepresentatives T R)
    (C D : Matrix ι κ ℝ) (Z : Matrix ι κ ℂ) :
    thetaProduct Ω (C * Tᵀ) (D * Tᵀ) (Z * (realMatrixToComplex T)ᵀ) =
      ((riemannD T : ℂ)⁻¹) ^ Fintype.card ι * ∑ A ∈ R, ∑ B ∈ R,
        correctionPhase B C * thetaProduct Ω (A + C) (B + D) Z := by
  have hcard : ((riemannD T : ℂ)⁻¹) ^ Fintype.card ι = (R.card : ℂ)⁻¹ := by
    rw [inv_pow, ← Nat.cast_pow, ← card_representatives hR]
  have hRpos : 0 < R.card := by
    obtain ⟨A, hA⟩ := hR.choose_spec.2
      (Quotient.mk (riemannKSetoid ι T) ⟨0, mem_riemannKSet_zero T⟩)
    exact Finset.card_pos.mpr ⟨A.val, A.property⟩
  have hRne : (R.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hRpos.ne'
  rw [hcard, thetaProduct_rotate_eq_sum_cosets hΩ hT hR C D Z]
  have hS : ∑ A ∈ R, ∑ B ∈ R, correctionPhase B C * thetaProduct Ω (A + C) (B + D) Z =
      ∑ A ∈ R, (R.card : ℂ) * ∑' M : commonIntegerMatrix T,
        matrixThetaTerm Ω C D Z (integerMatrix M.val + A) :=
    Finset.sum_congr rfl fun A hA => sum_thetaCorrection hΩ hT hR hA C D Z
  rw [hS, ← Finset.mul_sum, inv_mul_cancel_left₀ hRne]

omit [Fintype ι] [DecidableEq κ] in
/-- Express a linear combination of columns by multiplication with a transpose. -/
private theorem column_mul_transpose {K : Type*} [CommSemiring K] (S : Matrix κ κ K)
    (A : Matrix ι κ K) (j : κ) :
    (fun i => ∑ k, S j k * A i k) = fun i => (A * Sᵀ) i j := by
  funext i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- The characteristic Riemann identity for a finite set of rotated lattice representatives. -/
theorem riemann_identity_char_of_representatives {T : Matrix κ κ ℝ}
    (hT : T * Tᵀ = 1)
    {R : Finset (Matrix ι κ ℝ)} (hR : IsRiemannKRepresentatives T R)
    {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι) (Z : Matrix ι κ ℂ)
    (C D : Matrix ι κ ℝ) :
    ∏ j, riemannThetaChar (fun i => ∑ k, T j k * C i k) (fun i => ∑ k, T j k * D i k)
        (fun i => ∑ k, (T j k : ℂ) * Z i k) Ω =
      ((riemannD T : ℂ)⁻¹) ^ Fintype.card ι * ∑ A ∈ R, ∑ B ∈ R,
        cexp (-2 * π * I * ∑ j, ∑ i, (B i j * C i j : ℝ)) *
        ∏ j, riemannThetaChar (fun i => A i j + C i j) (fun i => B i j + D i j)
          (fun i => Z i j) Ω := by
  simp_rw [column_mul_transpose T C, column_mul_transpose T D,
    show ∀ j, (fun i => ∑ k, (T j k : ℂ) * Z i k) =
      (fun i => (Z * (realMatrixToComplex T)ᵀ) i j) from column_mul_transpose _ Z]
  simpa only [thetaProduct, correctionPhase, tracePair_eq_sum, ofReal_sum, ofReal_mul,
    Matrix.add_apply] using thetaProduct_rotate hΩ hT hR C D Z

/-- The ordinary Riemann identity for a finite set of rotated lattice representatives. -/
theorem riemann_identity_of_representatives {T : Matrix κ κ ℝ}
    (hT : T * Tᵀ = 1)
    {R : Finset (Matrix ι κ ℝ)} (hR : IsRiemannKRepresentatives T R)
    {Ω : Matrix ι ι ℂ} (hΩ : Ω ∈ siegelUpperHalfSpace ι) (Z : Matrix ι κ ℂ) :
    ∏ j, riemannTheta (fun i => ∑ k, (T j k : ℂ) * Z i k) Ω =
      ((riemannD T : ℂ)⁻¹) ^ Fintype.card ι * ∑ A ∈ R, ∑ B ∈ R,
        cexp (2 * π * I * Matrix.trace
            ((1 / 2 : ℂ) • ((realMatrixToComplex A)ᵀ * Ω * realMatrixToComplex A) +
          (realMatrixToComplex A)ᵀ * (Z + realMatrixToComplex B))) *
        ∏ j, riemannTheta ((fun i => Z i j) + (Ω *ᵥ fun i => (A i j : ℂ)) +
          fun i => (B i j : ℂ)) Ω := by
  have h := riemann_identity_char_of_representatives hT hR hΩ Z 0 0
  simp at h
  have hz (u : ι → ℂ) :
      riemannThetaChar (fun _ => 0) (fun _ => 0) u Ω = riemannTheta u Ω :=
    riemannThetaChar_zero u Ω
  simp_rw [hz] at h
  rw [h, inv_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  simp only [riemannThetaChar_eq _ _ _ hΩ.1, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  congr 1
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc,
    ← tracePair, ← tracePair]
  have hP := (matrixPhase_eq_sum Ω (realMatrixToComplex A) (Z + realMatrixToComplex B)).symm
  exact congrArg (fun v : ℂ => 2 * π * I * v) hP

end DLMF.RiemannTheta.OrthogonalProducts
