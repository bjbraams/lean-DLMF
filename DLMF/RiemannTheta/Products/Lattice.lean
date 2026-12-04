/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.RiemannTheta.Basic.Definitions

/-!
# Lattice classes in the Riemann theta product identities

The rotated integer lattice, its classes modulo integer matrices, and the number
of row classes appearing in DLMF 21.6.1–21.6.2.
-/

public noncomputable section

open Complex Matrix Finset

namespace DLMF.RiemannTheta

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ## The sets `𝒦` and the number `𝒟` (DLMF 21.6.1–21.6.2) -/

/-- A real matrix with integer entries. -/
@[expose]
def IsIntegerMatrix {m n : Type*} (A : Matrix m n ℝ) : Prop := ∃ M : Matrix m n ℤ,
    A = M.map Int.cast

/-- The defining condition of `IsIntegerMatrix`. -/
theorem isIntegerMatrix_iff {m n : Type*} (A : Matrix m n ℝ) :
    IsIntegerMatrix A ↔ ∃ M : Matrix m n ℤ,
      A = M.map Int.cast := Iff.rfl

/-- Congruence modulo integer matrices, `A ~ A'` iff `A - A'` has integer entries, is an
equivalence relation. -/
lemma equivalence_isInt_sub {m n : Type*} :
    Equivalence fun (A A' : Matrix m n ℝ) => IsIntegerMatrix (A - A') where
  refl A := ⟨0, by ext; simp⟩
  symm := fun {A A'} ⟨M, h⟩ => ⟨-M, by rw [← neg_sub, h]; ext; simp⟩
  trans := fun {A B C} ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ =>
    ⟨M₁ + M₂, by rw [show A - C = (A - B) + (B - C) by abel, h₁, h₂]; ext; simp⟩

/-- The set `ℤ^{g×h} T` of `g × h` matrices `N T` with `N` an integer matrix. -/
@[expose]
def riemannKSet (ι : Type*) (T : Matrix κ κ ℝ) : Set (Matrix ι κ ℝ) :=
  {A | ∃ N : Matrix ι κ ℤ, A = N.map Int.cast * T}

/-- The defining formula of `riemannKSet`. -/
theorem riemannKSet_def (ι : Type*) (T : Matrix κ κ ℝ) :
    riemannKSet ι T = {A | ∃ N : Matrix ι κ ℤ, A = N.map Int.cast * T} := rfl

/-- Equivalence modulo integer matrices on `ℤ^{g×h} T`. -/
@[expose]
def riemannKSetoid (ι : Type*) (T : Matrix κ κ ℝ) : Setoid (riemannKSet ι T) where
  r A A' := IsIntegerMatrix (A.1 - A'.1)
  iseqv := ⟨fun A => equivalence_isInt_sub.refl A.1, fun h => equivalence_isInt_sub.symm h,
    fun h h' => equivalence_isInt_sub.trans h h'⟩

/-- `𝒦 = ℤ^{g×h}T / (ℤ^{g×h}T ∩ ℤ^{g×h})` (DLMF 21.6.1). -/
@[expose,
  dlmf 21.6.E1]
def riemannK (ι : Type*) (T : Matrix κ κ ℝ) : Type _ := Quotient (riemannKSetoid ι T)

/-- The defining formula of `riemannK`. -/
theorem riemannK_def (ι : Type*) (T : Matrix κ κ ℝ) :
    riemannK ι T = Quotient (riemannKSetoid ι T) := rfl

/-- The set `Tᵀ ℤ^h` of vectors `Tᵀ m`, `m ∈ ℤ^h`. -/
@[expose]
def riemannDSet (T : Matrix κ κ ℝ) : Set (κ → ℝ) :=
  {v | ∃ m : κ → ℤ, v = Tᵀ *ᵥ fun k => (m k : ℝ)}

/-- The defining formula of `riemannDSet`. -/
theorem riemannDSet_def (T : Matrix κ κ ℝ) :
    riemannDSet T = {v | ∃ m : κ → ℤ, v = Tᵀ *ᵥ fun k => (m k : ℝ)} := rfl

/-- Equivalence modulo integer vectors on `Tᵀ ℤ^h`. -/
@[expose]
def riemannDSetoid (T : Matrix κ κ ℝ) : Setoid (riemannDSet T) where
  r v v' := ∃ m : κ → ℤ, v.1 - v'.1 = fun k => (m k : ℝ)
  iseqv := ⟨fun v => ⟨0, by ext; simp⟩,
    fun {v v'} ⟨m, h⟩ => ⟨-m, by rw [← neg_sub, h]; ext; simp⟩,
    fun {u v w} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ =>
      ⟨m₁ + m₂, by rw [show u.1 - w.1 = (u.1 - v.1) + (v.1 - w.1) by abel, h₁, h₂]; ext; simp⟩⟩

/-- `𝒟 = |Tᵀ ℤ^h / (Tᵀ ℤ^h ∩ ℤ^h)|` (DLMF 21.6.2); `Nat.card` of the quotient. -/
@[expose,
  dlmf 21.6.E2]
def riemannD (T : Matrix κ κ ℝ) : ℕ := Nat.card (Quotient (riemannDSetoid T))

/-- The defining formula of `riemannD`. -/
theorem riemannD_def (T : Matrix κ κ ℝ) :
    riemannD T = Nat.card (Quotient (riemannDSetoid T)) := rfl

/-- A finite set `R ⊆ ℤ^{g×h}T` of representatives of `𝒦`: the map `R → 𝒦` is bijective. -/
@[expose]
def IsRiemannKRepresentatives (T : Matrix κ κ ℝ) (R : Finset (Matrix ι κ ℝ)) : Prop :=
  ∃ hR : ∀ A ∈ R, A ∈ riemannKSet ι T,
    Function.Bijective fun A : R =>
      (Quotient.mk (riemannKSetoid ι T) ⟨A.1, hR A.1 A.2⟩ : riemannK ι T)

omit [Fintype ι] in
/-- The defining condition of `IsRiemannKRepresentatives`. -/
theorem isRiemannKRepresentatives_iff (T : Matrix κ κ ℝ) (R : Finset (Matrix ι κ ℝ)) :
    IsRiemannKRepresentatives T R ↔ ∃ hR : ∀ A ∈ R, A ∈ riemannKSet ι T,
        Function.Bijective fun A : R =>
          (Quotient.mk (riemannKSetoid ι T) ⟨A.1, hR A.1 A.2⟩ : riemannK ι T) := Iff.rfl

/-- The complex matrix of a real matrix. -/
abbrev realMatrixToComplex {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map Complex.ofReal

/-- The defining formula of `realMatrixToComplex`. -/
theorem realMatrixToComplex_def {m n : Type*} (A : Matrix m n ℝ) :
    realMatrixToComplex A = A.map Complex.ofReal := rfl

end DLMF.RiemannTheta
