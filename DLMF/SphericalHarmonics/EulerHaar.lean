/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RepresentationTheory.SU2.Borel
public import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Euler coordinates and probability Haar measure on SU(2)

Andrews, Askey and Roy, *Special Functions*, §§9.12–9.13, pp. 469–473.
TauCeti supplies the compact group and canonical probability Haar measure.
The off-diagonal Euler phase is `i`, as in the source.
-/

public noncomputable section

open MeasureTheory
open scoped Matrix ComplexConjugate

namespace DLMF.SphericalHarmonics

/-- The source's Euler matrix: `a = exp(i(φ+ψ)/2) cos(θ/2)` and
`b = i exp(i(φ-ψ)/2) sin(θ/2)`. Andrews–Askey–Roy, *Special Functions*,
§§9.12–9.13. -/
@[expose]
def suTwoEulerMatrix (θ φ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a := Complex.exp (Complex.I * (φ + ψ) / 2) * Real.cos (θ / 2)
  let b := Complex.I * Complex.exp (Complex.I * (φ - ψ) / 2) * Real.sin (θ / 2)
  !![a, b; -star b, star a]

/-- The explicit Euler matrix. -/
theorem suTwoEulerMatrix_def (θ φ ψ : ℝ) :
    suTwoEulerMatrix θ φ ψ =
      let a := Complex.exp (Complex.I * (φ + ψ) / 2) * Real.cos (θ / 2)
      let b := Complex.I * Complex.exp (Complex.I * (φ - ψ) / 2) * Real.sin (θ / 2)
      !![a, b; -star b, star a] := rfl

/-- A Cayley–Klein matrix `!![a, b; -b̄, ā]` with `|a|² + |b|² = 1` is special unitary. -/
theorem cayleyKleinMatrix_mem {a b : ℂ} (h : a * conj a + b * conj b = 1) :
    !![a, b; -star b, star a] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h
  · rw [Matrix.det_fin_two_of, Complex.star_def]
    linear_combination h

/-- Every Euler matrix is special unitary. Andrews–Askey–Roy,
*Special Functions*, §9.12. -/
theorem suTwoEulerMatrix_mem (θ φ ψ : ℝ) :
    suTwoEulerMatrix θ φ ψ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine cayleyKleinMatrix_mem ?_
  have h1 (x : ℝ) :
      Complex.exp (Complex.I * x / 2) * conj (Complex.exp (Complex.I * x / 2)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show Complex.I * x / 2 = ((x / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h2 := h1 (φ + ψ)
  have h3 := h1 (φ - ψ)
  have h4 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  push_cast at h2 h3
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  set e := Complex.exp (Complex.I * (↑φ - ↑ψ) / 2)
  linear_combination (Real.cos (θ / 2) : ℂ) ^ 2 * h2 + (Real.sin (θ / 2) : ℂ) ^ 2 * h3 + h4 -
    (Real.sin (θ / 2) : ℂ) ^ 2 * e * conj e * Complex.I_sq

/-- Euler-coordinate probability Haar integration, including its exact normalization.
Andrews–Askey–Roy, *Special Functions*, §§9.12–9.13, pp. 469–473.
Continuity is required only on SU(2), so no
regularity outside the group is imposed on the ambient matrix function. -/
theorem integral_haarProb_suTwo_eq_euler_integral
    (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hF : ContinuousOn F (Matrix.specialUnitaryGroup (Fin 2) ℂ : Set _)) :
    (∫ g : TauCeti.SU2, F (g : Matrix (Fin 2) (Fin 2) ℂ) ∂TauCeti.haarProb TauCeti.SU2) =
      (1 / (16 * Real.pi ^ 2) : ℂ) *
        ∫ θ : ℝ in 0..Real.pi, ∫ φ : ℝ in 0..2 * Real.pi,
          ∫ ψ : ℝ in (-2 * Real.pi)..2 * Real.pi,
            F (suTwoEulerMatrix θ φ ψ) * Real.sin θ := by
  sorry

end DLMF.SphericalHarmonics
