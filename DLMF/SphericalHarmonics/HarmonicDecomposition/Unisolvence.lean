/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.SphericalHarmonics.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import DLMFMathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Harmonic eigenvalues and interpolation on the sphere

Euler’s identity gives the spherical Laplacian eigenvalue of a homogeneous harmonic.
In every positive dimension finitely many sphere evaluations determine each harmonic
of fixed degree, as proved in `exists_unisolvent_sphere_points`.
-/

public section

open MvPolynomial MeasureTheory
open scoped Real

noncomputable section

namespace DLMF.SphericalHarmonics

/-- The polynomial-coordinate spherical Laplacian eigenvalue identity for a homogeneous
harmonic polynomial, at every point and in every dimension. Stronger than Andrews–Askey–Roy,
*Special Functions*, §9.5, which assumes `n ≥ 2` and `x` on the unit sphere. -/
theorem spherical_laplacian_eigenvalue' {n k : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule _ ℝ k) (x : Fin n → ℝ) :
    (∑ i, eval x (pderiv i (pderiv i P))) -
        (∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P))) -
        (n - 1 : ℝ) * (∑ i, x i * eval x (pderiv i P)) =
      -(k : ℝ) * (k + n - 2) * eval x P := by
  obtain ⟨hhom, hlap⟩ := mem_harmonicSubmodule_iff.mp hP
  have hL : ∑ i, eval x (pderiv i (pderiv i P)) = 0 := by
    simpa [laplacian_apply, map_sum] using congrArg (eval x) hlap
  have hE := IsHomogeneous.sum_mul_eval_pderiv hhom x
  have hD : ∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P)) =
      ((k - 1 : ℕ) : ℝ) * (k * eval x P) := by
    rw [Finset.sum_comm, ← hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← IsHomogeneous.sum_mul_eval_pderiv (hhom.pderiv (i := j)) x,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hL, hD, hE]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.cast_sub hk]
    push_cast
    ring

/-- The polynomial-coordinate spherical Laplacian eigenvalue identity for a homogeneous
harmonic polynomial. Andrews–Askey–Roy, *Special Functions*, §9.5.
The expression is the tangential Laplacian on the unit sphere. -/
theorem spherical_laplacian_eigenvalue {n k : ℕ} (_hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hP : P ∈ harmonicSubmodule _ ℝ k) (x : Fin n → ℝ) (_hx : ∑ i, x i ^ 2 = 1) :
    (∑ i, eval x (pderiv i (pderiv i P))) -
        (∑ i, ∑ j, x i * x j * eval x (pderiv i (pderiv j P))) -
        (n - 1 : ℝ) * (∑ i, x i * eval x (pderiv i P)) =
      -(k : ℝ) * (k + n - 2) * eval x P :=
  spherical_laplacian_eigenvalue' hP x

/-- A homogeneous polynomial that vanishes on the unit sphere is zero. -/
theorem eq_zero_of_eval_sphere_eq_zero {n k : ℕ} (hn : 1 ≤ n) {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous k)
    (h : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, eval (fun i => x.val i) P = 0) :
    P = 0 := by
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero]
  set w : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm y
  by_cases hw : w = 0
  · let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by simp [u]
    have hy : y = (0 : ℝ) • fun i => u i := by
      funext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hw
      simpa [w] using this
    rw [hy, hP.eval_smul, h ⟨u, hu⟩, mul_zero]
  · have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, hw0]
    have hy : y = ‖w‖ • fun i => u i := by
      funext i
      simp only [u, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
      rfl
    rw [hy, hP.eval_smul, h ⟨u, hu⟩, mul_zero]

/-- A set of as many sphere points as the harmonic dimension determines every harmonic
of a fixed degree in any positive dimension.
  Andrews–Askey–Roy, *Special Functions*, Theorem 9.6.4, p. 458.
This is the evaluation-functional form of the zonal basis result. -/
theorem exists_unisolvent_sphere_points {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∃ η : Fin (harmonicHomogeneousDim n k) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Function.Injective (fun P : harmonicSubmodule (Fin n) ℝ k =>
        fun j => eval (fun i => (η j).val i) P.val) := by
  set V := harmonicSubmodule (Fin n) ℝ k
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → Module.Dual ℝ V := fun x =>
    (aeval fun i => x.val i).toLinearMap.comp V.subtype
  have hφ (x) (P : V) : φ x P = eval (fun i => x.val i) P.val := by
    simp [φ]
  have hsep (P : V) (hP : ∀ x, φ x P = 0) : P = 0 := by
    have hhom : P.val.IsHomogeneous k :=
      (mem_harmonicSubmodule_iff.mp P.2).1
    exact Subtype.ext (eq_zero_of_eval_sphere_eq_zero hn hhom fun x => by
      rw [← hφ]; exact hP x)
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun P hP => ?_
    by_contra hc
    exact hP (hsep P fun x => by_contra fun h => hc ⟨φ x, ⟨x, rfl⟩, h⟩)
  obtain ⟨κ, a, -, hspan', hli⟩ := exists_linearIndependent' ℝ φ
  rw [hspan] at hspan'
  let b := Module.Basis.mk hli hspan'.ge
  let _ : Fintype κ := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card κ = harmonicHomogeneousDim n k := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq,
      harmonicHomogeneousDim_eq_finrank]
  let e : Fin (harmonicHomogeneousDim n k) ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, fun P Q hPQ => ?_⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  have hle : Submodule.span ℝ (Set.range (φ ∘ a)) ≤ (Module.Dual.eval ℝ V (P - Q)).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := congrFun hPQ (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    simp [hφ, this]
  intro f
  have hf : f ∈ (Module.Dual.eval ℝ V (P - Q)).ker := hle (hspan' ▸ Submodule.mem_top)
  simpa using hf

end DLMF.SphericalHarmonics
