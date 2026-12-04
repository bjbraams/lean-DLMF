/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Time-harmonic and Cartesian separation of the wave equation

Temme, *Special Functions* (1996), Chapter 4, pp. 79–82.
The Laplacian is Mathlib's Cartesian Laplacian on Euclidean three-space.
Complex separation constants allow oscillatory and exponentially growing factors alike.
-/

public noncomputable section
open Complex Laplacian Finset
namespace Complex

/-- The second derivative of the time factor `s ↦ a e^{cs}` is `a c² e^{cs}`. -/
theorem iteratedDeriv_two_const_mul_cexp (a c : ℂ) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => a * exp (c * s)) t = a * c ^ 2 * exp (c * t) := by
  have h1 : ∀ b : ℂ, deriv (fun s : ℝ => b * exp (c * s)) = fun s : ℝ => b * c * exp (c * s) := by
    intro b
    funext s
    have : HasDerivAt (fun s : ℝ => b * exp (c * s)) (b * (exp (c * s) * (c * 1))) s :=
      (((hasDerivAt_id (s : ℂ)).const_mul c).cexp.comp_ofReal).const_mul b
    rw [this.deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h1]
  ring

/-- Time-harmonic separation of the wave equation is equivalent to Helmholtz's equation,
Temme Chapter 4, pp. 79–82. -/
theorem wave_time_harmonic_iff {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) (t ω c : ℝ) (hc : c ≠ 0) :
    (iteratedDeriv 2 (fun s : ℝ => f x * exp (I * ω * s)) t =
      c ^ 2 * laplacian (fun y => f y * exp (I * ω * t)) x) ↔
      laplacian f x + ((ω / c : ℝ) : ℂ) ^ 2 * f x = 0 := by
  have hR : laplacian (fun y => f y * exp (I * ω * t)) x = exp (I * ω * t) * laplacian f x := by
    have hfun : (fun y => f y * exp (I * ω * t)) = exp (I * ω * t) • f := by
      funext y
      simp [mul_comm]
    rw [hfun, InnerProductSpace.laplacian_smul _ hf, smul_eq_mul]
  rw [iteratedDeriv_two_const_mul_cexp, hR]
  have hE : exp (I * ω * t) ≠ 0 := exp_ne_zero _
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  push_cast
  have key : f x * (I * ω) ^ 2 * exp (I * ω * t) - c ^ 2 * (exp (I * ω * t) * laplacian f x) =
      -((c : ℂ) ^ 2 * exp (I * ω * t)) * (laplacian f x + (ω / c) ^ 2 * f x) := by
    rw [mul_pow, I_sq]
    field_simp
    ring
  rw [← sub_eq_zero, key, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc') hE))]

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differentiating `z ↦ φ (z k) ∏_{i ≠ k} f i (z i)` along the `k`-th coordinate
direction only differentiates `φ`. -/
theorem fderiv_mul_prod_erase_single {φ : ℝ → ℂ} {f : ι → ℝ → ℂ} (k : ι)
    (hf : ∀ i, Differentiable ℝ (f i)) (y : EuclideanSpace ℝ ι) (hφ : DifferentiableAt ℝ φ (y k)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ ι => φ (z k) * ∏ i ∈ univ.erase k, f i (z i)) y
        (EuclideanSpace.single k 1) =
      deriv φ (y k) * ∏ i ∈ univ.erase k, f i (y i) := by
  have hproj : ∀ i, Differentiable ℝ (fun z : EuclideanSpace ℝ ι => z i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).differentiable
  have hdiff : DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ ι => φ (z k) * ∏ i ∈ univ.erase k, f i (z i)) y := by
    refine (hφ.comp y ((hproj k) y)).mul ?_
    exact (HasFDerivAt.finsetProd fun i _ =>
      (((hf i) _).comp y ((hproj i) y)).hasFDerivAt).differentiableAt
  rw [← hdiff.lineDeriv_eq_fderiv, lineDeriv]
  have hline : (fun t : ℝ => φ ((y + t • EuclideanSpace.single k (1 : ℝ)) k) *
      ∏ i ∈ univ.erase k, f i ((y + t • EuclideanSpace.single k (1 : ℝ)) i)) =
      fun t => φ (y k + t) * ∏ i ∈ univ.erase k, f i (y i) := by
    funext t
    congr 1
    · simp
    · refine prod_congr rfl fun i hi => ?_
      simp [ne_of_mem_erase hi]
  rw [hline]
  have : HasDerivAt (fun t : ℝ => φ (y k + t) * ∏ i ∈ univ.erase k, f i (y i))
      (deriv φ (y k) * ∏ i ∈ univ.erase k, f i (y i)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => φ (y k + t)) (deriv φ (y k)) 0 :=
      HasDerivAt.comp_const_add (y k) 0 (by simpa using hφ.hasDerivAt)
    exact h2.mul_const _
  exact this.deriv

/-- The Laplacian of a Cartesian product `∏ i, f i (y i)` of one-variable functions of class
`C²` is the sum over `k` of the second derivative of the `k`-th factor times the others. -/
theorem laplacian_prod_eq_sum (f : ι → ℝ → ℂ) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x : EuclideanSpace ℝ ι) :
    laplacian (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i)) x =
      ∑ k, iteratedDeriv 2 (f k) (x k) * ∏ i ∈ univ.erase k, f i (x i) := by
  have hd1 : ∀ i, Differentiable ℝ (f i) := fun i => (hf i).differentiable (by norm_num)
  have hd2 : ∀ i, Differentiable ℝ (deriv (f i)) := fun i =>
    (contDiff_succ_iff_deriv.mp (hf i)).2.2.differentiable one_ne_zero
  have hg : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i)) :=
    contDiff_prod fun i _ => (hf i).comp (by fun_prop)
  have hdiff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i))) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun ι ℝ) hdiff]
  refine sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  have hg_eq : (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i)) =
      fun z => f k (z k) * ∏ i ∈ univ.erase k, f i (z i) :=
    funext fun z => (mul_prod_erase _ _ (mem_univ k)).symm
  have h1 : (fun y => fderiv ℝ (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i)) y
      (EuclideanSpace.single k 1)) =
      fun y => deriv (f k) (y k) * ∏ i ∈ univ.erase k, f i (y i) := by
    funext y
    rw [hg_eq]
    exact fderiv_mul_prod_erase_single k hd1 y ((hd1 k) _)
  rw [h1, fderiv_mul_prod_erase_single k hd1 x ((hd2 k) _), iteratedDeriv_succ,
    iteratedDeriv_one]

/-- If a Cartesian product of `C²` factors, none identically zero, solves
`Δu + c u = 0`, then each factor satisfies `f'' = μ f` for some constant `μ`. -/
theorem exists_iteratedDeriv_eq_mul_of_laplacian_prod (f : ι → ℝ → ℂ) (c : ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hne : ∀ i, ∃ x, f i x ≠ 0)
    (hpde : ∀ x : EuclideanSpace ℝ ι,
      laplacian (fun y : EuclideanSpace ℝ ι => ∏ i, f i (y i)) x +
        c * ∏ i, f i (x i) = 0) (i : ι) :
    ∃ μ : ℂ, ∀ t, iteratedDeriv 2 (f i) t = μ * f i t := by
  choose x₀ hx₀ using hne
  set Q := ∏ j ∈ univ.erase i, f j (x₀ j)
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hx₀ j
  set A := ∑ l ∈ univ.erase i, iteratedDeriv 2 (f l) (x₀ l) *
    ∏ j ∈ (univ.erase l).erase i, f j (x₀ j)
  refine ⟨-(A + c * Q) / Q, fun t => ?_⟩
  set z : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update x₀ i t)
  have hz : ∀ j, j ≠ i → z j = x₀ j := fun j hj => by simp [z, hj]
  have hzi : z i = t := by simp [z]
  have hprod : ∏ j ∈ univ.erase i, f j (z j) = Q :=
    prod_congr rfl fun j hj => by rw [hz j (ne_of_mem_erase hj)]
  have hterm : ∀ l ∈ univ.erase i, iteratedDeriv 2 (f l) (z l) *
      ∏ j ∈ univ.erase l, f j (z j) = f i t * (iteratedDeriv 2 (f l) (x₀ l) *
        ∏ j ∈ (univ.erase l).erase i, f j (x₀ j)) := by
    intro l hl
    have hli : l ≠ i := ne_of_mem_erase hl
    rw [← mul_prod_erase (univ.erase l) _ (mem_erase.mpr ⟨hli.symm, mem_univ i⟩), hzi,
      hz l hli, prod_congr rfl fun j hj => by
        rw [hz j (ne_of_mem_erase hj)]]
    ring
  have h := hpde z
  rw [laplacian_prod_eq_sum f hf, ← add_sum_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (mem_univ i), sum_congr rfl hterm, ← mul_sum, hprod, hzi] at h
  field_simp
  linear_combination h

end Product

/-- A Cartesian product of three one-variable modes solves Helmholtz's equation,
Temme Chapter 4, pp. 79–82. -/
theorem laplacian_prod_eq_neg_sq_mul (f : Fin 3 → ℝ → ℂ) (α : Fin 3 → ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hode : ∀ i x, iteratedDeriv 2 (f i) x + (α i) ^ 2 * f i x = 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    laplacian (fun y : EuclideanSpace ℝ (Fin 3) => ∏ i : Fin 3, f i (y i)) x =
      -(∑ i : Fin 3, (α i) ^ 2) * ∏ i : Fin 3, f i (x i) := by
  rw [laplacian_prod_eq_sum f hf x, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show iteratedDeriv 2 (f k) (x k) = -(α k) ^ 2 * f k (x k) by
    linear_combination hode k (x k), ← mul_prod_erase univ (fun i => f i (x i)) (mem_univ k)]
  ring

/-- Conversely, a nonzero Cartesian product solution has constant separated frequencies,
Temme Chapter 4, pp. 79–82. Nonzero factors exclude the
identically zero product, which imposes no differential equation on its factors. -/
theorem exists_separation_constants_of_laplacian_prod (f : Fin 3 → ℝ → ℂ) (k : ℂ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hne : ∀ i, ∃ x, f i x ≠ 0)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin 3),
      laplacian (fun y : EuclideanSpace ℝ (Fin 3) => ∏ i : Fin 3, f i (y i)) x +
        k ^ 2 * ∏ i : Fin 3, f i (x i) = 0) :
    ∃ α : Fin 3 → ℂ, (∑ i, (α i) ^ 2) = k ^ 2 ∧
      ∀ i x, iteratedDeriv 2 (f i) x + (α i) ^ 2 * f i x = 0 := by
  choose μ hμ using exists_iteratedDeriv_eq_mul_of_laplacian_prod f (k ^ 2) hf hne hpde
  have hα : ∀ i, ((-μ i) ^ ((2 : ℕ)⁻¹ : ℂ)) ^ 2 = -μ i := fun i =>
    cpow_nat_inv_pow _ two_ne_zero
  refine ⟨fun i => (-μ i) ^ ((2 : ℕ)⁻¹ : ℂ), ?_, fun i x => by rw [hμ i x, hα i]; ring⟩
  choose x₀ hx₀ using hne
  have h := hpde (WithLp.toLp 2 x₀)
  simp only [laplacian_prod_eq_sum f hf, hμ] at h
  have hsplit : (∑ l, μ l * f l (x₀ l) * ∏ i ∈ univ.erase l, f i (x₀ i)) =
      (∑ l, μ l) * ∏ i, f i (x₀ i) := by
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by
      rw [mul_assoc, mul_prod_erase _ (fun i => f i (x₀ i)) (mem_univ l)]
  rw [hsplit, ← add_mul] at h
  have hP : ∏ i, f i (x₀ i) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hx₀ j
  have hsum := (mul_eq_zero.mp h).resolve_right hP
  simp only [hα, sum_neg_distrib]
  linear_combination -hsum

end Complex
