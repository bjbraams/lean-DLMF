/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Noether's first integral for a configuration symmetry

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018), Chapter 2,
pp. 2-3–2-5. Invariance and the Euler–Lagrange equation
are explicit analytic hypotheses. The theorem also applies to normed configuration
spaces, since only Fréchet derivatives and scalar conservation are used.
-/

public noncomputable section
open Set
namespace Lagrangian

/-- Conservation of the momentum paired with the infinitesimal configuration
symmetry, Rao–Lakshminarayanan Chapter 2, pp. 2-3–2-5. -/
theorem momentum_generator_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E → E → ℝ) (Φ : ℝ → E → E) (q : ℝ → E) {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I)
    (hL : ContDiff ℝ 2 (fun p : ℝ × E × E => L p.1 p.2.1 p.2.2))
    (hΦ : ContDiff ℝ 2 (fun p : ℝ × E => Φ p.1 p.2))
    (hΦ₀ : ∀ x, Φ 0 x = x)
    (hinvariant : ∀ s t x v, L t (Φ s x) (fderiv ℝ (Φ s) x v) = L t x v)
    (hq : ContDiffOn ℝ 2 q I)
    (hEL : ∀ t ∈ I,
      HasDerivAt (fun t => fderiv ℝ (fun v => L t (q t) v) (deriv q t))
        (fderiv ℝ (fun x => L t x (deriv q t)) (q t)) t) :
    ∀ s ∈ I, ∀ t ∈ I,
      fderiv ℝ (fun v => L s (q s) v) (deriv q s)
          (deriv (fun r => Φ r (q s)) 0) =
        fderiv ℝ (fun v => L t (q t) v) (deriv q t)
          (deriv (fun r => Φ r (q t)) 0) := by
  set F : ℝ × E × E → ℝ := fun p => L p.1 p.2.1 p.2.2
  set G : ℝ × E → E := fun p => Φ p.1 p.2
  have hF : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    ((hL.differentiable (by norm_num)) p).hasFDerivAt
  have hG : ∀ p, HasFDerivAt G (fderiv ℝ G p) p := fun p =>
    ((hΦ.differentiable (by norm_num)) p).hasFDerivAt
  have hG2 : ∀ p, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p := fun p =>
    (((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p).hasFDerivAt
  -- partial derivatives of `L`
  have hLv : ∀ t x v w, fderiv ℝ (fun v => L t x v) v w = fderiv ℝ F (t, x, v) (0, 0, w) := by
    intro t x v w
    have hc : HasFDerivAt (fun v : E => (t, x, v))
        ((0 : E →L[ℝ] ℝ).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) v :=
      (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    have h := (hF (t, x, v)).comp v hc
    rw [show (fun v => L t x v) = F ∘ fun v => (t, x, v) from rfl, h.fderiv]
    simp
  have hLx : ∀ t x v w, fderiv ℝ (fun x => L t x v) x w = fderiv ℝ F (t, x, v) (0, w, 0) := by
    intro t x v w
    have hc : HasFDerivAt (fun x : E => (t, x, v))
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) x :=
      (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
    have h := (hF (t, x, v)).comp x hc
    rw [show (fun x => L t x v) = F ∘ fun x => (t, x, v) from rfl, h.fderiv]
    simp
  have hΦx : ∀ s x v, fderiv ℝ (Φ s) x v = fderiv ℝ G (s, x) (0, v) := by
    intro s x v
    have hc : HasFDerivAt (fun x : E => (s, x))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
      (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
    have h := (hG (s, x)).comp x hc
    rw [show Φ s = G ∘ fun x => (s, x) from rfl, h.fderiv]
    simp
  have hΦs : ∀ x, HasDerivAt (fun r => Φ r x) (fderiv ℝ G (0, x) (1, 0)) 0 := by
    intro x
    have hc : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact (hG (0, x)).comp_hasDerivAt (0 : ℝ) hc
  have hd2 : ∀ x, HasDerivAt (fun s => fderiv ℝ G (s, x))
      (fderiv ℝ (fderiv ℝ G) (0, x) (1, 0)) 0 := by
    intro x
    have hc : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E)) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)
    exact (hG2 (0, x)).comp_hasDerivAt (0 : ℝ) hc
  have hinv0 : ∀ t x v, fderiv ℝ F (t, x, v)
      (0, fderiv ℝ G (0, x) (1, 0), fderiv ℝ (fderiv ℝ G) (0, x) (1, 0) (0, v)) = 0 := by
    intro t x v
    have hc : HasDerivAt (fun s => (t, G (s, x), fderiv ℝ G (s, x) (0, v)))
        ((0 : ℝ), fderiv ℝ G (0, x) (1, 0), fderiv ℝ (fderiv ℝ G) (0, x) (1, 0) (0, v)) 0 := by
      refine (hasDerivAt_const 0 t).prodMk ((hΦs x).prodMk ?_)
      simpa using (hd2 x).clm_apply (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
    have hc0 : (t, G (0, x), fderiv ℝ G (0, x) (0, v)) = (t, x, v) := by
      rw [← hΦx]
      simp only [G, hΦ₀]
      rw [show Φ 0 = id from funext hΦ₀, fderiv_id]
      rfl
    have hF0 : HasFDerivAt F (fderiv ℝ F (t, x, v)) (t, G (0, x), fderiv ℝ G (0, x) (0, v)) := by
      rw [hc0]; exact hF _
    have h := hF0.comp_hasDerivAt (0 : ℝ) hc
    have hconst : (F ∘ fun s => (t, G (s, x), fderiv ℝ G (s, x) (0, v))) = fun _ => L t x v := by
      funext s
      simp only [Function.comp_apply, F, G, ← hΦx, hinvariant]
    rw [hconst] at h
    exact h.unique (hasDerivAt_const _ _)
  have hξ : ∀ t, deriv (fun r => Φ r (q t)) 0 = fderiv ℝ G (0, q t) (1, 0) :=
    fun t => (hΦs _).deriv
  have hJ : ∀ t ∈ I, HasDerivAt (fun t => fderiv ℝ (fun v => L t (q t) v) (deriv q t)
      (deriv (fun r => Φ r (q t)) 0)) 0 t := by
    intro t ht
    have hqd : HasDerivAt q (deriv q t) t :=
      ((hq.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)).hasDerivAt
    have hcq : HasDerivAt (fun t => ((0 : ℝ), q t)) ((0 : ℝ), deriv q t) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk hqd
    have hΨ0 : HasDerivAt (fun t => fderiv ℝ G ((0 : ℝ), q t))
        (fderiv ℝ (fderiv ℝ G) (0, q t) (0, deriv q t)) t :=
      HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ G) (f := fun t => ((0 : ℝ), q t)) t
        (hG2 (0, q t)) hcq
    have hΨ : HasDerivAt (fun t => fderiv ℝ G ((0 : ℝ), q t) (1, 0))
        (fderiv ℝ (fderiv ℝ G) (0, q t) (0, deriv q t) (1, 0)) t := by
      simpa using hΨ0.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : E)))
    have h : HasDerivAt (fun t => fderiv ℝ (fun v => L t (q t) v) (deriv q t)
        (fderiv ℝ G (0, q t) (1, 0))) _ t := (hEL t ht).clm_apply hΨ
    simp only [hξ]
    refine h.congr_deriv ?_
    rw [hLx, hLv, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, zero_add,
      (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)).eq, hinv0]
  intro s hs t ht
  exact hI.is_const_of_deriv_eq_zero hIc
    (fun t ht => (hJ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hJ t ht).deriv) hs ht

end Lagrangian
