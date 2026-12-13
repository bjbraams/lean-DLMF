/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.PolynomialContinuation
public import DLMF.OrthogonalPolynomials.Basic.Definitions
public import Mathlib.RingTheory.Polynomial.Chebyshev
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.OrthogonalPolynomials.Limits
import DLMF.OrthogonalPolynomials.PolynomialContinuation
import DLMF.SphericalHarmonics.Theorems
import DLMFMathlib.Analysis.Complex.SegmentPrimitive
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Continued Gegenbauer addition and the dimension-two limit

Andrews, Askey and Roy, *Special Functions*, Theorem 9.8.1, pp. 459–463.
The Jacobi coefficient form cancels the apparent singularity at `λ = 1/2`
before specialization and gives the full positive-parameter addition formula. Gamma recurrence
identifies the coefficients on `λ>1/2`; the identity theorem first continues the three angles,
then the parameter on `Re λ>0`. Surjectivity of the complex cosine gives arbitrary argument.
The dimension-two limit reuses the proved Gegenbauer–Chebyshev limit
`ultrasphericalPolynomial_limit_chebyshev` (DLMF 18.7.25), with the degree-zero case explicit.
-/

public section

open Complex Filter Finset
open scoped Topology

namespace DLMF.SphericalHarmonics

open DLMF.OrthogonalPolynomials DLMF.Hypergeometric

/-- The right side of Gegenbauer's addition theorem in Jacobi coefficient form, with complex
parameter `lam`, complex angles `θ`, `φ` and complex argument `t`. -/
private noncomputable def gegenbauerAdditionRightSide (lam : ℂ) (m : ℕ) (θ φ t : ℂ) : ℂ :=
  m.factorial / pochhammer (2 * lam) m *
    ultrasphericalPolynomial lam m (Complex.cos θ) *
      ultrasphericalPolynomial lam m (Complex.cos φ) +
  ∑ j ∈ Icc 1 m,
    (4 : ℂ) ^ j * (m - j).factorial * pochhammer lam j * (2 * j + 2 * lam - 1) /
      pochhammer (2 * lam + j - 1) (m + 1) *
      (Complex.sin θ * Complex.sin φ) ^ j *
      ultrasphericalPolynomial (lam + j) (m - j) (Complex.cos θ) *
      ultrasphericalPolynomial (lam + j) (m - j) (Complex.cos φ) *
      jacobiExtended (lam - 1) (lam - 1) j t

/-- For `λ > 1/2`, the Gamma-function coefficients of the addition theorem
`ultrasphericalPolynomial_addition` times `C^{(λ-1/2)}_j(t)` equal the Jacobi coefficient form
`4^j (m-j)! (λ)_j (2j+2λ-1)/(2λ+j-1)_{m+1} P^{(λ-1,λ-1)}_j(t)`. -/
private lemma gegenbauer_gamma_coefficient_eq {lam : ℝ} (hlam : 1 / 2 < lam)
    (m j : ℕ) (t : ℂ) :
    (Gamma (2 * lam - 1) * 4 ^ j * (m - j).factorial *
      Gamma (j + (lam : ℂ)) ^ 2 * (2 * j + 2 * (lam : ℂ) - 1) /
        (Gamma (lam : ℂ) ^ 2 * Gamma (j + m + 2 * (lam : ℂ)))) *
      ultrasphericalPolynomial ((lam : ℂ) - 1 / 2) j t =
        (4 : ℂ) ^ j * (m - j).factorial * pochhammer lam j *
          (2 * j + 2 * lam - 1) / pochhammer (2 * lam + j - 1) (m + 1) *
            jacobiExtended (lam - 1) (lam - 1) j t := by
  have hl : 0 < (lam : ℂ).re := by simp only [ofReal_re]; linarith
  have hb : 0 < (2 * (lam : ℂ) - 1).re := by simp; linarith
  have hbj : 0 < (2 * (lam : ℂ) + j - 1).re := by
    simp
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith [hj]
  have hp := pochhammer_ne_zero_of_re_pos hl j
  have hG := Gamma_ne_zero_of_re_pos hl
  have hGb := Gamma_ne_zero_of_re_pos hb
  have hpb := pochhammer_ne_zero_of_re_pos hb j
  have hden := pochhammer_ne_zero_of_re_pos hbj (m + 1)
  have h1 : Gamma (j + (lam : ℂ)) = pochhammer lam j * Gamma lam := by
    rw [add_comm]
    exact Gamma_add_nat_eq_pochhammer_mul_Gamma hl j
  have h2 : Gamma (2 * (lam : ℂ) + j - 1) =
      pochhammer (2 * (lam : ℂ) - 1) j * Gamma (2 * (lam : ℂ) - 1) := by
    rw [show 2 * (lam : ℂ) + j - 1 = (2 * (lam : ℂ) - 1) + j by ring]
    exact Gamma_add_nat_eq_pochhammer_mul_Gamma hb j
  have h3 : Gamma (j + m + 2 * (lam : ℂ)) =
      pochhammer (2 * (lam : ℂ) + j - 1) (m + 1) *
        Gamma (2 * (lam : ℂ) + j - 1) := by
    rw [show (j : ℂ) + m + 2 * (lam : ℂ) =
      (2 * (lam : ℂ) + j - 1) + (m + 1 : ℕ) by push_cast; ring]
    exact Gamma_add_nat_eq_pochhammer_mul_Gamma hbj (m + 1)
  have hC : ultrasphericalPolynomial ((lam : ℂ) - 1 / 2) j t =
      pochhammer (2 * (lam : ℂ) - 1) j / pochhammer lam j *
        jacobiExtended (lam - 1) (lam - 1) j t := by
    rw [ultrasphericalPolynomial_eq_jacobiPolynomialP j t (by
      simpa only [sub_add_cancel] using hp)]
    rw [show (lam : ℂ) - 1 / 2 + 1 / 2 = lam by ring,
      show 2 * ((lam : ℂ) - 1 / 2) = 2 * lam - 1 by ring,
      show (lam : ℂ) - 1 / 2 - 1 / 2 = lam - 1 by ring,
      jacobiExtended_eq_jacobiPolynomialP (by simp; linarith)]
  rw [hC, h1, h3, h2]
  field_simp

/-- Gegenbauer's addition theorem in Jacobi coefficient form for `λ > 1/2` and real angles. -/
private lemma ultrasphericalPolynomial_addition_real_eq {lam : ℝ} (hlam : 1 / 2 < lam)
    (m : ℕ) (θ φ ψ : ℝ) :
    ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
      Complex.sin θ * Complex.sin φ * Complex.cos ψ) =
        gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ) := by
  have he := ultrasphericalPolynomial_addition hlam m θ φ ψ
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  let term (j : ℕ) : ℂ :=
    (4 : ℂ) ^ j * (m - j).factorial * pochhammer lam j * (2 * j + 2 * lam - 1) /
      pochhammer (2 * lam + j - 1) (m + 1) *
      ((Real.sin θ : ℂ) * Real.sin φ) ^ j *
      ultrasphericalPolynomial (lam + j) (m - j) (Real.cos θ) *
      ultrasphericalPolynomial (lam + j) (m - j) (Real.cos φ) *
      jacobiExtended (lam - 1) (lam - 1) j (Real.cos ψ)
  have hterms : (∑ j ∈ range (m + 1),
      (Gamma (2 * lam - 1) * 4 ^ j * (m - j).factorial *
        Gamma (j + (lam : ℂ)) ^ 2 * (2 * j + 2 * (lam : ℂ) - 1) /
          (Gamma (lam : ℂ) ^ 2 * Gamma (j + m + 2 * (lam : ℂ)))) *
        (Real.sin θ : ℂ) ^ j *
          ultrasphericalPolynomial (j + (lam : ℂ)) (m - j) (Real.cos θ) *
        (Real.sin φ : ℂ) ^ j *
          ultrasphericalPolynomial (j + (lam : ℂ)) (m - j) (Real.cos φ) *
        ultrasphericalPolynomial ((lam : ℂ) - 1 / 2) j (Real.cos ψ)) =
      ∑ j ∈ range (m + 1), term j := by
    apply Finset.sum_congr rfl
    intro j _
    have hc := gegenbauer_gamma_coefficient_eq hlam m j (Real.cos ψ)
    dsimp only [term]
    rw [add_comm (j : ℂ) (lam : ℂ), mul_pow]
    rw [add_comm (j : ℂ) (lam : ℂ)] at hc
    linear_combination ((Real.sin θ : ℂ) ^ j * (Real.sin φ : ℂ) ^ j *
      ultrasphericalPolynomial ((lam : ℂ) + j) (m - j) (Real.cos θ) *
      ultrasphericalPolynomial ((lam : ℂ) + j) (m - j) (Real.cos φ)) * hc
  rw [hterms]
  have hsplit : range (m + 1) = insert 0 (Icc 1 m) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hsplit, sum_insert (by simp)]
  have h0 : term 0 =
      m.factorial / pochhammer (2 * lam) m *
        ultrasphericalPolynomial lam m (Real.cos θ) *
          ultrasphericalPolynomial lam m (Real.cos φ) := by
    dsimp only [term]
    simp only [pow_zero, one_mul, Nat.sub_zero, pochhammer_zero, Nat.cast_zero,
      mul_one, add_zero, jacobiExtended_zero]
    have hl : 0 < (2 * (lam : ℂ) - 1).re := by simp; linarith
    have hn := pochhammer_ne_zero_of_re_pos (z := 2 * (lam : ℂ)) (by simp; linarith) m
    have hb : 2 * (lam : ℂ) - 1 ≠ 0 := ne_zero_of_re_pos hl
    rw [pochhammer_succ_left, show 2 * (lam : ℂ) - 1 + 1 = 2 * lam by ring]
    field_simp
    ring
  rw [h0]
  simp only [gegenbauerAdditionRightSide, term, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Gegenbauer's addition theorem in Jacobi coefficient form for `λ > 1/2`, continued to
complex angles and complex argument by the identity theorem. -/
private lemma ultrasphericalPolynomial_addition_complex_eq {lam : ℝ} (hlam : 1 / 2 < lam)
    (m : ℕ) (θ φ t : ℂ) :
    ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
      Complex.sin θ * Complex.sin φ * t) = gegenbauerAdditionRightSide lam m θ φ t := by
  have hRθ (φ t : ℂ) : Differentiable ℂ fun θ => gegenbauerAdditionRightSide lam m θ φ t := by
    intro θ
    apply AnalyticAt.differentiableAt
    unfold gegenbauerAdditionRightSide
    fun_prop
  have hRφ (θ t : ℂ) : Differentiable ℂ fun φ => gegenbauerAdditionRightSide lam m θ φ t := by
    intro φ
    apply AnalyticAt.differentiableAt
    unfold gegenbauerAdditionRightSide
    fun_prop
  have hRψ (θ φ : ℂ) :
      Differentiable ℂ fun ψ => gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ) := by
    intro ψ
    apply AnalyticAt.differentiableAt
    unfold gegenbauerAdditionRightSide jacobiExtended
    fun_prop
  have hθ (θ : ℂ) (φ ψ : ℝ) :
      ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
        Complex.sin θ * Complex.sin φ * Complex.cos ψ) =
          gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ) := by
    apply congrFun (Complex.eq_of_differentiable_of_eqOn_pos_reals
      (f := fun θ => ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
        Complex.sin θ * Complex.sin φ * Complex.cos ψ))
      (g := fun θ => gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ)) ?_ (hRθ _ _)
        (fun r _ => ultrasphericalPolynomial_addition_real_eq hlam m r φ ψ)) θ
    intro θ
    exact ((analyticAt_ultrasphericalPolynomial _ _ _).comp
      (by fun_prop)).differentiableAt
  have hφ (θ φ : ℂ) (ψ : ℝ) :
      ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
        Complex.sin θ * Complex.sin φ * Complex.cos ψ) =
          gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ) := by
    apply congrFun (Complex.eq_of_differentiable_of_eqOn_pos_reals
      (f := fun φ => ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
        Complex.sin θ * Complex.sin φ * Complex.cos ψ))
      (g := fun φ => gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ)) ?_ (hRφ _ _)
        (fun r _ => hθ θ r ψ)) φ
    intro φ
    exact ((analyticAt_ultrasphericalPolynomial _ _ _).comp
      (by fun_prop)).differentiableAt
  obtain ⟨ψ, rfl⟩ := Complex.cos_surjective t
  apply congrFun (Complex.eq_of_differentiable_of_eqOn_pos_reals
    (f := fun ψ => ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
      Complex.sin θ * Complex.sin φ * Complex.cos ψ))
    (g := fun ψ => gegenbauerAdditionRightSide lam m θ φ (Complex.cos ψ)) ?_ (hRψ _ _)
      (fun r _ => hφ θ φ r)) ψ
  intro ψ
  exact ((analyticAt_ultrasphericalPolynomial _ _ _).comp
    (by fun_prop)).differentiableAt

/-- The right side of the addition theorem is analytic in the parameter on `Re λ > 0`. -/
private lemma analyticOnNhd_gegenbauerAdditionRightSide (m : ℕ) (θ φ t : ℂ) :
    AnalyticOnNhd ℂ (fun lam => gegenbauerAdditionRightSide lam m θ φ t)
      {lam : ℂ | 0 < lam.re} := by
  intro a ha
  have haR : 0 < a.re := ha
  have hP (f : ℂ → ℂ) (hf : Differentiable ℂ f) (k : ℕ) :
      AnalyticAt ℂ (fun z => pochhammer (f z) k) a :=
    ((ascPochhammer ℂ k).differentiable.comp hf).analyticAt a
  have hC (k : ℕ) (x : ℂ) : AnalyticAt ℂ (fun z => ultrasphericalPolynomial z k x) a :=
    analyticOnNhd_ultrasphericalPolynomial_param k x a (by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      linarith)
  unfold gegenbauerAdditionRightSide
  refine (((analyticAt_const.div (hP (fun z => 2 * z) (by fun_prop) m) ?_).mul
    (hC m (Complex.cos θ))).mul (hC m (Complex.cos φ))).add ?_
  · exact pochhammer_ne_zero_of_re_pos (by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) ha) m
  · refine Finset.analyticAt_fun_sum (Icc 1 m) fun j hj => ?_
    have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
    have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hd : pochhammer (2 * a + j - 1) (m + 1) ≠ 0 :=
      pochhammer_ne_zero_of_re_pos (by simp; linarith [hjR, haR]) (m + 1)
    have hJ : AnalyticAt ℂ (fun z => jacobiExtended (z - 1) (z - 1) j t) a := by
      unfold jacobiExtended
      refine analyticAt_const.mul (Finset.analyticAt_fun_sum (range (j + 1)) fun k _ => ?_)
      exact ((((hP (fun z => z - 1 + j - k + 1) (by fun_prop) k).div_const.mul
        ((hP (fun z => z - 1 + k + 1) (by fun_prop) (j - k)).div_const)).mul
          analyticAt_const).mul analyticAt_const)
    have hCj (x : ℂ) : AnalyticAt ℂ (fun z => ultrasphericalPolynomial (z + j) (m - j) x) a :=
      (analyticOnNhd_ultrasphericalPolynomial_param (m - j) x (a + j) (by
        simp only [Set.mem_ofPred_eq, add_re, natCast_re]
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith [hj0, haR])).comp (f := fun z : ℂ => z + (j : ℂ))
        (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z + (j : ℂ)) a)
    have hn : AnalyticAt ℂ (fun z =>
        (4 : ℂ) ^ j * (m - j).factorial * pochhammer z j * (2 * j + 2 * z - 1) /
          pochhammer (2 * z + j - 1) (m + 1)) a :=
      ((analyticAt_const.mul (hP id differentiable_id j)).mul
        (by fun_prop)).div (hP (fun z => 2 * z + j - 1) (by fun_prop) (m + 1)) hd
    exact ((((hn.mul analyticAt_const).mul (hCj (Complex.cos θ))).mul
      (hCj (Complex.cos φ))).mul hJ)

/-- Gegenbauer's addition theorem (DLMF 18.18.8; Andrews–Askey–Roy, *Special Functions*,
Theorem 9.8.1, pp. 459–463) for every `λ > 0`, with complex angles `θ`, `φ` and complex
argument `t` in place of `cos ψ`:
`C^{(λ)}_m(cos θ cos φ + sin θ sin φ t) = m!/(2λ)_m C^{(λ)}_m(cos θ) C^{(λ)}_m(cos φ) +
∑_{j=1}^m 4^j (m-j)! (λ)_j (2j+2λ-1)/(2λ+j-1)_{m+1} (sin θ sin φ)^j
C^{(λ+j)}_{m-j}(cos θ) C^{(λ+j)}_{m-j}(cos φ) P^{(λ-1,λ-1)}_j(t)`.
DLMF writes the angular factor as `C^{(λ-1/2)}_j(cos ψ)`, a multiple of `P^{(λ-1,λ-1)}_j`;
the Jacobi form cancels the removable singularity of the coefficients at `λ = 1/2`. -/
@[dlmf 18.18.E8 "different form: Jacobi `P^{(λ-1,λ-1)}_j(t)` for `C^{(λ-1/2)}_j(cos ψ)`, \
  complex angles and argument"]
theorem ultrasphericalPolynomial_addition_of_pos {lam : ℝ} (hlam : 0 < lam)
    (m : ℕ) (θ φ t : ℂ) :
    ultrasphericalPolynomial lam m (Complex.cos θ * Complex.cos φ +
      Complex.sin θ * Complex.sin φ * t) =
      m.factorial / pochhammer (2 * lam) m *
        ultrasphericalPolynomial lam m (Complex.cos θ) *
          ultrasphericalPolynomial lam m (Complex.cos φ) +
      ∑ j ∈ Icc 1 m,
        (4 : ℂ) ^ j * (m - j).factorial * pochhammer lam j * (2 * j + 2 * lam - 1) /
          pochhammer (2 * lam + j - 1) (m + 1) *
          (Complex.sin θ * Complex.sin φ) ^ j *
          ultrasphericalPolynomial (lam + j) (m - j) (Complex.cos θ) *
          ultrasphericalPolynomial (lam + j) (m - j) (Complex.cos φ) *
          jacobiExtended (lam - 1) (lam - 1) j t := by
  let F : ℂ → ℂ := fun a => ultrasphericalPolynomial a m
    (Complex.cos θ * Complex.cos φ + Complex.sin θ * Complex.sin φ * t)
  let G : ℂ → ℂ := fun a => gegenbauerAdditionRightSide a m θ φ t
  have hf : AnalyticOnNhd ℂ F {a : ℂ | 0 < a.re} := by
    intro a ha
    exact analyticOnNhd_ultrasphericalPolynomial_param _ _ a (by
      have haR : 0 < a.re := ha
      simp only [Set.mem_ofPred_eq]
      linarith)
  have hg : AnalyticOnNhd ℂ G {a : ℂ | 0 < a.re} :=
    analyticOnNhd_gegenbauerAdditionRightSide m θ φ t
  have ht : Filter.Tendsto (fun r : ℝ => (r : ℂ)) (nhdsWithin 1 {1}ᶜ)
      (nhdsWithin (1 : ℂ) {1}ᶜ) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun r hr =>
      Complex.ofReal_injective.ne hr
  have hev : ∀ᶠ r : ℝ in nhdsWithin 1 {1}ᶜ, F r = G r := by
    filter_upwards [nhdsWithin_le_nhds
      (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr
    exact ultrasphericalPolynomial_addition_complex_eq hr m θ φ t
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) (ht.frequently hev.frequently) hlam

/-- The normalized Gegenbauer polynomial tends to the Chebyshev polynomial as the
parameter tends to zero from above. Andrews–Askey–Roy, *Special Functions*,
§§6.7 and 9.8.
This is the dimension-two interpretation of the normalized zonal harmonic. -/
theorem tendsto_ultrasphericalPolynomial_div_at_one_zero (n : ℕ) (x : ℂ) :
    Tendsto (fun lam : ℝ =>
      ultrasphericalPolynomial lam n x / ultrasphericalPolynomial lam n 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.Chebyshev.T ℂ n).eval x)) := by
  by_cases hn : n = 0
  · subst n
    simpa only [ultrasphericalPolynomial_zero, div_self one_ne_zero, Nat.cast_zero,
      Polynomial.Chebyshev.T_zero, Polynomial.eval_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))
  have ht : Tendsto (fun lam : ℝ => (lam : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [ofReal_zero] using
        (continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (ofReal_ne_zero.mpr (ne_of_gt hlam) : (lam : ℂ) ≠ 0)
  have h := ((ultrasphericalPolynomial_limit_chebyshev n x).div
    (ultrasphericalPolynomial_limit_chebyshev n 1)
      (by simp [hn, Polynomial.Chebyshev.T_eval_one])).comp ht
  have h' : Tendsto (fun lam : ℝ =>
      (((n : ℂ) + lam) / lam * ultrasphericalPolynomial lam n x) /
        (((n : ℂ) + lam) / lam * ultrasphericalPolynomial lam n 1))
      (𝓝[>] 0) (𝓝 ((Polynomial.Chebyshev.T ℂ n).eval x)) := by
    simpa [hn, Pi.div_def, Function.comp_def, Polynomial.Chebyshev.T_eval_one] using h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have hlam : 0 < lam := hlam
  have hnum : (n : ℂ) + lam ≠ 0 := by
    apply ne_of_apply_ne Complex.re
    simp only [add_re, natCast_re, ofReal_re, zero_re]
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith [hnR]
  have hs : ((n : ℂ) + lam) / lam ≠ 0 := div_ne_zero hnum (ofReal_ne_zero.mpr hlam.ne')
  exact mul_div_mul_left _ _ hs

end DLMF.SphericalHarmonics
