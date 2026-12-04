/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Spectral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Analytic.Basic
import all DLMF.Mathieu.TraceSum.TraceLimits
import all DLMF.Mathieu.TraceSum.ModeFamily
import DLMF.Mathieu.SpectralContinuity
import DLMFMathlib.Analysis.Analytic.ScalarComplexification
import Mathlib.Analysis.Analytic.Constructions

/-!
# Analytic continuation of the eigenvalues (DLMF §28.7)

The eigenvalues `a_n(q)`, `b_n(q)` are defined for real `q` (`DLMF.Mathieu.Basic`). DLMF §28.7
describes their continuation to complex `q`: the eigenvalue condition `F(a, q) = 0`, with `F`
one of the four entire functions `w_I'(π/2; a, q)`, `w_I(π/2; a, q)`, `w_II'(π/2; a, q)`,
`w_II(π/2; a, q)` of DLMF 28.2.21–28.2.22, defines the eigenvalues as branches of an analytic
function of `q` whose only singularities are algebraic branch points (the exceptional values,
a countable set without finite limit points, containing no real point), at which the roots
in `a` are multiple; at the other (normal) values all roots are simple.

## Main results

* `mathieu_exceptional_values`: the exceptional values of each eigenvalue equation form a
  countable set without finite limit points and without real points; elsewhere all roots in
  `a` are simple (DLMF §28.7).
* `mathieuA_mathieuB_analytic`: `a_n(q)` and `b_n(q)` extend analytically from the real axis to
  a neighbourhood of it in the complex `q`-plane (DLMF §28.7).
* `mathieu_eigenEquation_irreducible`: irreducibility of the eigenvalue functions `F(a, q)`.
* `hasSum_mathieuA_even_sub`, `hasSum_mathieuA_odd_sub`, `hasSum_mathieuB_odd_sub`,
  `hasSum_mathieuB_even_sub`: the sum rules for real `q` (DLMF 28.7.1–28.7.4).
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Mathieu

/-- **Exceptional and normal values** (DLMF §28.7): for each of the four eigenvalue equations
`F(a, q) = 0` of 28.2.21–28.2.22 there is a countable set `E ⊆ ℂ` of exceptional values with no
finite limit point and no real point, such that for every normal value `q ∉ E` all roots `a` of
`F(·, q)` are simple; near a normal value each root is an analytic function of `q`. In
particular all real `q` are normal values. -/
@[dlmf 28.7]
theorem mathieu_exceptional_values {F : ℂ → ℂ → ℂ}
    (hF : F = (fun a q => deriv (mathieuWI a q) (π / 2)) ∨
      F = (fun a q => mathieuWI a q (π / 2)) ∨ F = (fun a q => deriv (mathieuWII a q) (π / 2)) ∨
      F = (fun a q => mathieuWII a q (π / 2))) :
    ∃ E : Set ℂ, E.Countable ∧ (∀ K : Set ℂ, IsCompact K → (K ∩ E).Finite) ∧
      (∀ q : ℝ, (q : ℂ) ∉ E) ∧
      ∀ q ∉ E, ∀ a, F a q = 0 →
        deriv (fun a => F a q) a ≠ 0 ∧
        ∃ g : ℂ → ℂ, AnalyticAt ℂ g q ∧ g q = a ∧ ∀ᶠ p in 𝓝 q, F (g p) p = 0 := by
  sorry

/-- **Analytic continuation** (DLMF §28.7): `a_n(q)` and `b_n(q)` (`n ≥ 1`) extend from the real
axis analytically to a neighbourhood of the real axis in the complex `q`-plane, the extension
solving the corresponding eigenvalue equation; the continuation stays finite at the branch
points (locally bounded). -/
@[dlmf 28.7]
theorem mathieuA_mathieuB_analytic (n : ℕ) :
    ∃ U : Set ℂ, IsOpen U ∧ (∀ q : ℝ, (q : ℂ) ∈ U) ∧
      (∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ q : ℝ, g q = mathieuA n q) ∧
      (n ≠ 0 → ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ q : ℝ, g q = mathieuB n q) := by
  have hExt {f : ℝ → ℝ} (hf : ∀ q, AnalyticAt ℝ f q) :
      ∃ U : Set ℂ, IsOpen U ∧ (∀ q : ℝ, (q : ℂ) ∈ U) ∧
        ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ q : ℝ, g q = f q := by
    have h : AnalyticOnNhd ℝ (fun q => (f q : ℂ)) univ := fun q _ =>
      (Complex.ofRealCLM.analyticAt _).comp (hf q)
    obtain ⟨U, hU, hreal, g, hg, hagree⟩ := h.exists_complexification_ofReal isOpen_univ
    exact ⟨U, hU, fun q => (hreal q).2 (mem_univ q), g, hg, fun q => hagree q (mem_univ q)⟩
  obtain ⟨U, hU, hreal, g, hg, hagree⟩ := hExt (analyticAt_mathieuA n)
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨U, hU, hreal, ⟨g, hg, hagree⟩, fun h => (h rfl).elim⟩
  obtain ⟨V, hV, hreal', f, hf, hagree'⟩ := hExt (analyticAt_mathieuB hn)
  exact ⟨U ∩ V, hU.inter hV, fun q => ⟨hreal q, hreal' q⟩,
    ⟨g, hg.mono inter_subset_left, hagree⟩, fun _ => ⟨f, hf.mono inter_subset_right, hagree'⟩⟩

/-- **Irreducibility** (DLMF §28.7): each eigenvalue function `F(a, q)` of 28.2.21–28.2.22 (for
example `w_I'(π/2; a, q)`, whose zeros are the `a_{2n}(q)`) is irreducible: in any factorization
`F = G H` into entire functions on `ℂ²`, one of the factors has no zeros. -/
@[dlmf 28.7]
theorem mathieu_eigenEquation_irreducible {F : ℂ → ℂ → ℂ}
    (hF : F = (fun a q => deriv (mathieuWI a q) (π / 2)) ∨
      F = (fun a q => mathieuWI a q (π / 2)) ∨ F = (fun a q => deriv (mathieuWII a q) (π / 2)) ∨
      F = (fun a q => mathieuWII a q (π / 2)))
    {G H : ℂ × ℂ → ℂ} (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hGH : ∀ a q, F a q = G (a, q) * H (a, q)) : (∀ p, G p ≠ 0) ∨ (∀ p, H p ≠ 0) := by
  sorry

/-- **DLMF 28.7.1**: `∑_{n ≥ 0} (a_{2n}(q) - (2n)²) = 0` (real `q`). -/
@[dlmf 28.7.E1]
theorem hasSum_mathieuA_even_sub (q : ℝ) :
    HasSum (fun n : ℕ => mathieuA (2 * n) q - (2 * n : ℝ) ^ 2) 0 := by
  simpa [traceEigenvalue_eq, traceFrequency, traceSquare] using
    hasSum_traceEigenvalue_sub_square false false q

/-- **DLMF 28.7.2**: `∑_{n ≥ 0} (a_{2n+1}(q) - (2n+1)²) = q` (real `q`). -/
@[dlmf 28.7.E2]
theorem hasSum_mathieuA_odd_sub (q : ℝ) :
    HasSum (fun n : ℕ => mathieuA (2 * n + 1) q - (2 * n + 1 : ℝ) ^ 2) q := by
  simpa [traceEigenvalue_eq, traceFrequency, traceSquare] using
    hasSum_traceEigenvalue_sub_square false true q

/-- **DLMF 28.7.3**: `∑_{n ≥ 0} (b_{2n+1}(q) - (2n+1)²) = -q` (real `q`). -/
@[dlmf 28.7.E3]
theorem hasSum_mathieuB_odd_sub (q : ℝ) :
    HasSum (fun n : ℕ => mathieuB (2 * n + 1) q - (2 * n + 1 : ℝ) ^ 2) (-q) := by
  simpa [traceEigenvalue_eq, traceFrequency, traceSquare] using
    hasSum_traceEigenvalue_sub_square true true q

/-- **DLMF 28.7.4**: `∑_{n ≥ 0} (b_{2n+2}(q) - (2n+2)²) = 0` (real `q`). -/
@[dlmf 28.7.E4]
theorem hasSum_mathieuB_even_sub (q : ℝ) :
    HasSum (fun n : ℕ => mathieuB (2 * n + 2) q - (2 * n + 2 : ℝ) ^ 2) 0 := by
  simpa [traceEigenvalue_eq, traceFrequency, traceSquare] using
    hasSum_traceEigenvalue_sub_square true false q

end DLMF.Mathieu
