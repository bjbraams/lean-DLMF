/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import DLMF.Mathieu.Basic.InceParity
import DLMF.Mathieu.Basic.InceEquation
import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ince polynomials: reduction of the specification (DLMF §28.31(ii))

Reduction of `inceC_spec`, `inceS_spec` to the existence, for each admissible `m`, of a
nontrivial cosine (sine) Ince polynomial solution with exactly `m` zeros in `[0, π)`.

* Solutions of Ince's equation with zero Cauchy data vanish; zeros of nontrivial solutions are
  simple; two cosine (sine) Ince polynomial solutions with the same `η` are proportional.
* The normalized solution (28.31.12, sign condition) exists and is unique.
* `inceC_spec_of_core`, `inceS_spec_of_core`: the specifications from existence and completeness.
* Completeness follows from existence: eigenvectors of Ince's operator for distinct eigenvalues
  are linearly independent in the span of `|K|` functions (`card_le_of_isInceSolution`).
* `inceC_spec_of_exists`, `inceS_spec_of_exists`, and `cos_exists_of_count` (pigeonhole).
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.Mathieu

/-- A solution of Ince's equation with zero Cauchy data at `x` vanishes identically. -/
theorem IsInceSolution.eq_zero_of {ξ η p : ℂ} {f : ℂ → ℂ} (hf : IsInceSolution ξ η p f) {x : ℂ}
    (h0 : f x = 0) (h1 : deriv f x = 0) : f = 0 := by
  have hode : ∀ᶠ w in 𝓝 x, deriv (deriv f) w =
      (fun z => -(ξ * Complex.sin (2 * z))) w * deriv f w +
      (fun z => -(η - p * ξ * Complex.cos (2 * z))) w * f w :=
    Eventually.of_forall fun w => by rw [(hf.2 w).deriv]; ring
  have hs : Differentiable ℂ (fun z => -(ξ * Complex.sin (2 * z))) :=
    ((differentiable_const ξ).mul
      (Complex.differentiable_sin.comp (differentiable_id.const_mul 2))).neg
  have hc : Differentiable ℂ (fun z => -(η - p * ξ * Complex.cos (2 * z))) :=
    ((differentiable_const η).sub ((differentiable_const _).mul
      (Complex.differentiable_cos.comp (differentiable_id.const_mul 2)))).neg
  have hgerm := (Differentiable.analyticAt hf.1 x).eventuallyEq_zero_of_deriv_deriv_eq
    (hs.analyticAt x) (hc.analyticAt x) hode h0 h1
  have han : AnalyticOnNhd ℂ f univ := fun z _ => Differentiable.analyticAt hf.1 z
  funext z
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x)
    hgerm (mem_univ z)

/-- Zeros of a nontrivial solution of Ince's equation are simple. -/
theorem IsInceSolution.deriv_ne_zero {ξ η p : ℂ} {f : ℂ → ℂ} (hf : IsInceSolution ξ η p f)
    (hne : ∃ z, f z ≠ 0) {x : ℂ} (h0 : f x = 0) : deriv f x ≠ 0 := fun h1 => by
  obtain ⟨z, hz⟩ := hne
  exact hz (congrFun (hf.eq_zero_of h0 h1) z)

/-- Linear combinations of solutions of Ince's equation are solutions. -/
theorem IsInceSolution.linear_comb {ξ η p : ℂ} {f g : ℂ → ℂ} (hf : IsInceSolution ξ η p f)
    (hg : IsInceSolution ξ η p g) (a b : ℂ) :
    IsInceSolution ξ η p (fun z => a * f z + b * g z) := by
  have hd : deriv (fun z => a * f z + b * g z) = fun z => a * deriv f z + b * deriv g z :=
    funext fun z => (((hf.1 z).hasDerivAt.const_mul a).add
      ((hg.1 z).hasDerivAt.const_mul b)).deriv
  refine ⟨((differentiable_const a).mul hf.1).add ((differentiable_const b).mul hg.1),
    fun z => ?_⟩
  rw [hd]
  exact (((hf.2 z).const_mul a).add ((hg.2 z).const_mul b)).congr_deriv (by ring)

/-- The derivative of an even function vanishes at `0`. -/
theorem deriv_zero_of_even' {f : ℂ → ℂ} (hf : ∀ z, f (-z) = f z) : deriv f 0 = 0 := by
  have h := deriv_comp_neg (f := f) (x := 0)
  rw [show (fun x => f (-x)) = f from funext hf, neg_zero] at h
  linear_combination h / 2

/-- A nontrivial cosine Ince polynomial solving Ince's equation does not vanish at `0`. -/
theorem IsInceCosPoly.apply_zero_ne {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ} (hc : IsInceCosPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) : f 0 ≠ 0 :=
  fun h0 => hs.deriv_ne_zero hne h0 (deriv_zero_of_even' hc.neg_eq)

/-- Two cosine Ince polynomial solutions with the same `η` are proportional. -/
theorem IsInceCosPoly.eq_mul {p : ℕ} {ξ η : ℂ} {f g : ℂ → ℂ} (hc : IsInceCosPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) (hc' : IsInceCosPoly p g)
    (hs' : IsInceSolution ξ η p g) : ∀ z, g z = g 0 / f 0 * f z := by
  have hf0 := hc.apply_zero_ne hs hne
  have hD := hs'.linear_comb hs 1 (-(g 0 / f 0))
  have hev : ∀ z, (fun z => 1 * g z + -(g 0 / f 0) * f z) (-z) =
      (fun z => 1 * g z + -(g 0 / f 0) * f z) z := fun z => by
    simp only [hc.neg_eq, hc'.neg_eq]
  have h0 : (fun z => 1 * g z + -(g 0 / f 0) * f z) 0 = 0 := by
    simp only; field_simp; ring
  intro z
  have := congrFun (hD.eq_zero_of h0 (deriv_zero_of_even' hev)) z
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- The zero count is invariant under multiplication by a nonzero constant. -/
theorem zerosIco_const_mul {f : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0) :
    zerosIco (fun z => s * f z) = zerosIco f := by
  simp only [zerosIco_def, mul_eq_zero, hs, false_or]

/-- A cosine Ince polynomial is real on the real axis. -/
theorem IsInceCosPoly.ofReal_re' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (x : ℝ) :
    ((f x).re : ℂ) = f x := by
  obtain ⟨A, hA⟩ := hf
  have h : f x = ((∑ k ∈ inceFrequencies p, A k * Real.cos (k * x) : ℝ) : ℂ) := by
    rw [hA]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- A real multiple of a cosine Ince polynomial is a cosine Ince polynomial. -/
theorem IsInceCosPoly.const_mul {p : ℕ} {f : ℂ → ℂ} (hf : IsInceCosPoly p f) (t : ℝ) :
    IsInceCosPoly p (fun z => t * f z) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨fun k => t * A k, fun z => ?_⟩
  dsimp only
  rw [hA, Finset.mul_sum]
  push_cast
  simp only [mul_assoc]

/-- The normalization integral of a continuous function real on `ℝ` and nonzero at `0` is a
positive real number. -/
theorem integral_sq_eq_pos {f : ℂ → ℂ} (hcont : Continuous f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) (h0 : f 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = r := by
  set u : ℝ → ℝ := fun x => (f x).re
  have hu : Continuous u := Complex.continuous_re.comp (hcont.comp Complex.continuous_ofReal)
  refine ⟨∫ x in (0 : ℝ)..2 * Real.pi, u x ^ 2, ?_, ?_⟩
  · refine intervalIntegral.integral_pos (by positivity) (hu.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    have : u 0 ≠ 0 := fun h => h0 (by
      have h1 := hr 0
      simp only [u, Complex.ofReal_zero] at h h1
      rw [← h1, h, Complex.ofReal_zero])
    positivity
  · rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [u]; push_cast; rw [hr x]

/-- A constant multiple of a solution of Ince's equation is a solution. -/
theorem IsInceSolution.const_mul' {ξ η p : ℂ} {f : ℂ → ℂ} (hf : IsInceSolution ξ η p f)
    (c : ℂ) : IsInceSolution ξ η p (fun z => c * f z) := by
  have hdc : deriv (fun z => c * f z) = fun z => c * deriv f z :=
    funext fun z => deriv_const_mul c (hf.1 z)
  refine ⟨(differentiable_const c).mul hf.1, fun z => ?_⟩
  rw [hdc]
  exact ((hf.2 z).const_mul c).congr_deriv (by ring)

/-- The normalization integral of a real multiple. -/
theorem norm_integral_const_mul {f : ℂ → ℂ} {r : ℝ}
    (hI : ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = r) (t : ℝ) :
    (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, ((t : ℂ) * f x) ^ 2 =
      ((t ^ 2 * r / Real.pi : ℝ) : ℂ) := by
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, hI]
  push_cast
  ring

/-- **Normalized cosine solution.** A nontrivial cosine Ince polynomial solution `F` determines
a unique cosine Ince polynomial solution with the same `η`, normalized by 28.31.12 and
positive at `0`. -/
theorem existsUnique_normalized_cos {p : ℕ} {ξ η : ℂ} {F : ℂ → ℂ} (hc : IsInceCosPoly p F)
    (hs : IsInceSolution ξ η p F) (hne : ∃ z, F z ≠ 0) :
    ∃! f : ℂ → ℂ, IsInceCosPoly p f ∧ IsInceSolution ξ η p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (f 0).re := by
  have hF0 := hc.apply_zero_ne hs hne
  obtain ⟨r, hr, hI⟩ := integral_sq_eq_pos hs.1.continuous hc.ofReal_re' hF0
  set u0 := (F 0).re
  have hu0 : (u0 : ℂ) = F 0 := by simpa using hc.ofReal_re' 0
  have hu0' : u0 ≠ 0 := fun h => hF0 (by rw [← hu0, h, Complex.ofReal_zero])
  set c : ℝ := (if 0 < u0 then 1 else -1) * √(Real.pi / r)
  have hsq : √(Real.pi / r) ^ 2 = Real.pi / r := Real.sq_sqrt (by positivity)
  have hspos : 0 < √(Real.pi / r) := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 * r / Real.pi = 1 := by
    simp only [c, mul_pow, hsq]
    split_ifs <;> field_simp
  have hcu : 0 < c * u0 := by
    simp only [c]
    split_ifs with h
    · positivity
    · have : u0 < 0 := lt_of_le_of_ne (not_lt.mp h) hu0'
      nlinarith
  refine ⟨fun z => c * F z, ⟨hc.const_mul c, hs.const_mul' c, ?_, ?_⟩, ?_⟩
  · rw [norm_integral_const_mul hI, hc2, Complex.ofReal_one]
  · simp only [← hu0]; rw [← Complex.ofReal_mul, Complex.ofReal_re]; exact hcu
  rintro g ⟨hgc, hgs, hgn, hgp⟩
  have heq := hc.eq_mul hs hne hgc hgs
  set v0 := (g 0).re
  have hv0 : (v0 : ℂ) = g 0 := by simpa using hgc.ofReal_re' 0
  set t : ℝ := v0 / u0
  have ht : g 0 / F 0 = t := by simp only [t]; push_cast; rw [hu0, hv0]
  have hgt : g = fun z => t * F z := funext fun z => by rw [heq z, ht]
  rw [hgt, norm_integral_const_mul hI] at hgn
  have ht2 : t ^ 2 * r / Real.pi = 1 := by exact_mod_cast hgn
  have htu : 0 < t * u0 := by
    simp only [t]; rw [div_mul_cancel₀ _ hu0']; exact hgp
  have htc : t = c := by
    have h1 : t ^ 2 = c ^ 2 := by
      field_simp at ht2 hc2
      exact mul_right_cancel₀ hr.ne' (by linear_combination ht2 - hc2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
    · exact h
    · rw [h] at htu; nlinarith
  rw [hgt, htc]

/-- Two nontrivial cosine Ince polynomial solutions with the same `η` have the same number of
zeros in `[0, π)`. -/
theorem IsInceCosPoly.zerosIco_eq {p : ℕ} {ξ η : ℂ} {f g : ℂ → ℂ} (hc : IsInceCosPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) (hc' : IsInceCosPoly p g)
    (hs' : IsInceSolution ξ η p g) (hne' : ∃ z, g z ≠ 0) : zerosIco g = zerosIco f := by
  have h := hc.eq_mul hs hne hc' hs'
  have hs0 : g 0 / f 0 ≠ 0 :=
    div_ne_zero (hc'.apply_zero_ne hs' hne') (hc.apply_zero_ne hs hne)
  rw [show g = fun z => g 0 / f 0 * f z from funext h, zerosIco_const_mul hs0]

section CosCore

variable {p : ℕ} {ξ : ℝ} {η : ℕ → ℝ} {F : ℕ → ℂ → ℂ}

/-- Under the core hypotheses (an eigenfunction with exactly `m` zeros for every admissible
`m`, and completeness), `a_p^m(ξ)` is the eigenvalue of the eigenfunction with `m` zeros. -/
theorem inceA_eq_of_core
    (hF : ∀ m, m ≤ p → m % 2 = p % 2 → IsInceCosPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (hcomp : ∀ η' : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) →
      ∃ m, m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m)
    {m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) : inceA p m ξ = η m := by
  have hu : ∃! η' : ℝ, ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ η' p f ∧ zerosIco f = m := by
    refine ⟨η m, ⟨F m, hF m hm hpm⟩, ?_⟩
    rintro η' ⟨g, hgc, hgne, hgs, hgz⟩
    obtain ⟨m'', hm'', hpm'', he⟩ := hcomp η' ⟨g, hgc, hgne, hgs⟩
    obtain ⟨h1, h2, h3, h4⟩ := hF m'' hm'' hpm''
    rw [he] at hgs
    have := h1.zerosIco_eq h3 h2 hgc hgs hgne
    rw [hgz, h4] at this
    subst this
    exact_mod_cast he
  rw [inceA_def, dite_eq_left_of_eq_true (eq_true hu)]
  exact hu.unique hu.choose_spec.1 ⟨F m, hF m hm hpm⟩

/-- **Reduction of `inceC_spec`** to the core hypotheses: for every admissible `m` a
nontrivial cosine Ince polynomial solution with exactly `m` zeros in `[0, π)` (eigenvalue
`η m`), and completeness (every `η` with a nontrivial cosine Ince polynomial solution is one of
the `η m`). -/
theorem inceC_spec_of_core
    (hF : ∀ m, m ≤ p → m % 2 = p % 2 → IsInceCosPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (hcomp : ∀ η' : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) →
      ∃ m, m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m)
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
  have hA := fun {m} => inceA_eq_of_core (m := m) hF hcomp
  obtain ⟨h1, h2, h3, h4⟩ := hF m hm hpm
  rw [← hA hm hpm] at h3
  have hU := existsUnique_normalized_cos h1 h3 h2
  have hG : (fun z => inceC p m z ξ) = hU.choose := funext fun z => by
    rw [inceC_def, dite_eq_left_of_eq_true (eq_true hU)]
  obtain ⟨hGc, hGs, hGn, hGp⟩ := hU.choose_spec.1
  rw [← hG] at hGc hGs hGn hGp
  have hGne : ∃ z, inceC p m z ξ ≠ 0 := ⟨0, fun h => by simp [h] at hGp⟩
  refine ⟨hGc, hGs, ?_, fun x _ hx => hGs.deriv_ne_zero hGne hx, hGn, hGp, ?_, ?_⟩
  · rw [h1.zerosIco_eq h3 h2 hGc hGs hGne, h4]
  · intro m' hm' hpm' hne he
    rw [hA hm' hpm', hA hm hpm] at he
    obtain ⟨k1, k2, k3, k4⟩ := hF m' hm' hpm'
    rw [he] at k3
    rw [hA hm hpm] at h3
    exact hne (by rw [← k4, ← h4, h1.zerosIco_eq h3 h2 k1 k3 k2])
  · intro η' hη'
    obtain ⟨m', hm', hpm', he⟩ := hcomp η' hη'
    exact ⟨m', hm', hpm', by rw [he, hA hm' hpm']⟩

end CosCore

/-! ### The sine case -/

/-- A sine Ince polynomial is real on the real axis. -/
theorem IsInceSinPoly.ofReal_re' {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (x : ℝ) :
    ((f x).re : ℂ) = f x := by
  obtain ⟨B, hB⟩ := hf
  have h : f x = ((∑ k ∈ inceFrequencies p, B k * Real.sin (k * x) : ℝ) : ℂ) := by
    rw [hB]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- A real multiple of a sine Ince polynomial is a sine Ince polynomial. -/
theorem IsInceSinPoly.const_mul {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) (t : ℝ) :
    IsInceSinPoly p (fun z => t * f z) := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨fun k => t * B k, fun z => ?_⟩
  dsimp only
  rw [hB, Finset.mul_sum]
  push_cast
  simp only [mul_assoc]

/-- A sine Ince polynomial vanishes at `0`. -/
theorem IsInceSinPoly.apply_zero {p : ℕ} {f : ℂ → ℂ} (hf : IsInceSinPoly p f) : f 0 = 0 := by
  have h := hf.neg_eq 0
  rw [neg_zero] at h
  linear_combination h / 2

/-- The derivative at a real point of an entire function real on `ℝ` is real. -/
theorem deriv_ofReal_re {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) (x : ℝ) : ((deriv f x).re : ℂ) = deriv f x := by
  have h1 := (hd x).hasDerivAt.real_of_complex
  have h3 := h1.ofReal_comp
  simp only [hr] at h3
  exact h3.unique (hd x).hasDerivAt.comp_ofReal

/-- A nontrivial sine Ince polynomial solution has nonzero derivative at `0`. -/
theorem IsInceSinPoly.deriv_zero_ne {p : ℕ} {ξ η : ℂ} {f : ℂ → ℂ} (hc : IsInceSinPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) : deriv f 0 ≠ 0 :=
  hs.deriv_ne_zero hne hc.apply_zero

/-- Two sine Ince polynomial solutions with the same `η` are proportional. -/
theorem IsInceSinPoly.eq_mul {p : ℕ} {ξ η : ℂ} {f g : ℂ → ℂ} (hc : IsInceSinPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) (hc' : IsInceSinPoly p g)
    (hs' : IsInceSolution ξ η p g) : ∀ z, g z = deriv g 0 / deriv f 0 * f z := by
  have hf0 := hc.deriv_zero_ne hs hne
  set s := deriv g 0 / deriv f 0
  have hD := hs'.linear_comb hs 1 (-s)
  have h0 : (fun z => 1 * g z + -s * f z) 0 = 0 := by
    simp only [hc.apply_zero, hc'.apply_zero]; ring
  have hh : HasDerivAt (fun z => 1 * g z + -s * f z) (1 * deriv g 0 + -s * deriv f 0) 0 :=
    ((hs'.1 0).hasDerivAt.const_mul 1).add ((hs.1 0).hasDerivAt.const_mul (-s))
  have h1 : deriv (fun z => 1 * g z + -s * f z) 0 = 0 := by
    rw [hh.deriv]; simp only [s]; field_simp; ring
  intro z
  have := congrFun (hD.eq_zero_of h0 h1) z
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- Two nontrivial sine Ince polynomial solutions with the same `η` have the same number of
zeros in `[0, π)`. -/
theorem IsInceSinPoly.zerosIco_eq {p : ℕ} {ξ η : ℂ} {f g : ℂ → ℂ} (hc : IsInceSinPoly p f)
    (hs : IsInceSolution ξ η p f) (hne : ∃ z, f z ≠ 0) (hc' : IsInceSinPoly p g)
    (hs' : IsInceSolution ξ η p g) (hne' : ∃ z, g z ≠ 0) : zerosIco g = zerosIco f := by
  have h := hc.eq_mul hs hne hc' hs'
  have hs0 : deriv g 0 / deriv f 0 ≠ 0 :=
    div_ne_zero (hc'.deriv_zero_ne hs' hne') (hc.deriv_zero_ne hs hne)
  rw [show g = fun z => deriv g 0 / deriv f 0 * f z from funext h, zerosIco_const_mul hs0]

/-- A nontrivial solution of Ince's equation does not vanish identically on `[0, 2π]`. -/
theorem IsInceSolution.exists_ne_zero_Icc {ξ η p : ℂ} {f : ℂ → ℂ} (hs : IsInceSolution ξ η p f)
    (hne : ∃ z, f z ≠ 0) : ∃ c ∈ Icc (0 : ℝ) (2 * Real.pi), f c ≠ 0 := by
  by_contra h
  push Not at h
  have hπ : Real.pi ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hev : (fun t : ℝ => f t) =ᶠ[𝓝 Real.pi] fun _ => 0 :=
    Filter.eventually_of_mem (Icc_mem_nhds Real.pi_pos (by linarith [Real.pi_pos])) h
  have hd1 := (hs.1 Real.pi).hasDerivAt.comp_ofReal
  have hd2 := (hasDerivAt_const (Real.pi : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  exact hs.deriv_ne_zero hne (h _ hπ) (hd1.unique hd2)

/-- The normalization integral of a continuous function real on `ℝ` and nonzero somewhere on
`[0, 2π]` is a positive real number. -/
theorem integral_sq_eq_pos' {f : ℂ → ℂ} (hcont : Continuous f)
    (hr : ∀ x : ℝ, ((f x).re : ℂ) = f x) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (2 * Real.pi))
    (h0 : f c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = r := by
  set u : ℝ → ℝ := fun x => (f x).re
  have hu : Continuous u := Complex.continuous_re.comp (hcont.comp Complex.continuous_ofReal)
  refine ⟨∫ x in (0 : ℝ)..2 * Real.pi, u x ^ 2, ?_, ?_⟩
  · refine intervalIntegral.integral_pos (by positivity) (hu.pow 2).continuousOn
      (fun x _ => sq_nonneg _) ⟨c, hc, ?_⟩
    have : u c ≠ 0 := fun h => h0 (by
      have h1 := hr c
      simp only [u] at h h1
      rw [← h1, h, Complex.ofReal_zero])
    positivity
  · rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [u]; push_cast; rw [hr x]

/-- **Normalized sine solution.** A nontrivial sine Ince polynomial solution `F` determines a
unique sine Ince polynomial solution with the same `η`, normalized by 28.31.12 and with
positive derivative at `0`. -/
theorem existsUnique_normalized_sin {p : ℕ} {ξ η : ℂ} {F : ℂ → ℂ} (hc : IsInceSinPoly p F)
    (hs : IsInceSolution ξ η p F) (hne : ∃ z, F z ≠ 0) :
    ∃! f : ℂ → ℂ, IsInceSinPoly p f ∧ IsInceSolution ξ η p f ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, f x ^ 2 = 1 ∧ 0 < (deriv f 0).re := by
  have hF0 := hc.deriv_zero_ne hs hne
  obtain ⟨c0, hc0, hfc0⟩ := hs.exists_ne_zero_Icc hne
  obtain ⟨r, hr, hI⟩ := integral_sq_eq_pos' hs.1.continuous hc.ofReal_re' hc0 hfc0
  have hdc : ∀ (t : ℂ) (g : ℂ → ℂ), Differentiable ℂ g →
      deriv (fun z => t * g z) 0 = t * deriv g 0 := fun t g hg => deriv_const_mul t (hg 0)
  set u0 := (deriv F 0).re
  have hu0 : (u0 : ℂ) = deriv F 0 := by simpa using deriv_ofReal_re hs.1 hc.ofReal_re' 0
  have hu0' : u0 ≠ 0 := fun h => hF0 (by rw [← hu0, h, Complex.ofReal_zero])
  set c : ℝ := (if 0 < u0 then 1 else -1) * √(Real.pi / r)
  have hsq : √(Real.pi / r) ^ 2 = Real.pi / r := Real.sq_sqrt (by positivity)
  have hspos : 0 < √(Real.pi / r) := Real.sqrt_pos.mpr (by positivity)
  have hc2 : c ^ 2 * r / Real.pi = 1 := by
    simp only [c, mul_pow, hsq]
    split_ifs <;> field_simp
  have hcu : 0 < c * u0 := by
    simp only [c]
    split_ifs with h
    · positivity
    · have : u0 < 0 := lt_of_le_of_ne (not_lt.mp h) hu0'
      nlinarith
  refine ⟨fun z => c * F z, ⟨hc.const_mul c, hs.const_mul' c, ?_, ?_⟩, ?_⟩
  · rw [norm_integral_const_mul hI, hc2, Complex.ofReal_one]
  · rw [hdc _ _ hs.1, ← hu0, ← Complex.ofReal_mul, Complex.ofReal_re]; exact hcu
  rintro g ⟨hgc, hgs, hgn, hgp⟩
  have heq := hc.eq_mul hs hne hgc hgs
  set v0 := (deriv g 0).re
  have hv0 : (v0 : ℂ) = deriv g 0 := by simpa using deriv_ofReal_re hgs.1 hgc.ofReal_re' 0
  set t : ℝ := v0 / u0
  have ht : deriv g 0 / deriv F 0 = t := by simp only [t]; push_cast; rw [hu0, hv0]
  have hgt : g = fun z => t * F z := funext fun z => by rw [heq z, ht]
  rw [hgt, norm_integral_const_mul hI] at hgn
  have ht2 : t ^ 2 * r / Real.pi = 1 := by exact_mod_cast hgn
  have htu : 0 < t * u0 := by
    simp only [t]; rw [div_mul_cancel₀ _ hu0']; exact hgp
  have htc : t = c := by
    have h1 : t ^ 2 = c ^ 2 := by
      field_simp at ht2 hc2
      exact mul_right_cancel₀ hr.ne' (by linear_combination ht2 - hc2)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
    · exact h
    · rw [h] at htu; nlinarith
  rw [hgt, htc]

section SinCore

variable {p : ℕ} {ξ : ℝ} {η : ℕ → ℝ} {F : ℕ → ℂ → ℂ}

/-- Under the core hypotheses of the sine case, `b_p^m(ξ)` is the eigenvalue of the
eigenfunction with `m` zeros. -/
theorem inceB_eq_of_core
    (hF : ∀ m, 1 ≤ m → m ≤ p → m % 2 = p % 2 → IsInceSinPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (hcomp : ∀ η' : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) →
      ∃ m, 1 ≤ m ∧ m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) : inceB p m ξ = η m := by
  have hu : ∃! η' : ℝ, ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧
      IsInceSolution ξ η' p f ∧ zerosIco f = m := by
    refine ⟨η m, ⟨F m, hF m hm1 hm hpm⟩, ?_⟩
    rintro η' ⟨g, hgc, hgne, hgs, hgz⟩
    obtain ⟨m'', hm1'', hm'', hpm'', he⟩ := hcomp η' ⟨g, hgc, hgne, hgs⟩
    obtain ⟨h1, h2, h3, h4⟩ := hF m'' hm1'' hm'' hpm''
    rw [he] at hgs
    have := h1.zerosIco_eq h3 h2 hgc hgs hgne
    rw [hgz, h4] at this
    subst this
    exact_mod_cast he
  rw [inceB_def, dite_eq_left_of_eq_true (eq_true hu)]
  exact hu.unique hu.choose_spec.1 ⟨F m, hF m hm1 hm hpm⟩

/-- **Reduction of `inceS_spec`** to the core hypotheses of the sine case. -/
theorem inceS_spec_of_core
    (hF : ∀ m, 1 ≤ m → m ≤ p → m % 2 = p % 2 → IsInceSinPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (hcomp : ∀ η' : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) →
      ∃ m, 1 ≤ m ∧ m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m)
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
  have hB := fun {m} => inceB_eq_of_core (m := m) hF hcomp
  obtain ⟨h1, h2, h3, h4⟩ := hF m hm1 hm hpm
  rw [← hB hm1 hm hpm] at h3
  have hU := existsUnique_normalized_sin h1 h3 h2
  have hG : (fun z => inceS p m z ξ) = hU.choose := funext fun z => by
    rw [inceS_def, dite_eq_left_of_eq_true (eq_true hU)]
  obtain ⟨hGc, hGs, hGn, hGp⟩ := hU.choose_spec.1
  rw [← hG] at hGc hGs hGn hGp
  have hGne : ∃ z, inceS p m z ξ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (fun z => inceS p m z ξ) = fun _ => 0 := funext h
    rw [h0, deriv_const] at hGp
    simp at hGp
  refine ⟨hGc, hGs, ?_, fun x _ hx => hGs.deriv_ne_zero hGne hx, hGn, hGp, ?_, ?_⟩
  · rw [h1.zerosIco_eq h3 h2 hGc hGs hGne, h4]
  · intro m' hm1' hm' hpm' hne he
    rw [hB hm1' hm' hpm', hB hm1 hm hpm] at he
    obtain ⟨k1, k2, k3, k4⟩ := hF m' hm1' hm' hpm'
    rw [he] at k3
    rw [hB hm1 hm hpm] at h3
    exact hne (by rw [← k4, ← h4, h1.zerosIco_eq h3 h2 k1 k3 k2])
  · intro η' hη'
    obtain ⟨m', hm1', hm', hpm', he⟩ := hcomp η' hη'
    exact ⟨m', hm1', hm', hpm', by rw [he, hB hm1' hm' hpm']⟩

end SinCore

/-! ### Counting eigenvalues -/

/-- The entire functions, as a submodule of `ℂ → ℂ`. -/
def entireSubmodule : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiable_const 0
  smul_mem' c _ hf := hf.const_smul c

/-- Membership in `entireSubmodule`. -/
theorem mem_entireSubmodule {f : ℂ → ℂ} : f ∈ entireSubmodule ↔ Differentiable ℂ f := by rfl

/-- The derivative of a sum of entire functions. -/
theorem deriv_add_fun {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    deriv (f + g) = deriv f + deriv g := funext fun z => deriv_add (hf z) (hg z)

/-- The derivative of a constant multiple of an entire function. -/
theorem deriv_smul_fun (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    deriv (c • f) = c • deriv f := funext fun z => deriv_const_smul c (hf z)

/-- Ince's differential operator `w ↦ -(w'' + ξ sin(2z) w' - p ξ cos(2z) w)` on entire
functions; solutions of 28.31.3 are its eigenfunctions with eigenvalue `η`. -/
def inceOp (ξ p : ℂ) : entireSubmodule →ₗ[ℂ] entireSubmodule where
  toFun f := ⟨fun z => -(deriv (deriv f) z + ξ * Complex.sin (2 * z) * deriv f z -
      p * ξ * Complex.cos (2 * z) * (f : ℂ → ℂ) z), by
    have hf : Differentiable ℂ (f : ℂ → ℂ) := f.2
    have hs : Differentiable ℂ (fun z => Complex.sin (2 * z)) :=
      Complex.differentiable_sin.comp (differentiable_id.const_mul 2)
    have hc : Differentiable ℂ (fun z => Complex.cos (2 * z)) :=
      Complex.differentiable_cos.comp (differentiable_id.const_mul 2)
    exact ((hf.deriv.deriv.add (((differentiable_const ξ).mul hs).mul hf.deriv)).sub
      (((differentiable_const _).mul hc).mul hf)).neg⟩
  map_add' f g := by
    have hf : Differentiable ℂ (f : ℂ → ℂ) := f.2
    have hg : Differentiable ℂ (g : ℂ → ℂ) := g.2
    refine Subtype.ext (funext fun z => ?_)
    simp only [Submodule.coe_add, deriv_add_fun hf hg, deriv_add_fun hf.deriv hg.deriv,
      Pi.add_apply]
    ring
  map_smul' c f := by
    have hf : Differentiable ℂ (f : ℂ → ℂ) := f.2
    refine Subtype.ext (funext fun z => ?_)
    simp only [Submodule.coe_smul, deriv_smul_fun c hf, deriv_smul_fun c hf.deriv,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The defining formula of `inceOp`. -/
theorem inceOp_apply (ξ p : ℂ) (f : entireSubmodule) (z : ℂ) : (inceOp ξ p f : ℂ → ℂ) z =
    -(deriv (deriv (f : ℂ → ℂ)) z + ξ * Complex.sin (2 * z) * deriv (f : ℂ → ℂ) z -
      p * ξ * Complex.cos (2 * z) * (f : ℂ → ℂ) z) := by rfl

/-- A nontrivial solution of Ince's equation is an eigenvector of `inceOp`. -/
private theorem IsInceSolution.hasEigenvector {ξ η p : ℂ} {f : ℂ → ℂ} (hf : IsInceSolution ξ η p f)
    (hne : ∃ z, f z ≠ 0) : Module.End.HasEigenvector (inceOp ξ p) η ⟨f, hf.1⟩ := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext (funext fun z => ?_)), fun h => ?_⟩
  · simp only [inceOp, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [(hf.2 z).deriv]
    ring
  · obtain ⟨z, hz⟩ := hne
    exact hz (congrFun (congrArg Subtype.val h) z)

/-- **At most `|K|` eigenvalues.** Nontrivial solutions of Ince's equation lying in the span of
`|K|` entire functions have at most `|K|` distinct eigenvalues. -/
theorem card_le_of_isInceSolution {ξ p : ℂ} {ι : Type} [Fintype ι] (K : Finset ℕ)
    (φ : ℕ → ℂ → ℂ) (hφ : ∀ k, Differentiable ℂ (φ k)) (μ : ι → ℂ)
    (hμ : Function.Injective μ) (v : ι → ℂ → ℂ)
    (hv : ∀ i, IsInceSolution ξ (μ i) p (v i) ∧ (∃ z, v i z ≠ 0) ∧
      ∃ A : ℕ → ℂ, ∀ z, v i z = ∑ k ∈ K, A k * φ k z) : Fintype.card ι ≤ K.card := by
  set b : K → entireSubmodule := fun k => ⟨φ k, hφ k⟩
  set W := Submodule.span ℂ (Set.range b)
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  have hmem : ∀ i, (⟨v i, (hv i).1.1⟩ : entireSubmodule) ∈ W := fun i => by
    obtain ⟨A, hA⟩ := (hv i).2.2
    have he : (⟨v i, (hv i).1.1⟩ : entireSubmodule) = ∑ k : K, A k • b k := by
      refine Subtype.ext (funext fun z => ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      dsimp only
      rw [hA z, ← Finset.sum_coe_sort K]
      simp [b]
    rw [he]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hli := Module.End.eigenvectors_linearIndependent' (inceOp ξ p) μ hμ
    (fun i => ⟨v i, (hv i).1.1⟩)
    (fun i => (hv i).1.hasEigenvector (hv i).2.1)
  have hli' : LinearIndependent ℂ (fun i => (⟨_, hmem i⟩ : W)) :=
    LinearIndependent.of_comp W.subtype hli
  calc Fintype.card ι ≤ Module.finrank ℂ W := hli'.fintype_card_le_finrank
    _ ≤ Fintype.card K := finrank_range_le_card b
    _ = K.card := Fintype.card_coe K

/-- Membership in `inceFrequencies`. -/
theorem mem_inceFrequencies {p m : ℕ} : m ∈ inceFrequencies p ↔ m ≤ p ∧ m % 2 = p % 2 := by
  simp only [inceFrequencies_def, Finset.mem_filter, Finset.mem_range]
  omega

/-- **Completeness from existence (cosine case).** If every admissible `m` has a nontrivial
cosine Ince polynomial solution with exactly `m` zeros, these exhaust the eigenvalues. -/
theorem cos_complete_of_exists {p : ℕ} {ξ : ℝ} {η : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ m, m ≤ p → m % 2 = p % 2 → IsInceCosPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (η' : ℂ) (hη' : ∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) :
    ∃ m, m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hfc, hfne, hfs⟩ := hη'
  set K := inceFrequencies p
  have hK : ∀ k : K, (k : ℕ) ≤ p ∧ (k : ℕ) % 2 = p % 2 := fun k => mem_inceFrequencies.mp k.2
  let μ : Option K → ℂ := fun i => i.elim η' fun k => (η k : ℂ)
  let v : Option K → ℂ → ℂ := fun i => i.elim f fun k => F k
  have hpoly : ∀ g, IsInceCosPoly p g →
      ∃ A : ℕ → ℂ, ∀ z, g z = ∑ k ∈ K, A k * Complex.cos (k * z) := fun g ⟨A, hA⟩ =>
    ⟨fun k => A k, hA⟩
  have hμ : Function.Injective μ := by
    rintro (_ | k) (_ | k') h
    · rfl
    · exact absurd h (hcon _ (hK k').1 (hK k').2)
    · exact absurd h.symm (hcon _ (hK k).1 (hK k).2)
    · obtain ⟨a1, a2, a3, a4⟩ := hF k (hK k).1 (hK k).2
      obtain ⟨b1, b2, b3, b4⟩ := hF k' (hK k').1 (hK k').2
      have h' : (η k : ℂ) = η k' := h
      rw [h'] at a3
      have := a1.zerosIco_eq a3 a2 b1 b3 b2
      rw [a4, b4] at this
      exact congrArg some (Subtype.ext this.symm)
  have hv : ∀ i, IsInceSolution ξ (μ i) p (v i) ∧ (∃ z, v i z ≠ 0) ∧
      ∃ A : ℕ → ℂ, ∀ z, v i z = ∑ k ∈ K, A k * Complex.cos (k * z) := by
    rintro (_ | k)
    · exact ⟨hfs, hfne, hpoly f hfc⟩
    · obtain ⟨a1, a2, a3, -⟩ := hF k (hK k).1 (hK k).2
      exact ⟨a3, a2, hpoly _ a1⟩
  have := card_le_of_isInceSolution K (fun k z => Complex.cos (k * z))
    (fun k => Complex.differentiable_cos.comp (differentiable_id.const_mul _)) μ hμ v hv
  simp at this

/-- **Reduction of `inceC_spec` to existence**: it suffices that every admissible `m` has a
real `η` with a nontrivial cosine Ince polynomial solution with exactly `m` zeros in
`[0, π)`. -/
theorem inceC_spec_of_exists {p : ℕ} {ξ : ℝ}
    (hex : ∀ m, m ≤ p → m % 2 = p % 2 → ∃ η : ℝ, ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m)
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
  have hex' : ∀ m : ℕ, ∃ η : ℝ, ∃ f : ℂ → ℂ, m ≤ p → m % 2 = p % 2 → IsInceCosPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m := fun m => by
    by_cases h : m ≤ p ∧ m % 2 = p % 2
    · obtain ⟨η, f, hf⟩ := hex m h.1 h.2
      exact ⟨η, f, fun _ _ => hf⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose η F hF using hex'
  exact inceC_spec_of_core hF (cos_complete_of_exists hF) hm hpm

/-- **Completeness from existence (sine case).** -/
theorem sin_complete_of_exists {p : ℕ} {ξ : ℝ} {η : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ m, 1 ≤ m → m ≤ p → m % 2 = p % 2 → IsInceSinPoly p (F m) ∧ (∃ z, F m z ≠ 0) ∧
      IsInceSolution ξ (η m) p (F m) ∧ zerosIco (F m) = m)
    (η' : ℂ) (hη' : ∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f) :
    ∃ m, 1 ≤ m ∧ m ≤ p ∧ m % 2 = p % 2 ∧ η' = η m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hfc, hfne, hfs⟩ := hη'
  set K := (inceFrequencies p).filter (fun k => 1 ≤ k)
  have hK : ∀ k : K, 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ p ∧ (k : ℕ) % 2 = p % 2 := fun k => by
    have h := Finset.mem_filter.mp k.2
    exact ⟨h.2, mem_inceFrequencies.mp h.1⟩
  let μ : Option K → ℂ := fun i => i.elim η' fun k => (η k : ℂ)
  let v : Option K → ℂ → ℂ := fun i => i.elim f fun k => F k
  have hpoly : ∀ g, IsInceSinPoly p g →
      ∃ A : ℕ → ℂ, ∀ z, g z = ∑ k ∈ K, A k * Complex.sin (k * z) := fun g ⟨B, hB⟩ =>
    ⟨fun k => B k, fun z => by
      rw [hB z, Finset.sum_filter_of_ne]
      intro k _ hk
      by_contra h0
      simp [show k = 0 by omega] at hk⟩
  have hμ : Function.Injective μ := by
    rintro (_ | k) (_ | k') h
    · rfl
    · exact absurd h (hcon _ (hK k').1 (hK k').2.1 (hK k').2.2)
    · exact absurd h.symm (hcon _ (hK k).1 (hK k).2.1 (hK k).2.2)
    · obtain ⟨a1, a2, a3, a4⟩ := hF k (hK k).1 (hK k).2.1 (hK k).2.2
      obtain ⟨b1, b2, b3, b4⟩ := hF k' (hK k').1 (hK k').2.1 (hK k').2.2
      have h' : (η k : ℂ) = η k' := h
      rw [h'] at a3
      have := a1.zerosIco_eq a3 a2 b1 b3 b2
      rw [a4, b4] at this
      exact congrArg some (Subtype.ext this.symm)
  have hv : ∀ i, IsInceSolution ξ (μ i) p (v i) ∧ (∃ z, v i z ≠ 0) ∧
      ∃ A : ℕ → ℂ, ∀ z, v i z = ∑ k ∈ K, A k * Complex.sin (k * z) := by
    rintro (_ | k)
    · exact ⟨hfs, hfne, hpoly f hfc⟩
    · obtain ⟨a1, a2, a3, -⟩ := hF k (hK k).1 (hK k).2.1 (hK k).2.2
      exact ⟨a3, a2, hpoly _ a1⟩
  have := card_le_of_isInceSolution K (fun k z => Complex.sin (k * z))
    (fun k => Complex.differentiable_sin.comp (differentiable_id.const_mul _)) μ hμ v hv
  simp at this

/-- **Reduction of `inceS_spec` to existence**: it suffices that every admissible `m ≥ 1` has
a real `η` with a nontrivial sine Ince polynomial solution with exactly `m` zeros in
`[0, π)`. -/
theorem inceS_spec_of_exists {p : ℕ} {ξ : ℝ}
    (hex : ∀ m, 1 ≤ m → m ≤ p → m % 2 = p % 2 → ∃ η : ℝ, ∃ f : ℂ → ℂ, IsInceSinPoly p f ∧
      (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m)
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
  have hex' : ∀ m : ℕ, ∃ η : ℝ, ∃ f : ℂ → ℂ, 1 ≤ m → m ≤ p → m % 2 = p % 2 →
      IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f ∧ zerosIco f = m :=
    fun m => by
    by_cases h : 1 ≤ m ∧ m ≤ p ∧ m % 2 = p % 2
    · obtain ⟨η, f, hf⟩ := hex m h.1 h.2.1 h.2.2
      exact ⟨η, f, fun _ _ _ => hf⟩
    · exact ⟨0, 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose η F hF using hex'
  exact inceS_spec_of_core hF (sin_complete_of_exists hF) hm1 hm hpm

/-! ### Existence by counting -/

/-- **Existence by counting (cosine case).** If there are eigenfunctions for `|K|` distinct real
eigenvalues, `K = inceFrequencies p`, the zero count of every nontrivial cosine Ince polynomial
solution lies in `K`, and solutions for distinct eigenvalues have distinct zero counts, then every
admissible `m` is the zero count of some solution. -/
theorem cos_exists_of_count {p : ℕ} {ξ : ℝ} (η : inceFrequencies p → ℝ)
    (hη : Function.Injective η) (F : inceFrequencies p → ℂ → ℂ)
    (hF : ∀ k, IsInceCosPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k))
    (hadm : ∀ (η' : ℝ) f, IsInceCosPoly p f → (∃ z, f z ≠ 0) → IsInceSolution ξ η' p f →
      zerosIco f ∈ inceFrequencies p)
    (hsturm : ∀ (η₁ η₂ : ℝ) f₁ f₂, IsInceCosPoly p f₁ → (∃ z, f₁ z ≠ 0) →
      IsInceSolution ξ η₁ p f₁ → IsInceCosPoly p f₂ → (∃ z, f₂ z ≠ 0) →
      IsInceSolution ξ η₂ p f₂ → η₁ ≠ η₂ → zerosIco f₁ ≠ zerosIco f₂)
    {m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) :
    ∃ η' : ℝ, ∃ f : ℂ → ℂ, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η' p f ∧
      zerosIco f = m := by
  let c : inceFrequencies p → inceFrequencies p := fun k =>
    ⟨zerosIco (F k), hadm _ _ (hF k).1 (hF k).2.1 (hF k).2.2⟩
  have hc : Function.Injective c := fun k k' h => by
    by_contra hne
    exact hsturm _ _ _ _ (hF k).1 (hF k).2.1 (hF k).2.2 (hF k').1 (hF k').2.1 (hF k').2.2
      (hη.ne hne) (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hc) ⟨m, mem_inceFrequencies.mpr ⟨hm, hpm⟩⟩
  exact ⟨η k, F k, (hF k).1, (hF k).2.1, (hF k).2.2, congrArg Subtype.val hk⟩

end DLMF.Mathieu
