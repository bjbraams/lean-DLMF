/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.Basic
public import DLMF.Mathieu.Basic.Functions
import DLMF.Mathieu.Hill.InceLimits
import DLMF.Mathieu.Hill.InceSpec
import DLMF.Mathieu.Hill.InceSpecSturm
import DLMF.Mathieu.Basic.InceEquation
import DLMF.Mathieu.Basic.InceParity
import DLMF.Mathieu.Basic.Eigenfunctions
import DLMF.Mathieu.Basic.SpectralExistence
import DLMF.Mathieu.SturmBridge
import DLMF.Mathieu.Properties.Eigenfunctions
import DLMFMathlib.Analysis.ODE.SturmLiouville
import DLMFMathlib.Analysis.ODE.ParameterDependence
import DLMFMathlib.Analysis.ODE.SturmComparison
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ince polynomials (DLMF §28.31(ii))

The Ince polynomials `C_p^m`, `S_p^m` of `DLMF.Mathieu.Hill.Basic` and their eigenvalues
`a_p^m`, `b_p^m` (DLMF 28.31.10–28.31.15). The limits 28.31.14–28.31.15 use the Mathieu
functions `ce_m`, `se_m` and eigenvalues `a_m`, `b_m` of `DLMF.Mathieu.Basic` (real `q`).

## Main results

* `inceC_spec`, `inceS_spec`: the Ince polynomials and their eigenvalues
  (DLMF 28.31.10–28.31.12).
* `ince_tendsto_xi_zero`: limits as `ξ → 0` (DLMF 28.31.13).
* `ince_tendsto_mathieu`: limit to Mathieu functions (DLMF 28.31.14–28.31.15).

## Implementation notes

The admissible indices are `m ≤ p`, `m ≡ p (mod 2)` (and `m ≥ 1` for `S_p^m`), as in
DLMF 28.31.10–28.31.11 (`m = 0, 1, …, n` with `p = 2n`, `2n + 1`, `2n + 2`). The limits
28.31.13 were checked numerically (finite eigenproblems for `p ≤ 6`, `ξ = 0.8`).
-/

public noncomputable section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Classical Real

namespace DLMF.Mathieu

/-! ### Ince polynomials (§28.31(ii)) -/

/-- **Ince polynomials `C_p^m` and eigenvalues `a_p^m`** (DLMF §28.31(ii), 28.31.10, 28.31.12):
for a nonnegative integer `p`, real `ξ` and `m ≤ p`, `m ≡ p (mod 2)`, `C_p^m(·, ξ)` is a cosine
Ince polynomial solving 28.31.3 with `η = a_p^m(ξ)`, with exactly `m` zeros in `[0, π)`, all
simple, normalized by 28.31.12 and positive at `0`; the `a_p^m(ξ)` are real and distinct; and
every (complex) `η` admitting a nontrivial cosine Ince polynomial solution is one of them. -/
@[dlmf 28.31.ii, dlmf 28.31.E10, dlmf 28.31.E12]
theorem inceC_spec {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re ∧
      (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) :=
  isInceCosSpec_iff.1 (inceC_characterization hm hpm ξ)

/-- **Ince polynomials `S_p^m` and eigenvalues `b_p^m`** (DLMF §28.31(ii), 28.31.11,
28.31.12): for `1 ≤ m ≤ p`, `m ≡ p (mod 2)` and real `ξ`, `S_p^m(·, ξ)` is a sine Ince
polynomial solving 28.31.3 with `η = b_p^m(ξ)`, with exactly `m` zeros in `[0, π)` (including
`z = 0`), all simple, normalized by 28.31.12 with `S_p^m'(0, ξ) > 0`; the `b_p^m(ξ)` are real
and distinct; and every `η` admitting a nontrivial sine Ince polynomial solution is one of
them. -/
@[dlmf 28.31.ii, dlmf 28.31.E11, dlmf 28.31.E12]
theorem inceS_spec {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) :=
  isInceSinSpec_iff.1 (inceS_characterization hm1 hm hpm ξ)

/-- **Limits as `ξ → 0`** (DLMF 28.31.13): `C_p^0(x, ξ) → 1/√2`, `C_p^m(x, ξ) → cos(mx)`,
`S_p^m(x, ξ) → sin(mx)` (`m ≠ 0`), and `a_p^m(ξ), b_p^m(ξ) → m²`, for fixed real `x` and
admissible `p, m`. -/
@[dlmf 28.31.E13]
theorem ince_tendsto_xi_zero {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (x : ℝ) :
    (m = 0 → Tendsto (fun ξ : ℝ => inceC p 0 x ξ) (𝓝 0) (𝓝 (1 / Real.sqrt 2 : ℝ))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceC p m x ξ) (𝓝 0) (𝓝 (Complex.cos (m * x)))) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceS p m x ξ) (𝓝 0) (𝓝 (Complex.sin (m * x)))) ∧
      Tendsto (fun ξ : ℝ => inceA p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2)) ∧
      (m ≠ 0 → Tendsto (fun ξ : ℝ => inceB p m ξ) (𝓝 0) (𝓝 ((m : ℝ) ^ 2))) :=
  ince_tendsto_xi_zero_of_spec @inceC_characterization @inceS_characterization hm hpm x

namespace InceLimit

/-- The real Sturm–Liouville potential associated to the Whittaker–Hill equation. -/
private def potential (b c x : ℝ) : ℝ := b * Real.cos (2 * x) + c * (1 - Real.cos (4 * x))

/-- Potential coefficients vary continuously in the angular coordinate. -/
private theorem continuous_potential (b c : ℝ) : Continuous (potential b c) := by
  unfold potential
  fun_prop

/-- The transformed Ince potential differs uniformly from the Mathieu potential by at most
the sum of the changes in the two coefficients, with weight `2` on the second. -/
private theorem abs_potential_sub_le (b c q x : ℝ) :
    |potential b c x - potential (2 * q) 0 x| ≤ |b - 2 * q| + 2 * |c| := by
  have h : potential b c x - potential (2 * q) 0 x =
      (b - 2 * q) * Real.cos (2 * x) + c * (1 - Real.cos (4 * x)) := by
    unfold potential
    ring
  rw [h]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ : |b - 2 * q| * |Real.cos (2 * x)| ≤ |b - 2 * q| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * x))
      (abs_nonneg (b - 2 * q))
  have hc : |1 - Real.cos (4 * x)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [Real.cos_le_one (4 * x), Real.neg_one_le_cos (4 * x)]
  have h₂ : |c| * |1 - Real.cos (4 * x)| ≤ 2 * |c| := by
    exact (mul_le_mul_of_nonneg_left hc (abs_nonneg c)).trans_eq (mul_comm _ _)
  exact add_le_add h₁ h₂

/-- A real Whittaker–Hill solution for the transformed Ince parameters solves the separated
Sturm–Liouville equation with `b = (p+1)ξ`, `c = ξ²/8`. -/
private theorem isSturmLiouvilleSolution_of_whittakerHill {a ξ : ℝ} {p : ℕ} {W : ℂ → ℂ}
    (hW : IsWhittakerHillSolution (a - (ξ : ℂ) ^ 2 / 8) (-((p : ℂ) + 1) * ξ)
      (I * ξ / 2) 1 W) (hreal : ∀ x : ℝ, ((W x).re : ℂ) = W x) :
    ODE.IsSturmLiouvilleSolution (potential ((p + 1) * ξ) (ξ ^ 2 / 8)) a
      (fun x : ℝ => (W x).re) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (W x).re) (deriv W x).re x :=
    (hW.1 x).hasDerivAt.real_of_complex
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  rw [funext fun x => (hd x).deriv]
  have he : -((a - (ξ : ℂ) ^ 2 / 8) + (-((p : ℂ) + 1) * ξ) * Complex.cos (2 * (x : ℂ)) -
      (I * ξ / 2 * 1) ^ 2 / 2 * Complex.cos (4 * (x : ℂ))) * W x =
      (((potential ((p + 1) * ξ) (ξ ^ 2 / 8) x - a) * (W x).re : ℝ) : ℂ) := by
    rw [← hreal x]
    unfold potential
    push_cast
    simp only [Complex.ofReal_re]
    have hI : (I * (ξ : ℂ) / 2 * 1) ^ 2 = -(ξ : ℂ) ^ 2 / 4 := by
      linear_combination ((ξ : ℂ) ^ 2 / 4) * Complex.I_sq
    rw [hI]
    ring
  simpa only [he, Complex.ofReal_re] using (hW.2 x).real_of_complex

/-- Strict comparison of the two oscillation coefficients increases the number of zeros when
both solutions satisfy the same separated boundary conditions. -/
private theorem ncard_zeros_lt_of_potential_lt {a₁ b₁ c₁ a₂ b₂ c₂ L : ℝ}
    {u v : ℝ → ℝ} {odd0 oddK : Bool} (hL : 0 < L)
    (hu : ODE.IsSturmLiouvilleSolution (potential b₁ c₁) a₁ u)
    (hv : ODE.IsSturmLiouvilleSolution (potential b₂ c₂) a₂ v)
    (hUne : u ≠ 0) (hVne : v ≠ 0) (hUbc : ODE.SatisfiesSeparatedBC L odd0 oddK u)
    (hVbc : ODE.SatisfiesSeparatedBC L odd0 oddK v)
    (hcoeff : ∀ x ∈ Ioo 0 L, a₁ - potential b₁ c₁ x < a₂ - potential b₂ c₂ x) :
    {x | x ∈ Ioo 0 L ∧ u x = 0}.ncard < {x | x ∈ Ioo 0 L ∧ v x = 0}.ncard := by
  have hFinU : {x | x ∈ Ioo 0 L ∧ u x = 0}.Finite :=
    (ODE.isSturmLiouvilleSolution_zeros_Icc_finite (continuous_potential b₁ c₁) hu hUne 0 L).subset
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  have hFinV : {x | x ∈ Ioo 0 L ∧ v x = 0}.Finite :=
    (ODE.isSturmLiouvilleSolution_zeros_Icc_finite (continuous_potential b₂ c₂) hv hVne 0 L).subset
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  refine Nat.lt_of_succ_le (ncard_succ_le_of_interlace hL (fun x hx => hx.1) hFinU hFinV
    (fun s t hs ht hst hNo => ?_))
  have hs0 : 0 ≤ s := by rcases hs with rfl | hs; exacts [le_rfl, hs.1.1.le]
  have htL : t ≤ L := by rcases ht with rfl | ht; exacts [le_rfl, ht.1.2.le]
  have hEndS : u s = 0 ∨ (deriv u s = 0 ∧ deriv v s = 0) := by
    rcases hs with rfl | hs
    · cases odd0
      · exact Or.inr ⟨hUbc.1, hVbc.1⟩
      · exact Or.inl hUbc.1
    · exact Or.inl hs.2
  have hEndT : u t = 0 ∨ (deriv u t = 0 ∧ deriv v t = 0) := by
    rcases ht with rfl | ht
    · cases oddK
      · exact Or.inr ⟨hUbc.2, hVbc.2⟩
      · exact Or.inl hUbc.2
    · exact Or.inl ht.2
  have hsub : Ioo s t ⊆ Ioo 0 L := Ioo_subset_Ioo hs0 htL
  obtain ⟨x, hx, hVzero⟩ := ODE.sturm_comparison_strict_of_zero_or_neumann
    (p := fun _ => 1) (q₁ := fun x => a₁ - potential b₁ c₁ x)
    (q₂ := fun x => a₂ - potential b₂ c₂ x) hst (fun x _ => hu.hasDerivAt x)
    (fun x _ => by simpa only [one_mul, ← neg_mul, neg_sub] using hu.2 x)
    (fun x _ => hv.hasDerivAt x)
    (fun x _ => by simpa only [one_mul, ← neg_mul, neg_sub] using hv.2 x)
    zero_le_one zero_le_one (fun x hx => hcoeff x (hsub hx)) hEndS hEndT
    (fun x hx hu0 => hNo x hx ⟨hsub hx, hu0⟩)
  exact ⟨x, hx, hsub hx, hVzero⟩

/-- Eigenvalues of the two potentials with the same boundary conditions and zero count differ by
at most the uniform distance between the potentials. -/
private theorem abs_eigenvalue_sub_le {a₁ b₁ c₁ a₂ b₂ c₂ L D : ℝ} {u v : ℝ → ℝ} {odd0 oddK : Bool}
    (hL : 0 < L) (hu : ODE.IsSturmLiouvilleSolution (potential b₁ c₁) a₁ u)
    (hv : ODE.IsSturmLiouvilleSolution (potential b₂ c₂) a₂ v) (hUne : u ≠ 0) (hVne : v ≠ 0)
    (hUbc : ODE.SatisfiesSeparatedBC L odd0 oddK u) (hVbc : ODE.SatisfiesSeparatedBC L odd0 oddK v)
    (hcard : {x | x ∈ Ioo 0 L ∧ u x = 0}.ncard = {x | x ∈ Ioo 0 L ∧ v x = 0}.ncard)
    (hD : ∀ x ∈ Ioo 0 L, |potential b₁ c₁ x - potential b₂ c₂ x| ≤ D) : |a₁ - a₂| ≤ D := by
  refine abs_le.mpr ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
  · have hlt := ncard_zeros_lt_of_potential_lt hL hu hv hUne hVne hUbc hVbc
      (fun x hx => by linarith [(abs_le.mp (hD x hx)).1])
    exact (ne_of_lt hlt) hcard
  · have hlt := ncard_zeros_lt_of_potential_lt hL hv hu hVne hUne hVbc hUbc
      (fun x hx => by linarith [(abs_le.mp (hD x hx)).2])
    exact (ne_of_lt hlt) hcard.symm

/-- The basic solution with eigenvalue and potential coefficients `(a, b, c)`. -/
private def basic (odd : Bool) (p : ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
    ODE.basicSolution (potential p.2.1 p.2.2) odd p.1 x

/-- The Whittaker–Hill basic solution depends jointly continuously on the three real
coefficients and the independent variable. -/
private theorem continuous_basic (odd : Bool) : Continuous (Function.uncurry (basic odd)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let l := min z.2 0 - 1
  let r := max z.2 0 + 1
  have hl (x : ℝ) (hx : x = z.2 ∨ x = 0) : l < x := by
    rcases hx with rfl | rfl
    · exact (sub_lt_self _ one_pos).trans_le (min_le_left _ _)
    · exact (sub_lt_self _ one_pos).trans_le (min_le_right _ _)
  have hr (x : ℝ) (hx : x = z.2 ∨ x = 0) : x < r := by
    rcases hx with rfl | rfl
    · exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
    · exact (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
  let y (p : ℝ × ℝ × ℝ) (t : ℝ) : ℂ := basic odd p t
  let v (p : ℝ × ℝ × ℝ) (t : ℝ) : ℂ := (deriv (basic odd p) t : ℝ)
  have hs (p : ℝ × ℝ × ℝ) :=
    ODE.basicSolution_initial_and_isSol (continuous_potential p.2.1 p.2.2) odd p.1
  have ey : (fun p => y p 0) = fun _ => (ODE.basicInitValue odd : ℂ) := by
    funext p
    simp only [y, basic, (hs p).1]
  have ev : (fun p => v p 0) = fun _ => (ODE.basicInitSlope odd : ℂ) := by
    funext p
    exact congrArg Complex.ofReal (hs p).2.1
  have hq : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ =>
      (z.1.1 - potential z.1.2.1 z.1.2.2 z.2 : ℝ)) := by unfold potential; fun_prop
  have hcont := (ODE.continuousOn_parametric_linear_ode (A := ℝ × ℝ × ℝ)
    (U := Set.univ) (p := fun _ _ => 0)
    (q := fun p t => ((p.1 - potential p.2.1 p.2.2 t : ℝ) : ℂ))
    (w := y) (v := v) (t₀ := 0) (a := l) (b := r)
    ⟨(hl 0 (Or.inr rfl)).le, (hr 0 (Or.inr rfl)).le⟩
    ((hl 0 (Or.inr rfl)).trans (hr 0 (Or.inr rfl))) continuousOn_const
    (by simpa only [Function.comp_def, Function.uncurry_def] using
      (Complex.continuous_ofReal.comp hq).continuousOn)
    (by rw [ey]; exact continuousOn_const) (by rw [ev]; exact continuousOn_const)
    (fun p _ t _ => ⟨((hs p).2.2.hasDerivAt t).ofReal_comp.hasDerivWithinAt, by
      have h := ((hs p).2.2.2 t).ofReal_comp.hasDerivWithinAt (s := Icc l r)
      refine h.congr_deriv ?_
      simp only [neg_zero, zero_mul, zero_sub, y, basic, ofReal_mul, ofReal_sub, ← neg_mul,
        neg_sub]⟩)).1
  have hre := Complex.continuous_re.comp_continuousOn hcont
  simpa only [Function.comp_def, Function.uncurry_def, y, ofReal_re] using
    hre.continuousAt (prod_mem_nhds univ_mem
      (Icc_mem_nhds (hl z.2 (Or.inl rfl)) (hr z.2 (Or.inl rfl))))

/-- Undo the Whittaker–Hill exponential gauge in its normalized initial-value solution. -/
private def ungauged (odd : Bool) (p : ℝ × ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  Real.exp (p.1 * Real.cos (2 * x) / 4) * basic odd p.2 x

/-- The ungauged basic solution is jointly continuous. -/
private theorem continuous_ungauged (odd : Bool) :
    Continuous (Function.uncurry (ungauged odd)) := by
  have hg : Continuous (fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
      Real.exp (z.1.1 * Real.cos (2 * z.2) / 4)) := by fun_prop
  exact hg.mul ((continuous_basic odd).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- The square norm of the ungauged basic solution, with the DLMF normalization of the measure. -/
private def mass (odd : Bool) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (1 / π) * ∫ x in (0 : ℝ)..2 * π, ungauged odd p x ^ 2

/-- The square norm is continuous in the parameters. -/
private theorem continuous_mass (odd : Bool) : Continuous (mass odd) := by
  have h : Continuous (Function.uncurry (fun p x => ungauged odd p x ^ 2)) :=
    (continuous_ungauged odd).pow 2
  have hi := continuous_parametric_integral_of_continuous (μ := volume) h
    (s := Icc 0 (2 * π)) isCompact_Icc
  have he (p : ℝ × ℝ × ℝ × ℝ) :
      (∫ x in Icc (0 : ℝ) (2 * π), ungauged odd p x ^ 2) =
        ∫ x in (0 : ℝ)..2 * π, ungauged odd p x ^ 2 := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]
  exact (hi.congr he).const_mul _

/-- The nonvanishing gauge taking Ince's equation to the Whittaker–Hill equation. -/
private def gauge (ξ x : ℝ) : ℝ := Real.exp (-ξ * Real.cos (2 * x) / 4)

/-- Gauge multiplication scales the first derivative by the gauge at a zero of `sin(2x)`. -/
private theorem deriv_gauge_mul_of_sin_eq_zero {ξ x : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f x) (hz : Real.sin (2 * x) = 0) :
    deriv (fun z => gauge ξ z * f z) x = gauge ξ x * deriv f x := by
  have e : (fun t => Real.exp (-(ξ / 2) * Real.cos (2 * t) / 2)) = gauge ξ := by
    funext t
    unfold gauge
    congr 1
    ring
  have hg := hasDerivAt_inceWeight (ξ / 2) x
  rw [e, hz, mul_zero, zero_mul] at hg
  simpa only [Pi.mul_def, zero_mul, zero_add] using (hg.mul hf.hasDerivAt).deriv

/-- Gauge multiplication preserves Dirichlet and Neumann data at `0` and `π/2`. -/
private theorem satisfiesSeparatedBC_gauge {ξ : ℝ} {f : ℝ → ℝ} {odd0 oddK : Bool}
    (hf : Differentiable ℝ f) (hBC : ODE.SatisfiesSeparatedBC (π / 2) odd0 oddK f) :
    ODE.SatisfiesSeparatedBC (π / 2) odd0 oddK (fun x => gauge ξ x * f x) := by
  have h0 := deriv_gauge_mul_of_sin_eq_zero (ξ := ξ) (hf 0) (by simp)
  have hπ := deriv_gauge_mul_of_sin_eq_zero (ξ := ξ) (hf (π / 2))
    (by rw [show (2 : ℝ) * (π / 2) = π by ring, Real.sin_pi])
  unfold ODE.SatisfiesSeparatedBC at hBC ⊢
  constructor
  · cases odd0
    · simp only [Bool.false_eq_true, ite_false] at hBC
      simp [h0, hBC.1]
    · simp only [ite_true] at hBC
      simp [hBC.1]
  · cases oddK
    · simp only [Bool.false_eq_true, ite_false] at hBC
      simp [hπ, hBC.2]
    · simp only [ite_true] at hBC
      simp [hBC.2]

/-- The value at `0` for an even solution, or the derivative at `0` for an odd solution. -/
private def initialAmplitude (odd : Bool) (f : ℝ → ℝ) : ℝ :=
  if odd then deriv f 0 else f 0

/-- Gauge multiplication scales the initial amplitude by a positive constant. -/
private theorem initialAmplitude_gauge {ξ : ℝ} {odd : Bool} {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    initialAmplitude odd (fun x => gauge ξ x * f x) = gauge ξ 0 * initialAmplitude odd f := by
  cases odd
  · rfl
  · exact deriv_gauge_mul_of_sin_eq_zero (hf 0) (by simp)

/-- An ungauged solution with positive initial amplitude and unit square norm is obtained by
normalizing the ungauged basic solution. -/
private theorem eq_normalized_of_sturmSolution {odd0 oddK : Bool} {ξ a b c : ℝ} {f : ℝ → ℝ}
    (hw : ODE.IsSturmLiouvilleSolution (potential b c) a (fun x => gauge ξ x * f x))
    (hBC : ODE.SatisfiesSeparatedBC (π / 2) odd0 oddK (fun x => gauge ξ x * f x))
    (hAmp : 0 < initialAmplitude odd0 (fun x => gauge ξ x * f x))
    (hnorm : (1 / π) * ∫ x in (0 : ℝ)..(2 * π), f x ^ 2 = 1) :
    0 < mass odd0 (ξ, a, b, c) ∧
      f = fun x => (Real.sqrt (mass odd0 (ξ, a, b, c)))⁻¹ * ungauged odd0 (ξ, a, b, c) x := by
  let k := initialAmplitude odd0 (fun x => gauge ξ x * f x)
  have hk : 0 < k := hAmp
  have h := ODE.isSturmLiouvilleSolution_eq_mul_basicSolution (continuous_potential b c)
    hw hBC.1
  have he : f = fun x => k * ungauged odd0 (ξ, a, b, c) x := by
    funext x
    have hx : gauge ξ x * f x = k * ODE.basicSolution (potential b c) odd0 a x := congrFun h x
    have hg : gauge ξ x * Real.exp (ξ * Real.cos (2 * x) / 4) = 1 := by
      have ez : -ξ * Real.cos (2 * x) / 4 + ξ * Real.cos (2 * x) / 4 = 0 := by ring
      rw [gauge, ← Real.exp_add, ez, Real.exp_zero]
    have ez := congrArg (fun y : ℝ => Real.exp (ξ * Real.cos (2 * x) / 4) * y) hx
    calc
      f x = Real.exp (ξ * Real.cos (2 * x) / 4) * (gauge ξ x * f x) := by
        rw [← mul_assoc, mul_comm (Real.exp _), hg, one_mul]
      _ = k * ungauged odd0 (ξ, a, b, c) x := by
        dsimp only [ungauged, basic]
        simpa only [mul_left_comm] using ez
  rw [he] at hnorm
  have hi : (∫ x in (0 : ℝ)..(2 * π), (k * ungauged odd0 (ξ, a, b, c) x) ^ 2) =
      k ^ 2 * ∫ x in (0 : ℝ)..(2 * π), ungauged odd0 (ξ, a, b, c) x ^ 2 := by
    simp only [mul_pow, intervalIntegral.integral_const_mul]
  rw [hi] at hnorm
  have hm : k ^ 2 * mass odd0 (ξ, a, b, c) = 1 := by
    unfold mass
    linear_combination hnorm
  have hm0 : 0 < mass odd0 (ξ, a, b, c) := pos_of_mul_pos_right (hm ▸ zero_lt_one) (sq_nonneg k)
  have hmass : mass odd0 (ξ, a, b, c) = (k⁻¹) ^ 2 := by
    field_simp [hk.ne']
    linear_combination hm
  refine ⟨hm0, ?_⟩
  rw [he, hmass, Real.sqrt_sq (inv_nonneg.mpr hk.le), inv_inv]

/-- Separated Sturm–Liouville data for a real, normalized angular mode and its gauged equation. -/
private structure Mode (odd0 oddK : Bool) (p : ℝ × ℝ × ℝ × ℝ) (count : ℕ) (F : ℂ → ℂ) : Prop where
  /-- The angular mode is real on the real axis. -/
  real : ∀ x : ℝ, ((F x).re : ℂ) = F x
  /-- The gauged mode solves the real Sturm–Liouville equation. -/
  equation : ODE.IsSturmLiouvilleSolution (potential p.2.2.1 p.2.2.2) p.2.1
    (fun x => gauge p.1 x * (F x).re)
  /-- The gauged mode satisfies the separated boundary conditions. -/
  boundary : ODE.SatisfiesSeparatedBC (π / 2) odd0 oddK (fun x => gauge p.1 x * (F x).re)
  /-- The initial amplitude is positive. -/
  amplitude : 0 < initialAmplitude odd0 (fun x => gauge p.1 x * (F x).re)
  /-- The DLMF square norm is one. -/
  normalization : (1 / π) * ∫ x in (0 : ℝ)..(2 * π), (F x).re ^ 2 = 1
  /-- The interior zero count is prescribed. -/
  zeros : {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ gauge p.1 x * (F x).re = 0}.ncard = count

/-- The angular square norm can be read in real scalars for a real mode. -/
private theorem normalization_re {F : ℂ → ℂ} (hR : ∀ x : ℝ, ((F x).re : ℂ) = F x)
    (hN : (1 / π : ℂ) * ∫ x in (0 : ℝ)..(2 * π), F x ^ 2 = 1) :
    (1 / π) * ∫ x in (0 : ℝ)..(2 * π), (F x).re ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    ← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow, hR]
  exact hN

/-- Multiplication by the nonzero gauge preserves the real zeros of an angular mode. -/
private theorem zeros_gauge_mul_re_eq {ξ : ℝ} {F : ℂ → ℂ} (hR : ∀ x : ℝ, ((F x).re : ℂ) = F x) :
    {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ gauge ξ x * (F x).re = 0} =
      {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ F x = 0} := by
  ext x
  have hg : gauge ξ x ≠ 0 := Real.exp_ne_zero _
  have hh : (F x).re = 0 ↔ F x = 0 :=
    ⟨fun h => by rw [← hR x, h, ofReal_zero], fun h => by rw [h, Complex.zero_re]⟩
  simp only [mem_ofPred_eq, mul_eq_zero, hg, false_or, hh]

/-- Reflection with sign `(-1)^m` gives the right Dirichlet condition for odd `m` and the
right Neumann condition for even `m`. -/
private theorem boundary_re_of_reflect {m : ℕ} {F : ℂ → ℂ} (hD : Differentiable ℂ F)
    (hReflect : ∀ z, F (π - z) = (-1 : ℂ) ^ m * F z) :
    if (if Even m then false else true : Bool) then (F ((π / 2 : ℝ) : ℂ)).re = 0
    else deriv (fun x : ℝ => (F x).re) (π / 2) = 0 := by
  rcases neg_one_pow_cases m with ⟨hSign, hMod⟩ | ⟨hSign, hMod⟩
  · have hm : Even m := Nat.even_iff.mpr hMod
    simp only [hm, ite_true, Bool.false_eq_true, ite_false]
    have he : deriv F ((π / 2 : ℝ) : ℂ) = 0 := by
      rw [ofReal_pi_div_two]
      exact deriv_pi_div_two_eq_zero (fun z => by rw [hReflect, hSign, one_mul])
    exact ((hD ((π / 2 : ℝ) : ℂ)).hasDerivAt.real_of_complex).deriv.trans
      (by rw [he, Complex.zero_re])
  · have hm : ¬ Even m := Nat.not_even_iff.mpr hMod
    simp only [hm, ite_false, ite_true]
    have he : π - (((π / 2 : ℝ) : ℂ)) = ((π / 2 : ℝ) : ℂ) := by push_cast; ring
    have h := hReflect ((π / 2 : ℝ) : ℂ)
    rw [he, hSign] at h
    have hz : F ((π / 2 : ℝ) : ℂ) = 0 := by linear_combination h / 2
    rw [hz, Complex.zero_re]

/-- Orders of equal parity have the same reflection multiplier. -/
private theorem neg_one_pow_eq_of_mod_two_eq {p m : ℕ} (hpm : m % 2 = p % 2) :
    (-1 : ℂ) ^ p = (-1 : ℂ) ^ m := by
  rcases neg_one_pow_cases p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases neg_one_pow_cases m with ⟨h3, h4⟩ | ⟨h3, h4⟩
  all_goals first | omega | rw [h1, h3]

/-- The gauged cosine polynomial has the boundary conditions and interior zero count of the
corresponding cosine Mathieu function. -/
private theorem inceC_mode {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    Mode false (if Even m then false else true)
      (ξ, inceA p m ξ, (p + 1) * ξ, ξ ^ 2 / 8) (m / 2) (fun z => inceC p m z ξ) := by
  obtain ⟨hP, hE, hCount, -, hNorm, hInitial, -, -⟩ := inceC_spec hm hpm ξ
  let F (z : ℂ) := inceC p m z ξ
  have hR : ∀ x : ℝ, ((F x).re : ℂ) = F x := hP.ofReal_re'
  have hW (x : ℝ) : paraboloidalHc p m x ξ = ((gauge ξ x * (F x).re : ℝ) : ℂ) := by
    have hG : Complex.exp (-(ξ * Complex.cos (2 * (x : ℂ))) / 4) = (gauge ξ x : ℂ) := by
      unfold gauge
      push_cast
      simp only [neg_mul]
    rw [paraboloidalHc_def, hG, Complex.ofReal_mul, hR x]
  have hWreal (x : ℝ) : ((paraboloidalHc p m x ξ).re : ℂ) = paraboloidalHc p m x ξ := by
    simp only [hW, Complex.ofReal_re]
  have hSturm := isSturmLiouvilleSolution_of_whittakerHill
    (paraboloidal_isWhittakerHillSolution' (p := p) (m := m) ξ).1 hWreal
  have he : (fun x : ℝ => (paraboloidalHc p m x ξ).re) = fun x => gauge ξ x * (F x).re := by
    funext x
    simp only [hW, Complex.ofReal_re]
  rw [he] at hSturm
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => (F x).re) (deriv F x).re x :=
    (hE.1 x).hasDerivAt.real_of_complex
  have hBC : ODE.SatisfiesSeparatedBC (π / 2) false (if Even m then false else true)
      (fun x : ℝ => (F x).re) := by
    refine ⟨?_, boundary_re_of_reflect hE.1 (m := m) (fun z => by
      simp only [F, hP.pi_sub'', neg_one_pow_eq_of_mod_two_eq hpm])⟩
    have hF0 : deriv F 0 = 0 := deriv_zero_of_even' (f := F) (fun z => hP.neg_eq z)
    simp only [Bool.false_eq_true, ite_false, (hD 0).deriv, ofReal_zero, hF0, Complex.zero_re]
  refine ⟨hR, hSturm, satisfiesSeparatedBC_gauge (fun x => (hD x).differentiableAt) hBC,
    mul_pos (Real.exp_pos _) hInitial, normalization_re hR hNorm, ?_⟩
  have hne : ∃ z, F z ≠ 0 := ⟨0, fun h => hInitial.ne' (by simp [F, h])⟩
  have hk := (hP.zerosIco_eq_two_mul hE hne).2
  rw [zeros_gauge_mul_re_eq hR]
  simp only [F]
  rw [hCount] at hk
  omega

/-- The gauged sine polynomial has the boundary conditions and interior zero count of the
corresponding sine Mathieu function. -/
private theorem inceS_mode {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    Mode true (if Even m then true else false)
      (ξ, inceB p m ξ, (p + 1) * ξ, ξ ^ 2 / 8) ((m - 1) / 2) (fun z => inceS p m z ξ) := by
  obtain ⟨hP, hE, hCount, -, hNorm, hInitial, -, -⟩ := inceS_spec hm1 hm hpm ξ
  let F (z : ℂ) := inceS p m z ξ
  have hR : ∀ x : ℝ, ((F x).re : ℂ) = F x := hP.ofReal_re'
  have hW (x : ℝ) : paraboloidalHs p m x ξ = ((gauge ξ x * (F x).re : ℝ) : ℂ) := by
    have hG : Complex.exp (-(ξ * Complex.cos (2 * (x : ℂ))) / 4) = (gauge ξ x : ℂ) := by
      unfold gauge
      push_cast
      simp only [neg_mul]
    rw [paraboloidalHs_def, hG, Complex.ofReal_mul, hR x]
  have hWreal (x : ℝ) : ((paraboloidalHs p m x ξ).re : ℂ) = paraboloidalHs p m x ξ := by
    simp only [hW, Complex.ofReal_re]
  have hSturm := isSturmLiouvilleSolution_of_whittakerHill
    ((paraboloidal_isWhittakerHillSolution' (p := p) (m := m) ξ).2 hm1) hWreal
  have he : (fun x : ℝ => (paraboloidalHs p m x ξ).re) = fun x => gauge ξ x * (F x).re := by
    funext x
    simp only [hW, Complex.ofReal_re]
  rw [he] at hSturm
  have hD (x : ℝ) : HasDerivAt (fun x : ℝ => (F x).re) (deriv F x).re x :=
    (hE.1 x).hasDerivAt.real_of_complex
  have hBC : ODE.SatisfiesSeparatedBC (π / 2) true (if Even m then true else false)
      (fun x : ℝ => (F x).re) := by
    have hParity : (if Even (m + 1) then false else true : Bool) =
        (if Even m then true else false) := by
      simp only [Nat.even_add_one]
      by_cases h : Even m <;> simp [h]
    have he := boundary_re_of_reflect hE.1 (m := m + 1) (fun z => by
      simp only [hP.pi_sub'', neg_one_pow_eq_of_mod_two_eq hpm, pow_succ, mul_neg_one])
    rw [hParity] at he
    exact ⟨by simpa only [ite_true, ofReal_zero, Complex.zero_re] using
      congrArg Complex.re hP.apply_zero, he⟩
  have hAmp : 0 < initialAmplitude true (fun x => gauge ξ x * (F x).re) := by
    rw [initialAmplitude_gauge (fun x => (hD x).differentiableAt)]
    exact mul_pos (Real.exp_pos _) (by
      simpa only [initialAmplitude, ite_true, (hD 0).deriv, ofReal_zero] using hInitial)
  refine ⟨hR, hSturm, satisfiesSeparatedBC_gauge (fun x => (hD x).differentiableAt) hBC,
    hAmp, normalization_re hR hNorm, ?_⟩
  have hne : ∃ z, F z ≠ 0 := by
    by_contra! h
    have hz : F = 0 := funext h
    have he : deriv F 0 = 0 := by rw [hz]; simp
    exact hInitial.ne' (by simp only [F, he, Complex.zero_re])
  have hk := (hP.zerosIco_eq_two_mul hE hne).2
  rw [zeros_gauge_mul_re_eq hR]
  simp only [F]
  rw [hCount] at hk
  omega

/-- Convert a normalized real Mathieu eigenfunction, expressed in terms of its basic solution,
into the corresponding separated Sturm–Liouville data. -/
private theorem mathieu_mode_of_eq_basic {q a k : ℝ} {odd0 oddK : Bool} {count : ℕ} {F : ℂ → ℂ}
    (hk : 0 < k) (hSpec : a ∈ ODE.separatedSpectrum (fun x => 2 * q * Real.cos (2 * x))
      (π / 2) odd0 oddK)
    (hR : ∀ x : ℝ, ((F x).re : ℂ) = F x)
    (he : ∀ x : ℝ, (F x).re = k * ODE.basicSolution (fun x => 2 * q * Real.cos (2 * x)) odd0 a x)
    (hN : (1 / π : ℂ) * ∫ x in (0 : ℝ)..(2 * π), F x ^ 2 = 1)
    (hCount : {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ F x = 0}.ncard = count) :
    Mode odd0 oddK (0, a, 2 * q, 0) count F := by
  let V (x : ℝ) := 2 * q * Real.cos (2 * x)
  let W := ODE.basicSolution V odd0 a
  have hV : Continuous V := continuous_two_mul_cos_two_mul q
  obtain ⟨h0, h1, hb⟩ := ODE.basicSolution_initial_and_isSol hV odd0 a
  have hG : (fun x => gauge 0 x * (F x).re) = fun x => k * W x := by
    funext x
    simpa only [gauge, neg_zero, zero_mul, zero_div, Real.exp_zero, one_mul] using he x
  have hVE : potential (2 * q) 0 = V := by
    funext x
    simp only [potential, V, zero_mul, add_zero]
  have hDer : deriv (fun x => k * W x) = fun x => k * deriv W x :=
    funext fun x => ((hb.hasDerivAt x).const_mul k).deriv
  have hEnd := (ODE.mem_separatedSpectrum_iff (L := π / 2) hV odd0 oddK).mp hSpec
  refine ⟨hR, ?_, ?_, ?_, normalization_re hR hN, ?_⟩
  · simp only [hVE, hG]
    exact hb.const_mul k
  · rw [hG]
    simp only [ODE.SatisfiesSeparatedBC, hDer]
    constructor
    · cases odd0
      · simp only [Bool.false_eq_true, ite_false, W, h1, ODE.basicInitSlope, mul_zero]
      · simp only [ite_true, W, h0, ODE.basicInitValue, mul_zero]
    · cases oddK
      · have hL : deriv W (π / 2) = 0 := hEnd
        simp [hL]
      · have hL : W (π / 2) = 0 := hEnd
        simp [hL]
  · rw [hG]
    simp only [initialAmplitude, hDer]
    cases odd0
    · simpa only [Bool.false_eq_true, ite_false, W, h0, ODE.basicInitValue, mul_one] using hk
    · simpa only [ite_true, W, h1, ODE.basicInitSlope, mul_one] using hk
  · rw [zeros_gauge_mul_re_eq hR]
    exact hCount

/-- The normalized cosine Mathieu function carries the Sturm data with `m/2` interior zeros. -/
private theorem mathieuCe_mode (m : ℕ) (q : ℝ) :
    Mode false (if Even m then false else true)
      (0, mathieuA m q, 2 * q, 0) (m / 2) (fun z => mathieuCe m z q) := by
  have hSpec := (mathieuA_spec m q).1
  rw [mathieuSpecA_eq_sturmSpectrum] at hSpec
  have he x := (mathieuWI_ofReal_eq_sturmSolution (mathieuA m q) q x).1
  refine mathieu_mode_of_eq_basic (k := mathieuCeZero m q) (mathieuCeZero_pos m q) hSpec
    (fun x => ?_) (fun x => ?_) ?_ ?_
  · rw [mathieuCe_def, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [mathieuCe_def, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [integral_mathieuCe_sq, one_div, inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  · have e : {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuCe m x q = 0} =
        {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWI (mathieuA m q) q x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mathieuCe_def, mul_eq_zero,
        ofReal_ne_zero.mpr (mathieuCeZero_pos m q).ne', false_or]
    rw [e]
    exact ncard_eq_of_encard_eq_natCast (encard_zeros_mathieuWI_mathieuA m q)

/-- The normalized sine Mathieu function carries the Sturm data with `(m-1)/2` interior zeros. -/
private theorem mathieuSe_mode {m : ℕ} (hm : 1 ≤ m) (q : ℝ) :
    Mode true (if Even m then true else false)
      (0, mathieuB m q, 2 * q, 0) ((m - 1) / 2) (fun z => mathieuSe m z q) := by
  have hm0 : m ≠ 0 := by omega
  have hSpec := (mathieuB_spec hm0 q).1
  rw [mathieuSpecB_eq_sturmSpectrum] at hSpec
  have he x := (mathieuWII_ofReal_eq_sturmSolution (mathieuB m q) q x).1
  refine mathieu_mode_of_eq_basic (k := mathieuSeDerivZero m q) (mathieuSeDerivZero_pos m q) hSpec
    (fun x => ?_) (fun x => ?_) ?_ ?_
  · rw [mathieuSe_def, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [mathieuSe_def, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [integral_mathieuSe_sq, one_div, inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  · have e : {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuSe m x q = 0} =
        {x : ℝ | x ∈ Ioo 0 (π / 2) ∧ mathieuWII (mathieuB m q) q x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mathieuSe_def, mul_eq_zero,
        ofReal_ne_zero.mpr (mathieuSeDerivZero_pos m q).ne', false_or]
    rw [e]
    exact ncard_eq_of_encard_eq_natCast (encard_zeros_mathieuWII_mathieuB hm0 q)

/-- The gauged mode is nontrivial because its initial amplitude is positive. -/
private theorem Mode.ne_zero {odd0 oddK : Bool} {p : ℝ × ℝ × ℝ × ℝ} {count : ℕ} {F : ℂ → ℂ}
    (h : Mode odd0 oddK p count F) : (fun x => gauge p.1 x * (F x).re) ≠ 0 := by
  intro he
  have ha := h.amplitude
  rw [he] at ha
  cases odd0 <;> simp [initialAmplitude] at ha

/-- Convergence of the two potential coefficients implies convergence of the eigenvalues for
modes with the same separated boundary conditions and the same zero count. -/
private theorem tendsto_eigenvalue_of_mode {a b c ξ : ℕ → ℝ} {a₀ q : ℝ}
    {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} {odd0 oddK : Bool} {count : ℕ}
    (hF : ∀ᶠ j in atTop, Mode odd0 oddK (ξ j, a j, b j, c j) count (F j))
    (hF₀ : Mode odd0 oddK (0, a₀, 2 * q, 0) count F₀)
    (hb : Tendsto b atTop (𝓝 (2 * q))) (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 a₀) := by
  have h : Tendsto (fun j => |b j - 2 * q| + 2 * |c j|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, sub_self, norm_zero, mul_zero, add_zero] using
      ((hb.sub (tendsto_const_nhds (x := 2 * q))).norm.add (hc.norm.const_mul 2))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hF, h.eventually_lt_const hε] with j hj ht
  rw [Real.dist_eq]
  have he := abs_eigenvalue_sub_le (by positivity : 0 < π / 2) hj.equation hF₀.equation
    hj.ne_zero hF₀.ne_zero hj.boundary hF₀.boundary (hj.zeros.trans hF₀.zeros.symm)
    (fun x _ => abs_potential_sub_le (b j) (c j) q x)
  exact he.trans_lt ht

/-- The normalized real angular modes converge at each fixed angle when their coefficients
converge. -/
private theorem tendsto_mode {p : ℕ → ℝ × ℝ × ℝ × ℝ} {p₀ : ℝ × ℝ × ℝ × ℝ}
    {F : ℕ → ℂ → ℂ} {F₀ : ℂ → ℂ} {odd0 oddK : Bool} {count : ℕ}
    (hF : ∀ᶠ j in atTop, Mode odd0 oddK (p j) count (F j))
    (hF₀ : Mode odd0 oddK p₀ count F₀) (hp : Tendsto p atTop (𝓝 p₀)) (x : ℝ) :
    Tendsto (fun j => F j x) atTop (𝓝 (F₀ x)) := by
  obtain ⟨hm₀, he₀⟩ := eq_normalized_of_sturmSolution hF₀.equation hF₀.boundary hF₀.amplitude
    hF₀.normalization
  have hM : Tendsto (fun j => mass odd0 (p j)) atTop (𝓝 (mass odd0 p₀)) :=
    (continuous_mass odd0).tendsto p₀ |>.comp hp
  have hG : Tendsto (fun j => ungauged odd0 (p j) x) atTop (𝓝 (ungauged odd0 p₀ x)) := by
    have ht : Tendsto (fun j => (p j, x)) atTop (𝓝 (p₀, x)) :=
      hp.prodMk_nhds tendsto_const_nhds
    exact (continuous_ungauged odd0).tendsto (p₀, x) |>.comp ht
  have hS : Tendsto (fun j => (Real.sqrt (mass odd0 (p j)))⁻¹) atTop
      (𝓝 (Real.sqrt (mass odd0 p₀))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp hM).inv₀ (Real.sqrt_pos.mpr hm₀).ne'
  rw [← hF₀.real x, congrFun he₀ x]
  refine ((Complex.continuous_ofReal.tendsto _).comp (hS.mul hG)).congr' ?_
  filter_upwards [hF] with j hj
  obtain ⟨-, he⟩ := eq_normalized_of_sturmSolution hj.equation hj.boundary hj.amplitude
    hj.normalization
  rw [Function.comp_apply, ← congrFun he x, hj.real x]

/-- The Ince-to-Mathieu limit follows from stability of the separated real spectrum and of the
normalized initial-value solution under the converging Whittaker–Hill potentials. -/
private theorem tendsto_ince {m : ℕ} {q : ℝ} {P : ℕ → ℕ} {Ξ : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hPm : ∀ j, P j % 2 = m % 2) (hΞ : Tendsto Ξ atTop (𝓝 0))
    (hPΞ : Tendsto (fun j => (P j : ℝ) * Ξ j) atTop (𝓝 (2 * q))) (x : ℝ) :
    Tendsto (fun j => inceC (P j) m x (Ξ j)) atTop (𝓝 (mathieuCe m x q)) ∧
      Tendsto (fun j => inceA (P j) m (Ξ j)) atTop (𝓝 (mathieuA m q)) ∧
      (1 ≤ m → Tendsto (fun j => inceS (P j) m x (Ξ j)) atTop (𝓝 (mathieuSe m x q))) ∧
      (1 ≤ m → Tendsto (fun j => inceB (P j) m (Ξ j)) atTop (𝓝 (mathieuB m q))) := by
  let β (j : ℕ) := ((P j : ℝ) + 1) * Ξ j
  let γ (j : ℕ) := (Ξ j) ^ 2 / 8
  have hβ : Tendsto β atTop (𝓝 (2 * q)) := by
    simpa only [β, add_mul, one_mul, add_zero] using hPΞ.add hΞ
  have hγ : Tendsto γ atTop (𝓝 0) := by
    simpa only [γ, zero_pow two_ne_zero, zero_div] using (hΞ.pow 2).div_const 8
  have hm := hP.eventually (eventually_ge_atTop m)
  have hC : ∀ᶠ j in atTop, Mode false (if Even m then false else true)
      (Ξ j, inceA (P j) m (Ξ j), β j, γ j) (m / 2) (fun z => inceC (P j) m z (Ξ j)) :=
    hm.mono fun j hj => inceC_mode hj (hPm j).symm (Ξ j)
  have hA := tendsto_eigenvalue_of_mode hC (mathieuCe_mode m q) hβ hγ
  have hc := tendsto_mode hC (mathieuCe_mode m q) (hΞ.prodMk_nhds
    (hA.prodMk_nhds (hβ.prodMk_nhds hγ))) x
  have hS (hm1 : 1 ≤ m) : ∀ᶠ j in atTop, Mode true (if Even m then true else false)
      (Ξ j, inceB (P j) m (Ξ j), β j, γ j) ((m - 1) / 2) (fun z => inceS (P j) m z (Ξ j)) :=
    hm.mono fun j hj => inceS_mode hm1 hj (hPm j).symm (Ξ j)
  have hB (hm1 : 1 ≤ m) := tendsto_eigenvalue_of_mode (hS hm1) (mathieuSe_mode hm1 q) hβ hγ
  refine ⟨hc, hA, fun hm1 => ?_, hB⟩
  exact tendsto_mode (hS hm1) (mathieuSe_mode hm1 q) (hΞ.prodMk_nhds
    ((hB hm1).prodMk_nhds (hβ.prodMk_nhds hγ))) x

end InceLimit

/-- **Limit to Mathieu functions** (DLMF 28.31.14–28.31.15): if `p → ∞` (through integers
`≡ m mod 2`) and `ξ → 0` with `pξ → 2q` (real `q`), then `C_p^m(x, ξ) → ce_m(x, q)`,
`S_p^m(x, ξ) → se_m(x, q)` (`m ≥ 1`), `a_p^m(ξ) → a_m(q)` and `b_p^m(ξ) → b_m(q)` (`m ≥ 1`). -/
@[dlmf 28.31.E14, dlmf 28.31.E15]
theorem ince_tendsto_mathieu {m : ℕ} {q : ℝ} {P : ℕ → ℕ} {Ξ : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hPm : ∀ j, P j % 2 = m % 2) (hΞ : Tendsto Ξ atTop (𝓝 0))
    (hPΞ : Tendsto (fun j => (P j : ℝ) * Ξ j) atTop (𝓝 (2 * q))) (x : ℝ) :
    Tendsto (fun j => inceC (P j) m x (Ξ j)) atTop (𝓝 (mathieuCe m x q)) ∧
      Tendsto (fun j => inceA (P j) m (Ξ j)) atTop (𝓝 (mathieuA m q)) ∧
      (1 ≤ m → Tendsto (fun j => inceS (P j) m x (Ξ j)) atTop (𝓝 (mathieuSe m x q))) ∧
      (1 ≤ m → Tendsto (fun j => inceB (P j) m (Ξ j)) atTop (𝓝 (mathieuB m q))) := by
  exact InceLimit.tendsto_ince hP hPm hΞ hPΞ x

end DLMF.Mathieu
