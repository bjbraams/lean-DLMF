/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.Legendre.Basic.Functions
import DLMF.Legendre.ZeroTools
import DLMF.Spheroidal.Basic.Equation
import DLMF.Spheroidal.Existence
import all DLMF.Spheroidal.IrregularInfinity
import DLMF.Spheroidal.Parity
import DLMFMathlib.Analysis.ODE.SturmComparison
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# The spheroidal differential equation (DLMF §30.2, §30.3(i))

The irregular singularity of the spheroidal equation 30.2.1 at infinity, its special cases
`γ = 0`, and the bounded solutions.

## Main results

* `spheroidal_irregular_infinity`: the irregular singularity of rank 1 at `∞` (§30.2(i)).
* `DLMF.Spheroidal.Real.isSpheroidalSolution_ferrersP`, `isSpheroidalZetaSolution_sphericalJ`: the
  case `γ = 0` (the associated Legendre equation 14.2.2 and the spherical Bessel equation 10.47.1).
* `exists_bounded_iff_mem_spheroidalSpectrum`: bounded solutions exist exactly on the spectrum
  (§30.3(i)).

## Implementation notes

The transformed forms, the indicial exponents, the Mathieu case, the factor equation and the
generalized equations are in `DLMF.Spheroidal.Basic.Equation`.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Spheroidal

/-! ### Calculus helpers -/

/-- `z · (n z^{n-1}) = n zⁿ` for every natural `n` (with `z^{0-1} = z⁰` in `ℕ`). -/
private lemma mul_natCast_mul_pow_sub_one (n : ℕ) (z : ℂ) :
    z * ((n : ℂ) * z ^ (n - 1)) = n * z ^ n := by
  rcases n with _ | n
  · simp
  · simp [pow_succ]; ring

/-- `z² · (n (n - 1) z^{n-2}) = n (n - 1) zⁿ` for every natural `n`, with truncated subtraction in
the exponent. -/
private lemma sq_mul_natCast_mul_pow_sub_two (n : ℕ) (z : ℂ) :
    z ^ 2 * ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 1 - 1))) = n * (n - 1) * z ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · simp [pow_succ]; ring

/-! ### §30.2(i) Singularities -/

/-- **Irregular singularity at infinity** (DLMF §30.2(i)): for `γ ≠ 0`, 30.2.1 has an irregular
singular point of rank 1 at `z = ∞`: every nonzero solution on a neighbourhood of `∞` grows or
decays like `exp(±iγz) z^{ρ}` there, so `w(z) e^{∓iγz}` has at most polynomial behaviour along
suitable rays. The statement gives the existence of the two formal exponents: there are
solutions on `{|z| > 1} ∖ (-∞, -1]` with `w(z) ∼ e^{±iγz}/z` as `z → +∞` along the reals. -/
@[dlmf 30.2.i]
theorem spheroidal_irregular_infinity (lam μ γ : ℂ) (hγ : γ ≠ 0) :
    ∀ s : ℂ, s = 1 ∨ s = -1 → ∃ w : ℂ → ℂ,
      IsSpheroidalSolutionOn lam (γ ^ 2) μ {z : ℂ | 1 < ‖z‖ ∧ z + 1 ∈ slitPlane} w ∧
      Tendsto (fun x : ℝ => (x : ℂ) * Complex.exp (-(s * I * γ * x)) * w x) atTop (𝓝 1) := by
  exact IrregularInfinity.exists_isSpheroidalSolutionOn_exterior_asymptotic lam μ γ hγ

/-! ### §30.2(iii) Special cases -/

/-- **`γ = 0`: the associated Legendre equation** (DLMF §30.2(iii), 14.2.2): the Ferrers function
`𝖯^m_n(x)` solves 30.2.1 on `(-1, 1)` with `γ = 0`, `λ = n(n+1)`, `μ = m`. -/
@[dlmf 30.2.iii]
theorem Real.isSpheroidalSolution_ferrersP (n m : ℕ) :
    DLMF.Spheroidal.Real.IsSpheroidalSolution ((n : ℝ) * (n + 1)) 0 m
      (fun x => (DLMF.Legendre.ferrersP n m x).re) := by
  have key : ∀ x ∈ Ioo (-1 : ℝ) 1, _ := fun x hx =>
    DLMF.Legendre.LegendreSturm.ferrersP_solution (n : ℝ) (m : ℝ) hx
  simp only [Complex.ofReal_natCast] at key
  have hd : ∀ x ∈ Ioo (-1 : ℝ) 1, deriv (fun t => (DLMF.Legendre.ferrersP n m t).re) x =
      (deriv (DLMF.Legendre.ferrersP n m) x).re := fun x hx => (key x hx).1.deriv
  refine ⟨fun x hx => (key x hx).1.differentiableAt, fun x hx => ?_⟩
  have h2 := (key x hx).2
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  rw [hd t ht]

/-- **`γ = 0` in 30.2.4: the spherical Bessel equation** (DLMF §30.2(iii), 10.47.1): with `γ = 0`
and `μ` arbitrary, 30.2.4 reads `ζ² w'' + 2ζ w' + (ζ² - λ) w = 0`, which for `λ = n(n+1)` is
satisfied by the spherical Bessel function `j_n` (`DLMF.Bessel.sphericalJ`). -/
@[dlmf 30.2.iii]
theorem isSpheroidalZetaSolution_sphericalJ (n : ℕ) (μ : ℂ) :
    IsSpheroidalZetaSolution ((n : ℂ) * (n + 1)) 0 μ univ (DLMF.Bessel.sphericalJ n) := by
  set b : ℂ := (n : ℂ) + 3 / 2
  set c : ℂ := Real.sqrt π / (2 : ℂ) ^ (n + 1)
  let F : ℕ → ℂ → ℂ := fun j => regularizedHGFun (∅ : Multiset ℂ) {b + j}
  have hF : ∀ j w, HasDerivAt (F j) (F (j + 1) w) w := by
    intro j w
    have := DLMF.Bessel.hasDerivAt_regularized0F1 (b + j) w
    simpa [F, add_assoc] using this
  have hu : ∀ z : ℂ, HasDerivAt (fun z : ℂ => -z ^ 2 / 4) (-z / 2) z := by
    intro z
    have := ((hasDerivAt_pow 2 z).neg.div_const 4)
    convert this using 1; push_cast; ring
  have hP : ∀ z : ℂ, HasDerivAt (fun z : ℂ => z ^ n) ((n : ℂ) * z ^ (n - 1)) z := by
    intro z; simpa using hasDerivAt_pow n z
  have hP' : ∀ z : ℂ, HasDerivAt (fun z : ℂ => (n : ℂ) * z ^ (n - 1))
      ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 1 - 1))) z := by
    intro z; exact (by simpa using hasDerivAt_pow (n - 1) z : HasDerivAt _ _ z).const_mul _
  have hw : DLMF.Bessel.sphericalJ n = fun z => c * (z ^ n * F 0 (-z ^ 2 / 4)) := by
    funext z; simp only [DLMF.Bessel.sphericalJ, F, c, b]; simp; ring_nf
  have hd1 : ∀ z, HasDerivAt (DLMF.Bessel.sphericalJ n)
      (c * ((n : ℂ) * z ^ (n - 1) * F 0 (-z ^ 2 / 4) +
        z ^ n * (F 1 (-z ^ 2 / 4) * (-z / 2)))) z := by
    intro z; rw [hw]
    exact ((hP z).mul ((hF 0 _).comp z (hu z))).const_mul c
  have hD1 : deriv (DLMF.Bessel.sphericalJ n) = fun z => c *
      ((n : ℂ) * z ^ (n - 1) * F 0 (-z ^ 2 / 4) +
        z ^ n * (F 1 (-z ^ 2 / 4) * (-z / 2))) := funext fun z => (hd1 z).deriv
  have hm : ∀ z : ℂ, HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) z := by
    intro z; simpa using ((hasDerivAt_id z).neg.div_const 2)
  have hd2 : ∀ z, HasDerivAt (deriv (DLMF.Bessel.sphericalJ n))
      (c * (((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 1 - 1)) * F 0 (-z ^ 2 / 4) +
          (n : ℂ) * z ^ (n - 1) * (F 1 (-z ^ 2 / 4) * (-z / 2))) +
        ((n : ℂ) * z ^ (n - 1) * (F 1 (-z ^ 2 / 4) * (-z / 2)) +
          z ^ n * (F 2 (-z ^ 2 / 4) * (-z / 2) * (-z / 2) + F 1 (-z ^ 2 / 4) * (-1 / 2))))) z := by
    intro z; rw [hD1]
    have h1 := ((hF 0 _).comp z (hu z))
    have h2 := (((hF 1 _).comp z (hu z))).mul (hm z)
    exact (((hP' z).mul h1).add ((hP z).mul h2)).const_mul c
  refine ⟨fun z _ => (hd1 z).differentiableAt, fun z _ => (hd2 z).differentiableAt,
    fun z _ => ?_⟩
  rw [(hd2 z).deriv, hD1, hw]
  have hode := DLMF.Bessel.regularized0F1_ode b (-z ^ 2 / 4)
  have e0 : deriv (regularizedHGFun (∅ : Multiset ℂ) {b}) = F 1 := by
    funext w; rw [DLMF.Bessel.deriv_regularized0F1]; simp [F]
  have e : deriv (F 1) = F 2 := by
    funext w; exact (hF 1 w).deriv
  rw [e0, e] at hode
  have a1 := mul_natCast_mul_pow_sub_one n z
  have a2 := sq_mul_natCast_mul_pow_sub_two n z
  have hF0 : regularizedHGFun (∅ : Multiset ℂ) {b} = F 0 := by simp [F]
  rw [hF0] at hode
  simp only [sub_zero, zero_mul, zero_div]
  linear_combination c * F 0 (-z ^ 2 / 4) * a2 - c * z ^ 2 * F 1 (-z ^ 2 / 4) * a1 +
    2 * c * F 0 (-z ^ 2 / 4) * a1 - c * z ^ n * z ^ 2 * hode

/-! ### §30.3(i) Bounded solutions -/

/-- Squaring a half-integral power of a nonnegative base recovers the integer power. -/
private theorem sq_rpow_natCast_half {p : ℝ} (hp : 0 ≤ p) (m : ℕ) :
    (p ^ ((m : ℝ) / 2)) ^ (2 : ℕ) = p ^ m := by
  calc
    (p ^ ((m : ℝ) / 2)) ^ (2 : ℕ) = p ^ (((m : ℝ) / 2) * 2) := by
      rw [Real.rpow_mul hp, Real.rpow_two]
    _ = p ^ m := by rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]

/-- The factor from the regular exponent at `1`, multiplied by its indicial power,
solves the real spheroidal equation from `0` to `1`. -/
private theorem frobeniusReal_spheroidal_solution (m : ℕ) (γ2 lam : ℝ) :
    let g : ℝ → ℝ := fun x => (1 - x ^ 2) ^ ((m : ℝ) / 2) * frobeniusSolutionReal m γ2 lam x
    ∀ x ∈ Ioo (-1 / 2 : ℝ) 1, HasDerivAt g (-(m : ℝ) * x / (1 - x ^ 2) * g x +
      (1 - x ^ 2) ^ ((m : ℝ) / 2) * frobeniusSolutionRealDeriv m γ2 lam x) x ∧
      HasDerivAt (fun t => (1 - t ^ 2) * deriv g t)
        (-(lam + γ2 * (1 - x ^ 2) - (m : ℝ) ^ 2 / (1 - x ^ 2)) * g x) x := by
  let p : ℝ → ℝ := fun x => 1 - x ^ 2
  let H : ℝ → ℝ := fun x => p x ^ ((m : ℝ) / 2)
  let Y := frobeniusSolutionReal m γ2 lam
  let Y' := frobeniusSolutionRealDeriv m γ2 lam
  let g : ℝ → ℝ := fun x => H x * Y x
  let J : ℝ → ℝ := fun x => p x ^ (m + 1) * Y' x
  let I := Ioo (-1 / 2 : ℝ) 1
  have hI : I ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num)
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < p x := by
    have hx' := hI hx
    dsimp [p]
    nlinarith [hx'.1, hx'.2]
  have hH (x : ℝ) (hx : x ∈ I) : 0 < H x := Real.rpow_pos_of_pos (hpos x hx) _
  have hH₂ (x : ℝ) (hx : x ∈ I) : H x ^ 2 = p x ^ m := sq_rpow_natCast_half (hpos x hx).le m
  have habs (x : ℝ) (hx : x ∈ I) : |x - 1| < 5 / 3 := by
    rw [abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdd (x : ℝ) (hx : x ∈ I) : HasDerivAt H (-(m : ℝ) * x / p x * H x) x := by
    simpa [H, p, neg_mul, neg_div] using hasDerivAt_one_sub_sq_rpow_half m (hI hx)
  have hg (x : ℝ) (hx : x ∈ I) :
      HasDerivAt g (-(m : ℝ) * x / p x * g x + H x * Y' x) x := by
    simpa only [g, Y, Y', Pi.mul_def, mul_assoc] using
      (hdd x hx).mul (hasDerivAt_frobeniusReal m γ2 lam (habs x hx))
  dsimp only
  intro x hx
  refine ⟨hg x hx, ?_⟩
  have heq : (fun t => p t * deriv g t) =ᶠ[𝓝 x] fun t => (H t)⁻¹ * J t - m * t * g t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [(hg t ht).deriv]
    dsimp only [J]
    rw [pow_succ, ← hH₂ t ht]
    field_simp [(hH t ht).ne', (hpos t ht).ne']
    ring
  have hInv : HasDerivAt (fun t => (H t)⁻¹) ((m : ℝ) * x / p x * (H x)⁻¹) x := by
    refine ((hdd x hx).inv (hH x hx).ne').congr_deriv ?_
    field_simp [(hH x hx).ne', (hpos x hx).ne']
  have hJ := hasDerivAt_frobeniusReal_flux m γ2 lam (habs x hx)
  have hmx : HasDerivAt (fun t => (m : ℝ) * t) m x := by
    simpa using (hasDerivAt_id x).const_mul (m : ℝ)
  have hd := (hInv.mul hJ).sub (hmx.mul (hg x hx))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  change _ = -(lam + γ2 * p x - (m : ℝ)^2 / p x) * g x
  dsimp only [J, g]
  rw [pow_succ, ← hH₂ x hx]
  simp only [← show p x = 1 - x ^ 2 from rfl]
  field_simp [(hH x hx).ne', (hpos x hx).ne']
  ring

/-- Reflection preserves the real spheroidal equation. -/
private theorem spheroidalSolution_reflect {lam γ2 μ : ℝ} {f : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ f) :
    DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ (fun x => f (-x)) := by
  have hs (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : -x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun t => f (-t)) (-(deriv f (-x))) x := by
    simpa [Function.comp_def] using
      (hf.differentiableAt (-x) (hs x hx)).hasDerivAt.comp x (hasDerivAt_neg' x)
  refine ⟨fun x hx => (hd x hx).differentiableAt, fun x hx => ?_⟩
  have hh := ((hf.hasDerivAt (-x) (hs x hx)).comp x (hasDerivAt_neg' x)).neg
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv (by simp)
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  rw [(hd t ht).deriv]
  simp

/-- The only solution vanishing to first order at the midpoint is zero on the interval. -/
private theorem spheroidalSolution_eq_zero_of_initial {lam γ2 μ : ℝ} {f : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 μ f) (hf₀ : f 0 = 0)
    (hf₁ : deriv f 0 = 0) : EqOn f 0 (Ioo (-1 : ℝ) 1) := by
  let p : ℝ → ℝ := fun t => 1 - t ^ 2
  let P : ℝ → ℝ := fun t => 2 * t / p t
  let Q : ℝ → ℝ := fun t => -(lam + γ2 * p t - μ ^ 2 / p t) / p t
  have hp (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : p t ≠ 0 := by
    dsimp [p]
    exact ne_of_gt (by nlinarith [ht.1, ht.2])
  have hp₁ : ContinuousOn p (Ioo (-1 : ℝ) 1) := by fun_prop
  have hP : ContinuousOn P (Ioo (-1 : ℝ) 1) := (by fun_prop : ContinuousOn (fun t : ℝ =>
    2 * t) (Ioo (-1 : ℝ) 1)).div hp₁ hp
  have hQ : ContinuousOn Q (Ioo (-1 : ℝ) 1) :=
    ((continuousOn_const.add (hp₁.const_mul γ2)).sub (continuousOn_const.div hp₁ hp)).neg.div hp₁ hp
  refine (ODE.eqOn_of_linear_ode (t₀ := 0) (f' := deriv f) (g' := fun _ => 0) isOpen_Ioo
    ordConnected_Ioo (by norm_num) hP hQ (fun t ht => ⟨(hf.differentiableAt t ht).hasDerivAt, ?_⟩)
    (fun t _ => ⟨hasDerivAt_const t 0, by simpa using hasDerivAt_const t (0 : ℝ)⟩) hf₀ hf₁).1
  have hp₂ : HasDerivAt p (-(2 * t)) t := by
    dsimp [p]
    convert (hasDerivAt_pow 2 t).const_sub 1 using 1
    ring
  refine (((hf.hasDerivAt t ht).div hp₂ (hp t ht)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (mul_div_cancel_left₀ _ (hp x hx)).symm
  · change _ = P t * deriv f t + Q t * f t
    dsimp only [P, Q]
    simp only [← show p t = 1 - t ^ 2 from rfl]
    field_simp [hp t ht]
    ring

/-- Boundedness at the right endpoint forces the Wronskian with the regular
Frobenius solution there to vanish. -/
private theorem spheroidalSolution_wronskian_eq_zero_of_bounded {m : ℕ} {γ2 lam : ℝ} {f : ℝ → ℝ}
    (hf : DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 m f)
    {C : ℝ} (hb : ∀ x ∈ Ioo (-1 : ℝ) 1, |f x| ≤ C) :
    deriv f 0 * frobeniusSolutionReal m γ2 lam 0 -
      f 0 * frobeniusSolutionRealDeriv m γ2 lam 0 = 0 := by
  let p : ℝ → ℝ := fun x => 1 - x ^ 2
  let H : ℝ → ℝ := fun x => p x ^ ((m : ℝ) / 2)
  let Y := frobeniusSolutionReal m γ2 lam
  let g : ℝ → ℝ := fun x => H x * Y x
  let W := ODE.sturmWronskian p f (deriv f) g (deriv g)
  let w := W 0
  let I := Ioo (-1 / 2 : ℝ) 1
  have hI : I ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num)
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < p x := by
    have hx' := hI hx
    dsimp [p]
    nlinarith [hx'.1, hx'.2]
  have hH (x : ℝ) (hx : x ∈ I) : 0 < H x := Real.rpow_pos_of_pos (hpos x hx) _
  have hH₂ (x : ℝ) (hx : x ∈ I) : H x ^ 2 = p x ^ m := sq_rpow_natCast_half (hpos x hx).le m
  have hg (x : ℝ) (hx : x ∈ I) := frobeniusReal_spheroidal_solution m γ2 lam x hx
  have hw : w = deriv f 0 * Y 0 - f 0 * frobeniusSolutionRealDeriv m γ2 lam 0 := by
    have he := (hg 0 (by norm_num [I])).1.deriv
    change deriv g 0 = _ at he
    simp [w, W, ODE.sturmWronskian, p, g, H, he]
  rw [← hw]
  by_contra hw₀
  let V : ℝ → ℝ := fun x => lam + γ2 * p x - (m : ℝ) ^ 2 / p x
  have hW (x : ℝ) (hx : x ∈ I) : HasDerivAt W 0 x := by
    have hfx := hf.hasDerivAt x (hI hx)
    have hgx := (hg x hx).2
    rw [neg_mul] at hfx hgx
    simpa only [sub_self, zero_mul] using ODE.hasDerivAt_sturmWronskian
      (p := p) (q₁ := V) (q₂ := V) (v := g)
      (hf.differentiableAt x (hI hx)).hasDerivAt hfx
      ((hg x hx).1.differentiableAt.hasDerivAt) hgx
  have hWc : EqOn W (fun _ => w) I := isOpen_Ioo.eqOn_of_deriv_eq
    (convex_Ioo _ _).isPreconnected (fun x hx => (hW x hx).differentiableAt.differentiableWithinAt)
    (differentiableOn_const w) (fun x hx => by rw [(hW x hx).deriv]; simp) (by norm_num [I]) rfl
  have hY₁ : Y 1 = 1 := frobeniusReal_one m γ2 lam
  have hYc : ContinuousAt Y 1 :=
    (hasDerivAt_frobeniusReal m γ2 lam (x := 1) (by norm_num)).continuousAt
  obtain ⟨ε, hε, hεY⟩ : ∃ ε > 0, ∀ x : ℝ, dist x 1 < ε → Y x ∈ Ioo (1 / 2 : ℝ) 2 := by
    have hmem : ∀ᶠ x in 𝓝 (1 : ℝ), Y x ∈ Ioo (1 / 2 : ℝ) 2 :=
      hYc.eventually (Ioo_mem_nhds (by rw [hY₁]; norm_num) (by rw [hY₁]; norm_num))
    exact Metric.eventually_nhds_iff_ball.mp hmem
  let b := max 0 (1 - ε / 2)
  let J := Ioo b 1
  have hb₀ : 0 ≤ b := le_max_left _ _
  have hb₁ : b < 1 := max_lt (by norm_num) (by linarith)
  have hJI : J ⊆ I := Ioo_subset_Ioo_left (by linarith)
  have hY (x : ℝ) (hx : x ∈ J) : Y x ∈ Ioo (1 / 2 : ℝ) 2 := by
    apply hεY x
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hx.2)]
    have hbx := (le_max_right 0 (1 - ε / 2)).trans_lt hx.1
    linarith
  have hYpos (x : ℝ) (hx : x ∈ J) : 0 < Y x := (by norm_num : (0 : ℝ) < 1 / 2).trans (hY x hx).1
  let Φ : ℝ → ℝ := fun x => w * (f x / g x)
  have hΦ (x : ℝ) (hx : x ∈ J) :
      HasDerivAt Φ (w ^ 2 / (p x * H x ^ 2 * Y x ^ 2)) x := by
    have hxI := hJI hx
    have hgx : g x ≠ 0 := (mul_pos (hH x hxI) (hYpos x hx)).ne'
    have h := ((hf.differentiableAt x (hI hxI)).hasDerivAt.div
      ((hg x hxI).1.differentiableAt.hasDerivAt) hgx).const_mul w
    refine h.congr_deriv ?_
    have hwx := hWc hxI
    change ODE.sturmWronskian p f (deriv f) g (deriv g) x = w at hwx
    rw [ODE.sturmWronskian_def] at hwx
    change w * ((deriv f x * g x - f x * deriv g x) / g x ^ 2) = _
    have hnum : w * (deriv f x * g x - f x * deriv g x) = w ^ 2 / p x := by
      apply (eq_div_iff (hpos x hxI).ne').2
      linear_combination w * hwx
    rw [← mul_div_assoc, hnum, div_div, show g x ^ 2 = H x ^ 2 * Y x ^ 2 from mul_pow _ _ _]
    rw [mul_assoc]
  -- A comparison primitive grows logarithmically for `m = 0`, and as `p⁻ᵐ` otherwise.
  let M : ℝ := if m = 0 then 1 else m
  let G : ℝ → ℝ := fun x => if m = 0 then -Real.log (p x) else (p x ^ m)⁻¹
  let K := w ^ 2 / (8 * M)
  have hM : 0 < M := by
    dsimp only [M]
    split_ifs with hm
    · norm_num
    · exact_mod_cast Nat.pos_of_ne_zero hm
  have hK : 0 < K := div_pos (sq_pos_of_ne_zero hw₀) (mul_pos (by norm_num) hM)
  have hpder (x : ℝ) : HasDerivAt p (-(2 * x)) x := by
    simpa [p] using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
  have hG (x : ℝ) (hx : x ∈ J) : HasDerivAt G (2 * M * x / (p x * H x ^ 2)) x := by
    have hpx := (hpos x (hJI hx)).ne'
    rw [hH₂ x (hJI hx)]
    by_cases hm : m = 0
    · simpa [G, M, hm, Pi.neg_def, neg_div] using ((hpder x).log hpx).neg
    · have hpow : p x ^ m ≠ 0 := pow_ne_zero m hpx
      have hd := ((hpder x).pow m).inv hpow
      have hfun : (p ^ m)⁻¹ = fun t => (p t ^ m)⁻¹ := by ext t; simp
      rw [hfun] at hd
      simp only [G, M, ite_eq_right hm]
      refine hd.congr_deriv ?_
      have hpw : p x ^ m = p x ^ (m - 1) * p x := by
        conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ]
      have hdiv : p x ^ (m - 1) = p x ^ m / p x := (eq_div_iff hpx).2 hpw.symm
      simp only [Pi.pow_apply]
      rw [hdiv]
      field_simp [hpx, hpow]
  have hD (x : ℝ) (hx : x ∈ J) :
      K * (2 * M * x / (p x * H x ^ 2)) ≤ w ^ 2 / (p x * H x ^ 2 * Y x ^ 2) := by
    have hp := mul_pos (hpos x (hJI hx)) (sq_pos_of_ne_zero (hH x (hJI hx)).ne')
    have hy := sq_pos_of_ne_zero (hYpos x hx).ne'
    have hy₄ : Y x ^ 2 ≤ 4 := by nlinarith [(hY x hx).2, hYpos x hx]
    calc
      K * (2 * M * x / (p x * H x ^ 2)) = w ^ 2 * x / (4 * (p x * H x ^ 2)) := by
        dsimp only [K]
        field_simp [hM.ne', hp.ne']
        ring
      _ ≤ w ^ 2 / (4 * (p x * H x ^ 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2.le (sq_nonneg w)
      _ ≤ w ^ 2 / (p x * H x ^ 2 * Y x ^ 2) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp hy)
        rw [mul_comm 4]
        exact mul_le_mul_of_nonneg_left hy₄ hp.le
  have hmono : MonotoneOn (fun x => Φ x - K * G x) J := by
    have hd (x : ℝ) (hx : x ∈ J) : HasDerivAt (fun t => Φ t - K * G t)
        (w ^ 2 / (p x * H x ^ 2 * Y x ^ 2) - K * (2 * M * x / (p x * H x ^ 2))) x :=
      (hΦ x hx).sub ((hG x hx).const_mul K)
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro x hx
      rw [(hd x hx).deriv]
      exact sub_nonneg.2 (hD x hx)
  let x₀ := (b + 1) / 2
  have hx₀ : x₀ ∈ J := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  let D := Φ x₀ - K * G x₀
  have hcmp : ∀ᶠ x : ℝ in 𝓝[<] 1, K * G x + D ≤ Φ x := by
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
    have hxJ : x ∈ J := ⟨hx₀.1.trans hx.1, hx.2⟩
    have := hmono hx₀ hxJ hx.1.le
    dsimp only [D]
    linarith
  have hJ : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ J := Ioo_mem_nhdsLT hb₁
  have hpn : Tendsto p (𝓝[<] 1) (𝓝 0) := by
    have hpC : Continuous p := by fun_prop
    simpa [p] using (hpC.continuousAt (x := 1)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hb 0 (by norm_num))
  have hquot (x : ℝ) (hx : x ∈ J) : |w * f x / Y x| ≤ 2 * |w| * C := by
    rw [abs_div, abs_mul, abs_of_pos (hYpos x hx)]
    apply (div_le_iff₀ (hYpos x hx)).2
    calc
      |w| * |f x| ≤ |w| * C := mul_le_mul_of_nonneg_left (hb x (hI (hJI hx))) (abs_nonneg w)
      _ ≤ 2 * |w| * C * Y x := by
        nlinarith [mul_nonneg (abs_nonneg w) hC,
          mul_nonneg (mul_nonneg (abs_nonneg w) hC) (sub_nonneg.mpr (hY x hx).1.le)]
  by_cases hm : m = 0
  · have hGlim : Tendsto G (𝓝[<] 1) atTop := by
      have hp' : Tendsto p (𝓝[<] 1) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hpn,
        hJ.mono fun x hx => (hpos x (hJI hx)).ne'⟩
      simpa only [G, hm, ite_true, Function.comp_def] using
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hp')
    have hbig := ((hGlim.const_mul_atTop hK).eventually_gt_atTop (2 * |w| * C - D))
    have hfalse : ∀ᶠ x : ℝ in 𝓝[<] 1, False := by
      filter_upwards [hcmp, hJ, hbig] with x hx hxJ hgt
      have heq : Φ x = w * f x / Y x := by simp [Φ, g, H, hm, mul_div_assoc]
      have hle := (le_abs_self (w * f x / Y x)).trans (hquot x hxJ)
      linarith
    obtain ⟨_, hf⟩ := hfalse.exists
    exact hf
  · have hHn : Tendsto H (𝓝[<] 1) (𝓝 0) := by
      have he : 0 < (m : ℝ) / 2 := by positivity
      have hpw := Real.continuous_rpow_const he.le
      simpa [H, Function.comp_def, Real.zero_rpow he.ne'] using hpw.continuousAt.tendsto.comp hpn
    have hΦn : Tendsto (fun x => H x ^ 2 * Φ x) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x => H x * (2 * |w| * C)) ?_ ?_
      · filter_upwards [hJ] with x hx
        have he : H x ^ 2 * Φ x = H x * (w * f x / Y x) := by
          dsimp only [Φ, g]
          field_simp [(hH x (hJI hx)).ne', (hYpos x hx).ne']
        rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (hH x (hJI hx))]
        exact mul_le_mul_of_nonneg_left (hquot x hx) (hH x (hJI hx)).le
      · simpa using hHn.mul_const (2 * |w| * C)
    have ht : Tendsto (fun x => K + H x ^ 2 * D) (𝓝[<] 1) (𝓝 K) := by
      simpa using (tendsto_const_nhds (x := K)).add ((hHn.pow 2).mul_const D)
    have hle : K ≤ 0 := le_of_tendsto_of_tendsto ht hΦn (by
      filter_upwards [hcmp, hJ] with x hx hxJ
      have h₀ := mul_le_mul_of_nonneg_left hx (sq_nonneg (H x))
      have hprod : H x ^ 2 * G x = 1 := by
        simp [G, hm, hH₂ x (hJI hxJ), pow_ne_zero m (hpos x (hJI hxJ)).ne']
      calc
        K + H x ^ 2 * D = H x ^ 2 * (K * G x + D) := by rw [mul_add, mul_left_comm, hprod, mul_one]
        _ ≤ H x ^ 2 * Φ x := h₀)
    exact hK.not_ge hle

/-- **Bounded solutions** (DLMF §30.3(i)): for real `λ`, 30.2.1 with `μ = m` has a nonzero
solution bounded on `(-1, 1)` iff `λ` lies in the spectrum, i.e. iff it has a nonzero solution
of the form `(1-x²)^{m/2} g(x)` with `g` entire. -/
@[dlmf 30.3.i]
theorem exists_bounded_iff_mem_spheroidalSpectrum (m : ℕ) (γ2 lam : ℝ) :
    (∃ f : ℝ → ℝ, DLMF.Spheroidal.Real.IsSpheroidalSolution lam γ2 m f ∧
        (∃ x ∈ Ioo (-1 : ℝ) 1, f x ≠ 0) ∧
      ∃ C, ∀ x ∈ Ioo (-1 : ℝ) 1, |f x| ≤ C) ↔ lam ∈ spheroidalSpectrum m γ2 := by
  rw [spheroidalSpectrum_eq_factorSpectrum]
  constructor
  · rintro ⟨f, hf, ⟨x, hx, hfx⟩, C, hC⟩
    let Y₀ := frobeniusSolutionReal m γ2 lam 0
    let Y₁ := frobeniusSolutionRealDeriv m γ2 lam 0
    have h₀ := spheroidalSolution_wronskian_eq_zero_of_bounded hf hC
    have hC' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : |f (-t)| ≤ C :=
      hC (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h₁ := spheroidalSolution_wronskian_eq_zero_of_bounded (spheroidalSolution_reflect hf) hC'
    have hDeriv : deriv (fun t => f (-t)) 0 = -deriv f 0 := by
      have hd := ((hf.differentiableAt (-(0 : ℝ)) (by norm_num)).hasDerivAt.comp (0 : ℝ)
        (hasDerivAt_neg' (0 : ℝ)))
      simpa only [Function.comp_def, neg_zero, mul_neg, mul_one] using hd.deriv
    rw [hDeriv, neg_zero] at h₁
    change deriv f 0 * Y₀ - f 0 * Y₁ = 0 at h₀
    change -deriv f 0 * Y₀ - f 0 * Y₁ = 0 at h₁
    have hprod : Y₀ * Y₁ = 0 := by
      by_contra hn
      have hY₀ : Y₀ ≠ 0 := fun h => hn (by rw [h, zero_mul])
      have hY₁ : Y₁ ≠ 0 := fun h => hn (by rw [h, mul_zero])
      have hf₀ : f 0 = 0 := (mul_eq_zero.mp (show f 0 * Y₁ = 0 by
        linear_combination -(h₀ + h₁) / 2)).resolve_right hY₁
      have hf₁ : deriv f 0 = 0 := (mul_eq_zero.mp (show deriv f 0 * Y₀ = 0 by
        linear_combination (h₀ - h₁) / 2)).resolve_right hY₀
      exact hfx (spheroidalSolution_eq_zero_of_initial hf hf₀ hf₁ hx)
    apply exists_entire_factorSolution
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from ofReal_zero.symm,
      frobeniusSolution_ofReal, deriv_frobeniusSolution_ofReal m γ2 lam (by norm_num),
      ← ofReal_mul]
    exact_mod_cast hprod
  · intro hm
    obtain ⟨g, hg, hode, hreal, hdata₀, hdata₁⟩ := exists_real_factorSolution_unit_data hm
    let H : ℝ → ℝ := fun t => (1 - t ^ 2) ^ ((m : ℝ) / 2)
    let f : ℝ → ℝ := fun t => H t * (g t).re
    have hfactor := isSpheroidalFactor_iff.2 ⟨hg, hode⟩
    refine ⟨f, (Real.isSpheroidalSolution_iff_isSpheroidalFactor hg hreal).2 hfactor, ?_, ?_⟩
    · by_contra! hzero
      have hgz (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : (g t).re = 0 := by
        have hH : 0 < H t := Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
        exact (mul_eq_zero.1 (hzero t ht)).resolve_left hH.ne'
      by_cases hpar : frobeniusSolutionRealDeriv m γ2 lam 0 = 0
      · have := hgz 0 (by norm_num)
        simp [ofReal_zero, (hdata₀ hpar).1] at this
      · have hder := hasDerivAt_re_comp_ofReal hg 0
        have hgz' : (fun t : ℝ => (g t).re) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
          filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
            with t ht
          exact hgz t ht
        have hh := (hder.congr_of_eventuallyEq hgz'.symm).unique (hasDerivAt_const _ (0 : ℝ))
        simp [ofReal_zero, (hdata₁ hpar).2] at hh
    · have hH : Continuous H := (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
      have hf : Continuous f := hH.mul
        (Complex.continuous_re.comp (hg.continuous.comp Complex.continuous_ofReal))
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
        hf.continuousOn
      exact ⟨C, fun t ht => by simpa only [Real.norm_eq_abs] using hC t (Ioo_subset_Icc_self ht)⟩

end DLMF.Spheroidal
