/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Modified.Basic.IntegralKernels
import DLMF.Mathieu.Modified.CrossConnection.RadialAndMonodromy
import DLMF.Mathieu.Modified.Equation
import DLMF.Mathieu.Modified.Wronskians
import DLMF.Mathieu.Modified.RadialSeries.IntegerCrossProducts
import DLMF.Mathieu.Basic.FundamentalSolutions
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The limit `z → 0+` in derivative form (DLMF §28.28(iv))

DLMF 28.28.38 is the limit `z → 0+` of 28.28.37 after division by `z`: both sides of 28.28.37
vanish at `z = 0`. On the right, `Ds_1(n, m, 0) = 0` and `Ds_1'(n, m, 0) = Ds_2(n, m, 0)`,
because `Ms^{(1)}_k(0, h) = 0` makes `Ms^{(3)}_k(0) = i Ms^{(2)}_k(0) = -Ms^{(4)}_k(0)` and so
`Ds_0(n, m, 0) = 0`. On the left, `se_m(t) = sin t · S(t)` with `S` continuous and
`S(0) = se'_m(0)`, and the integral splits into a constant and a term of order `sinh z`.

## Main results

* `exists_continuous_div_sin`: removable singularity of `f / sin` for pseudoperiodic `f` with
  `f(0) = 0`.
* `hasDerivAt_radialMathieuDs1_zero`: `Ds_1'(n, m, 0) = Ds_2(n, m, 0)`.
* `mul_deriv_eq_of_cosh_integral`: the limit `z → 0+` in derivative form.
* `mathieuAlphaHatS_eq_of_integral`: DLMF 28.28.38 from 28.28.37.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Mathieu

/-- Removable singularity of `f / sin` at a zero of `sin` where `f` vanishes. -/
theorem tendsto_div_sin_of_eq_zero {f : ℝ → ℂ} {f' : ℂ} {a : ℝ} (hf : HasDerivAt f f' a)
    (h0 : f a = 0) (hs : Real.sin a = 0) :
    Tendsto (fun t => f t / (Real.sin t : ℂ)) (𝓝[≠] a) (𝓝 (f' / (Real.cos a : ℂ))) := by
  have hc : Real.cos a ≠ 0 := by
    intro hc
    have := Real.sin_sq_add_cos_sq a
    rw [hs, hc] at this
    norm_num at this
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf
  have h2 := tendsto_ofReal_iff.2 (hasDerivAt_iff_tendsto_slope.1 (Real.hasDerivAt_sin a))
  refine (h1.div h2 (by exact_mod_cast hc)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ a)
  have ht' : (t : ℂ) - a ≠ 0 := by exact_mod_cast sub_ne_zero.2 ht
  simp only [Pi.div_apply, slope, vsub_eq_sub, h0, hs, sub_zero, Complex.real_smul, smul_eq_mul]
  push_cast
  field_simp

/-- A differentiable `f` with `f(z + π) = c f(z)` (`c ≠ 0`) and `f(0) = 0` vanishes at the
zeros of `sin`. -/
theorem eq_zero_of_sin_eq_zero {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hp : ∀ z, f (z + π) = c * f z) (h0 : f 0 = 0) {t : ℝ} (ht : Real.sin t = 0) :
    f t = 0 := by
  have key : ∀ k : ℤ, f ((k : ℂ) * π) = 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ k ih =>
      push_cast at ih ⊢
      rw [add_mul, one_mul, hp, ih, mul_zero]
    | pred k ih =>
      push_cast at ih ⊢
      have := hp ((-(k : ℂ) - 1) * π)
      rw [show (-(k : ℂ) - 1) * π + π = -k * π by ring, ih] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hc
  obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 ht
  simpa using key k

/-- **Removable singularity of `f / sin`**: for an entire `f` with `f(z + π) = c f(z)`
(`c ≠ 0`) and `f(0) = 0`, there is a continuous `S` on `ℝ` with `sin t · S(t) = f(t)`,
`S(0) = f'(0)` and `S(t + π) = -c S(t)`. -/
theorem exists_continuous_div_sin {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : c ≠ 0)
    (hp : ∀ z, f (z + π) = c * f z) (h0 : f 0 = 0) :
    ∃ S : ℝ → ℂ, Continuous S ∧ (∀ t : ℝ, (Real.sin t : ℂ) * S t = f t) ∧
      S 0 = deriv f 0 ∧ ∀ t : ℝ, S (t + π) = -c * S t := by
  classical
  set S : ℝ → ℂ := fun t => if Real.sin t = 0 then deriv f t / (Real.cos t : ℂ)
    else f t / (Real.sin t : ℂ) with hS
  have hcos : ∀ t, Real.sin t = 0 → Real.cos t ≠ 0 := fun t hs hc' => by
    have := Real.sin_sq_add_cos_sq t
    rw [hs, hc'] at this
    norm_num at this
  refine ⟨S, continuous_iff_continuousAt.2 fun t => ?_, fun t => ?_, ?_, fun t => ?_⟩
  · by_cases hs : Real.sin t = 0
    · rw [← continuousWithinAt_compl_self]
      have hev : ∀ᶠ s in 𝓝[≠] t, Real.sin s ≠ 0 :=
        (Real.hasDerivAt_sin t).eventually_ne (hcos t hs)
      have hlim := tendsto_div_sin_of_eq_zero ((hf t).hasDerivAt.comp_ofReal)
        (eq_zero_of_sin_eq_zero hc hp h0 hs) hs
      have hSt : S t = deriv f t / (Real.cos t : ℂ) := by simp [hS, hs]
      rw [ContinuousWithinAt, hSt]
      refine hlim.congr' ?_
      filter_upwards [hev] with s hs'
      simp [hS, hs']
    · have hev : ∀ᶠ s in 𝓝 t, Real.sin s ≠ 0 :=
        Real.continuous_sin.continuousAt.eventually_ne hs
      have hcont : ContinuousAt (fun s : ℝ => f s / (Real.sin s : ℂ)) t :=
        ((hf t).continuousAt.comp Complex.continuous_ofReal.continuousAt).div
          (Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt (by exact_mod_cast hs)
      refine hcont.congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hev] with s hs'
      simp [hS, hs']
  · by_cases hs : Real.sin t = 0
    · simp [hS, hs, eq_zero_of_sin_eq_zero hc hp h0 hs]
    · have hs' : (Real.sin t : ℂ) ≠ 0 := by exact_mod_cast hs
      simp only [hS, hs, ↓reduceIte]
      field_simp
  · simp [hS]
  · have hsin : Real.sin (t + π) = -Real.sin t := Real.sin_add_pi t
    have hcos' : Real.cos (t + π) = -Real.cos t := Real.cos_add_pi t
    by_cases hs : Real.sin t = 0
    · have hs2 : Real.sin (t + π) = 0 := by rw [hsin, hs, neg_zero]
      simp only [hS, hs, hs2, ↓reduceIte, hcos']
      push_cast
      have e : (fun x => f (x + π)) = fun x => c * f x := funext hp
      have hd := congrArg (fun F => deriv F (t : ℂ)) e
      rw [deriv_comp_add_const f (π : ℂ) (t : ℂ), deriv_const_mul _ (hf _)] at hd
      rw [hd]
      field_simp
    · have hs2 : Real.sin (t + π) ≠ 0 := by rw [hsin]; exact neg_ne_zero.2 hs
      simp only [hS, hs, hs2, ↓reduceIte]
      rw [hsin]
      push_cast
      rw [hp]
      field_simp

/-- `Ms^{(j)}_n(·, h)` solves the modified Mathieu equation with `a = λ_{-n}(h²)`. -/
theorem radialMathieuMs_isModMathieuSolution {j : ℕ} (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (n : ℕ)
    {h : ℝ} (hh : h ≠ 0) :
    IsModMathieuSolution (mathieuLambda (-(n : ℂ)) ((h : ℂ) ^ 2)) ((h : ℂ) ^ 2)
      (fun z => radialMathieuMs j n z h) := by
  have hs := isModMathieuSolution_modMathieuM j hj₁ hj₄ (modMathieuAdmissible_ofReal (-n) h)
    (by exact_mod_cast hh)
  simp only [Complex.ofReal_neg, Complex.ofReal_natCast] at hs
  have e : deriv (fun z => radialMathieuMs j n z h) =
      fun z => (-1 : ℂ) ^ n * deriv (fun z => modMathieuM j (-(n : ℂ)) z h) z :=
    funext fun z => deriv_const_mul _ (hs.differentiable z)
  refine ⟨(differentiable_const _).mul hs.differentiable, fun z => ?_⟩
  rw [e]
  have := (hs.hasDerivAt_deriv z).const_mul ((-1 : ℂ) ^ n)
  simp only [radialMathieuMs_def]
  convert this using 1
  ring

/-- `Ms^{(1)}_n(0, h) = 0` (`n ≥ 1`, `h > 0`). -/
theorem radialMathieuMs_one_zero {n : ℕ} (hn : n ≠ 0) {h : ℝ} (hh : 0 < h) :
    radialMathieuMs 1 n 0 h = 0 := by
  rw [radialMathieuMs_one_eq' hn hh]
  have h0 : ∀ (k : ℕ) (q : ℝ), mathieuSe k 0 q = 0 := fun k q => by
    simp [mathieuSe, (mathieuWII_spec _ _).2.1]
  simp [modMathieuSe_def, h0, hn]

/-- `Ds_0(n, m, 0) = 0` (`n, m ≥ 1`, `h > 0`). -/
theorem radialMathieuDs0_zero {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {h : ℝ} (hh : 0 < h) :
    radialMathieuDs0 n m 0 h = 0 := by
  have h34 : ∀ k : ℕ, k ≠ 0 → radialMathieuMs 3 k 0 h = I * radialMathieuMs 2 k 0 h ∧
      radialMathieuMs 4 k 0 h = -(I * radialMathieuMs 2 k 0 h) := fun k hk => by
    have hadm : ModMathieuAdmissible (-(k : ℂ)) (h : ℂ) := by
      simpa using modMathieuAdmissible_ofReal (-k) h
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have h1 := radialMathieuMs_one_zero hk hh
    simp only [radialMathieuMs_def] at h1 ⊢
    rw [modMathieuM_three hadm hh', modMathieuM_four hadm hh']
    constructor <;> linear_combination h1
  obtain ⟨a3, a4⟩ := h34 n hn
  obtain ⟨b3, b4⟩ := h34 m hm
  rw [radialMathieuDs0_def, a3, a4, b3, b4]
  ring

/-- `Ds_1(n, m, ·)` has derivative `Ds_2(n, m, 0)` at `0` (`n, m ≥ 1`, `h > 0`): the term
`(λ - 2h² cosh 2z) Ds_0` of `Ds_1' = Ds_2 + (λ - 2h² cosh 2z) Ds_0` vanishes at `0`. -/
theorem hasDerivAt_radialMathieuDs1_zero {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {h : ℝ}
    (hh : 0 < h) :
    HasDerivAt (fun z => radialMathieuDs1 n m z h) (radialMathieuDs2 n m 0 h) 0 := by
  have sA3 := radialMathieuMs_isModMathieuSolution (j := 3) (by norm_num) (by norm_num) n hh.ne'
  have sA4 := radialMathieuMs_isModMathieuSolution (j := 4) (by norm_num) (by norm_num) n hh.ne'
  have sB3 := radialMathieuMs_isModMathieuSolution (j := 3) (by norm_num) (by norm_num) m hh.ne'
  have sB4 := radialMathieuMs_isModMathieuSolution (j := 4) (by norm_num) (by norm_num) m hh.ne'
  have hD := ((sA3.hasDerivAt_deriv 0).mul (sB4.differentiable 0).hasDerivAt).sub
    ((sA4.hasDerivAt_deriv 0).mul (sB3.differentiable 0).hasDerivAt)
  have h0 := radialMathieuDs0_zero hn hm hh
  rw [radialMathieuDs0_def] at h0
  refine hD.congr_deriv ?_
  rw [radialMathieuDs2_def]
  linear_combination (mathieuLambda (-(n : ℂ)) ((h : ℂ) ^ 2) -
    2 * (h : ℂ) ^ 2 * Complex.cosh (2 * 0)) * h0

/-- The difference quotient of a complex-differentiable function along the positive reals. -/
theorem tendsto_sub_div_ofReal_of_hasDerivAt {f : ℂ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun x : ℝ => (f x - f 0) / (x : ℂ)) (𝓝[>] 0) (𝓝 f') := by
  have hf' : HasDerivAt (fun x : ℝ => f x) f' 0 := by
    have := hf.comp_ofReal (z := 0)
    simpa using this
  refine ((hasDerivAt_iff_tendsto_slope.1 hf').mono_left
    (nhdsWithin_mono _ (by
      intro x hx
      simp only [mem_compl_iff, mem_singleton_iff]
      exact ne_of_gt hx))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [slope, vsub_eq_sub, sub_zero, Complex.real_smul, Complex.ofReal_zero]
  push_cast
  rw [div_eq_inv_mul]

/-- **Derivative form of the limit `z → 0+`** in DLMF §28.28(iv): if
`cosh x / π² ∫₀^{2π} sin² t G(t) / (sinh² x + sin² t) dt = C D(x)` for `x > 0`, with `G`
continuous, `sinh x ∫₀^{2π} G(t) / (sinh² x + sin² t) dt → 2π G(0)` and `D` differentiable at
`0`, then `C D'(0) = -(2/π) G(0)`. -/
theorem mul_deriv_eq_of_cosh_integral {G : ℝ → ℂ} (hG : Continuous G)
    (hK : Tendsto (fun x : ℝ => Complex.sinh x * ∫ t in (0 : ℝ)..2 * π,
      G t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2)) (𝓝[>] 0) (𝓝 (2 * π * G 0)))
    {D : ℂ → ℂ} {D' C : ℂ} (hD : HasDerivAt D D' 0)
    (hid : ∀ x : ℝ, 0 < x → Complex.cosh x / π ^ 2 *
      ∫ t in (0 : ℝ)..2 * π, Complex.sin t ^ 2 * G t / sinhSqAddSinSq x t = C * D x) :
    C * D' = -(2 / π * G 0) := by
  set I0 := ∫ t in (0 : ℝ)..2 * π, G t
  set K : ℝ → ℂ := fun x => Complex.sinh x *
    ∫ t in (0 : ℝ)..2 * π, G t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2) with hKdef
  have hden : ∀ x : ℝ, 0 < x → ∀ t : ℝ, Complex.sinh x ^ 2 + Complex.sin t ^ 2 ≠ 0 := by
    intro x hx t
    rw [← Complex.ofReal_sinh, ← Complex.ofReal_sin]
    norm_cast
    have := Real.sinh_pos_iff.2 hx
    positivity
  have hsplit : ∀ x : ℝ, 0 < x → Complex.cosh x / π ^ 2 *
      ∫ t in (0 : ℝ)..2 * π, Complex.sin t ^ 2 * G t / sinhSqAddSinSq x t =
      Complex.cosh x / π ^ 2 * (I0 - Complex.sinh x * K x) := by
    intro x hx
    have hc : Continuous fun t : ℝ => G t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2) :=
      hG.div (by fun_prop) (hden x hx)
    have e : ∀ t : ℝ, Complex.sin t ^ 2 * G t / sinhSqAddSinSq x t =
        G t - Complex.sinh x ^ 2 * (G t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2)) := by
      intro t
      have := hden x hx t
      simp only [sinhSqAddSinSq]
      field_simp
      ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _)
      ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hKdef]
    ring
  have hx0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcosh : Tendsto (fun x : ℝ => Complex.cosh x) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_cosh.tendsto 0).comp hx0
  have hsinh : Tendsto (fun x : ℝ => Complex.sinh x) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_sinh.tendsto 0).comp hx0
  have hD0 : Tendsto (fun x : ℝ => D x) (𝓝[>] 0) (𝓝 (D 0)) :=
    hD.continuousAt.tendsto.comp hx0
  have hI0 : I0 / π ^ 2 = C * D 0 := by
    have h1 : Tendsto (fun x : ℝ => Complex.cosh x / π ^ 2 * (I0 - Complex.sinh x * K x))
        (𝓝[>] 0) (𝓝 (1 / π ^ 2 * (I0 - 0 * (2 * π * G 0)))) :=
      (hcosh.div_const _).mul (tendsto_const_nhds.sub (hsinh.mul hK))
    rw [show 1 / (π : ℂ) ^ 2 * (I0 - 0 * (2 * π * G 0)) = I0 / π ^ 2 by ring] at h1
    refine tendsto_nhds_unique h1 ((hD0.const_mul C).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [← hid x hx, hsplit x hx]
  have hs1 := tendsto_sub_div_ofReal_of_hasDerivAt (Complex.hasDerivAt_sinh 0)
  have hc1 := tendsto_sub_div_ofReal_of_hasDerivAt (Complex.hasDerivAt_cosh 0)
  have hD1 := (tendsto_sub_div_ofReal_of_hasDerivAt hD).const_mul C
  simp only [Complex.sinh_zero, Complex.cosh_zero, sub_zero] at hs1 hc1
  have h2 : Tendsto (fun x : ℝ => (I0 * ((Complex.cosh x - 1) / x) -
      Complex.cosh x * (Complex.sinh x / x) * K x) / π ^ 2) (𝓝[>] 0)
      (𝓝 ((I0 * 0 - 1 * 1 * (2 * π * G 0)) / π ^ 2)) :=
    (((hc1.const_mul I0).sub ((hcosh.mul hs1).mul hK)).div_const _)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hv : (I0 * 0 - 1 * 1 * (2 * π * G 0)) / π ^ 2 = -(2 / π * G 0) := by
    field_simp
    ring
  rw [← hv]
  refine tendsto_nhds_unique hD1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have e1 := hid x hx
  rw [hsplit x hx] at e1
  have hI0' := hI0
  field_simp at e1 hI0'
  field_simp
  linear_combination e1 - hI0'

/-- **DLMF 28.28.38** from **28.28.37** and the limit
`sinh x ∫₀^{2π} f(t) / (sinh² x + sin² t) dt → 2π f(0)` (`x → 0+`, continuous `π`-periodic `f`),
`m, n ≥ 1`, `m - n = 2p + 1`, `Ds_2(n, m, 0) ≠ 0`. Write `se_m(t) = sin t · S(t)` with `S`
continuous and `S(0) = se'_m(0)`; then the integral of 28.28.37 is that of the derivative form
`mul_deriv_eq_of_cosh_integral`, and `Ds_1'(0) = Ds_2(0)`. -/
theorem mathieuAlphaHatS_eq_of_integral {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {p : ℤ}
    (hp : (m : ℤ) - n = 2 * p + 1) {h : ℝ} (hh : 0 < h) (hD : radialMathieuDs2 n m 0 h ≠ 0)
    (hlim : ∀ f : ℝ → ℂ, Continuous f → (∀ t, f (t + π) = f t) →
      Tendsto (fun x : ℝ => Complex.sinh x * ∫ t in (0 : ℝ)..2 * π,
        f t / (Complex.sinh x ^ 2 + Complex.sin t ^ 2)) (𝓝[>] 0) (𝓝 (2 * π * f 0)))
    (hint : ∀ z : ℂ, 0 < z.re → Complex.cosh z / π ^ 2 * ∫ t in (0 : ℝ)..2 * π, Complex.sin t *
        deriv (fun x => mathieuSe n x (h ^ 2)) t * mathieuSe m t (h ^ 2) / sinhSqAddSinSq z t =
      (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatS n m h * radialMathieuDs1 n m z h) :
    mathieuAlphaHatS n m h = (-1 : ℂ) ^ p * (2 / (I * π)) *
      deriv (fun x => mathieuSe n x (h ^ 2)) 0 * deriv (fun x => mathieuSe m x (h ^ 2)) 0 /
        (h * radialMathieuDs2 n m 0 h) := by
  have sn := isMathieuSolution_mathieuSe n (h ^ 2)
  have sm := isMathieuSolution_mathieuSe m (h ^ 2)
  have hsgn : ∀ k : ℕ, ((-1 : ℂ) ^ k) ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
  obtain ⟨S, hSc, hSf, hS0, hSp⟩ := exists_continuous_div_sin sm.differentiable (hsgn m)
    (mathieuSe_add_pi hm (q := h ^ 2)) (by simp [mathieuSe, (mathieuWII_spec _ _).2.1])
  set dn := deriv (fun x => mathieuSe n x (h ^ 2))
  have hdnc : Continuous dn :=
    continuous_iff_continuousAt.2 fun z => (sn.hasDerivAt_deriv z).continuousAt
  have hdnp : ∀ z, dn (z + π) = (-1 : ℂ) ^ n * dn z := by
    intro z
    have e : (fun x => mathieuSe n (x + π) (h ^ 2)) =
        fun x => (-1 : ℂ) ^ n * mathieuSe n x (h ^ 2) :=
      funext fun x => mathieuSe_add_pi hn x (h ^ 2)
    have hd := congrArg (fun F => deriv F z) e
    rw [deriv_comp_add_const (fun x => mathieuSe n x (h ^ 2)) (π : ℂ) z,
      deriv_const_mul _ (sn.differentiable z)] at hd
    exact hd
  set G : ℝ → ℂ := fun t => dn t * S t with hG
  have hGc : Continuous G := (hdnc.comp Complex.continuous_ofReal).mul hSc
  have hodd : (-1 : ℂ) ^ n * (-1) ^ m = -1 := by
    rw [← pow_add, show n + m = 2 * ((n + m) / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hGp : ∀ t, G (t + π) = G t := by
    intro t
    simp only [hG, Complex.ofReal_add, hdnp, hSp]
    linear_combination (-(dn t * S t)) * hodd
  have key := mul_deriv_eq_of_cosh_integral hGc (hlim G hGc hGp)
    (hasDerivAt_radialMathieuDs1_zero hn hm hh)
    (C := (-1 : ℂ) ^ (p + 1) * I * h * mathieuAlphaHatS n m h)
    (fun x hx => by
      rw [← hint x (by simpa using hx)]
      congr 2
      funext t
      rw [← hSf t, ← Complex.ofReal_sin]
      simp only [hG]
      ring)
  have hG0 : G 0 = dn 0 * deriv (fun x => mathieuSe m x (h ^ 2)) 0 := by
    simp [hG, hS0]
  rw [hG0] at key
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  set P := (-1 : ℂ) ^ p
  set A := mathieuAlphaHatS n m h
  set D := radialMathieuDs2 n m 0 h
  have hP1 : (-1 : ℂ) ^ (p + 1) = -P := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hPP : P * P = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [hP1] at key
  have key' : P * I * h * A * D =
      2 / π * (dn 0 * deriv (fun x => mathieuSe m x (h ^ 2)) 0) := by
    linear_combination -key
  rw [show (2 : ℂ) / (I * π) = -(2 * I / π) by rw [div_mul_eq_div_div_swap, Complex.div_I]; ring,
    eq_div_iff (mul_ne_zero hh' hD)]
  linear_combination (-(P * I)) * key' + P * P * h * A * D * Complex.I_sq - A * h * D * hPP

end DLMF.Mathieu
