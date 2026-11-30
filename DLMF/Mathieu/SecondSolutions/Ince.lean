/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Mathieu.FourierSeries
import DLMF.Mathieu.Properties.Floquet
import DLMF.Mathieu.Properties.FloquetExponents
import DLMFMathlib.Analysis.Fourier.EntirePeriodic
import DLMF.Mathieu.Basic.Properties
import DLMF.Mathieu.Basic.FundamentalSolutions

/-!
# Noncoexistence and second Mathieu solutions

Ince's theorem excludes coexistence of independent periodic Mathieu solutions for
nonzero complex `q`. The second solutions use the DLMF §28.5 normalization.

## Main results

* `mathieu_ince`.
* `not_mathieuWI_mathieuWII_two_pi_periodic`.
* `mathieuFe_eq`.
* `mathieuGe_eq`.
-/

public noncomputable section

open Complex Set Filter ComplexConjugate
open scoped Topology Real

namespace DLMF.Mathieu

/-- The Wronskian of two solutions of the same Mathieu equation is constant. -/
theorem IsMathieuSolution.wronskian_eq {a q : ℂ} {u v : ℂ → ℂ} (hu : IsMathieuSolution a q u)
    (hv : IsMathieuSolution a q v) (z w : ℂ) :
    u z * deriv v z - deriv u z * v z = u w * deriv v w - deriv u w * v w := by
  have hW : ∀ z, HasDerivAt (fun z => u z * deriv v z - deriv u z * v z) 0 z := by
    intro z
    have := ((hu.differentiable z).hasDerivAt.mul (hv.hasDerivAt_deriv z)).sub
      ((hu.hasDerivAt_deriv z).mul (hv.differentiable z).hasDerivAt)
    convert this using 1; ring
  exact is_const_of_deriv_eq_zero (fun z => (hW z).differentiableAt) (fun z => (hW z).deriv) z w

/-! ### Ince's theorem: no coexistence of periodic solutions -/

/-- A two-step recurrence `(e_m) x_{m+2} = q (x_m + x_{m+4})` with `q ≠ 0` propagates two
consecutive zeros `x_r = x_{r+2} = 0` upwards. -/
private lemma eq_zero_of_two_step_rec {q : ℂ} (hq : q ≠ 0) {e x : ℕ → ℂ}
    (hrec : ∀ m, e m * x (m + 2) = q * (x m + x (m + 4))) {r : ℕ} (h0 : x r = 0)
    (h2 : x (r + 2) = 0) : ∀ j, x (r + 2 * j) = 0 := by
  have key : ∀ j, x (r + 2 * j) = 0 ∧ x (r + 2 * j + 2) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨h0, h2⟩
    | succ j ih =>
      refine ⟨by rw [show r + 2 * (j + 1) = r + 2 * j + 2 by ring]; exact ih.2, ?_⟩
      have := hrec (r + 2 * j)
      rw [ih.1, ih.2, show r + 2 * j + 4 = r + 2 * (j + 1) + 2 by ring] at this
      simpa [hq] using this.symm
  exact fun j => (key j).1

/-- The Casoratian `x_m y_{m+2} - x_{m+2} y_m` of two solutions of the recurrence
`e_m x_{m+2} = q (x_m + x_{m+4})` is invariant under `m ↦ m + 2`. -/
private lemma casoratian_add_two_of_two_step_rec {q : ℂ} (hq : q ≠ 0) {e x y : ℕ → ℂ}
    (hx : ∀ m, e m * x (m + 2) = q * (x m + x (m + 4)))
    (hy : ∀ m, e m * y (m + 2) = q * (y m + y (m + 4))) (m : ℕ) :
    x (m + 2) * y (m + 4) - x (m + 4) * y (m + 2) = x m * y (m + 2) - x (m + 2) * y m := by
  have h := hx m
  have h' := hy m
  apply mul_left_cancel₀ hq
  linear_combination y (m + 2) * h - x (m + 2) * h'

/-- If two sequences tend to `0` and solve the recurrence, their Casoratian vanishes. -/
private lemma casoratian_eq_zero_of_tendsto {q : ℂ} (hq : q ≠ 0) {e x y : ℕ → ℂ}
    (hx : ∀ m, e m * x (m + 2) = q * (x m + x (m + 4)))
    (hy : ∀ m, e m * y (m + 2) = q * (y m + y (m + 4)))
    (hx0 : Tendsto x atTop (𝓝 0)) (hy0 : Tendsto y atTop (𝓝 0)) (r : ℕ) :
    x r * y (r + 2) - x (r + 2) * y r = 0 := by
  set D : ℕ → ℂ := fun m => x m * y (m + 2) - x (m + 2) * y m
  have hD : ∀ j, D (r + 2 * j) = D r := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih]
      have := casoratian_add_two_of_two_step_rec hq hx hy (r + 2 * j)
      simp only [D]
      rw [show r + 2 * (j + 1) = r + 2 * j + 2 by ring,
        show r + 2 * j + 2 + 2 = r + 2 * j + 4 by ring]
      exact this
  have hlim : Tendsto D atTop (𝓝 0) := by
    have h2 : Tendsto (fun m => m + 2) atTop atTop := tendsto_add_atTop_nat 2
    have := (hx0.mul (hy0.comp h2)).sub ((hx0.comp h2).mul hy0)
    simpa using this
  have hlim' : Tendsto (fun j => D (r + 2 * j)) atTop (𝓝 0) :=
    hlim.comp (tendsto_atTop_mono (fun j => show id j ≤ r + 2 * j by simp only [id]; omega)
      tendsto_id)
  simp only [hD] at hlim'
  exact tendsto_nhds_unique tendsto_const_nhds hlim'

/-- Shift of a sum: if each term at `w` is `s` times the term at `z`, so is the sum. -/
private lemma eq_mul_of_hasSum_term_eq_mul {F : ℂ → ℂ} {t : ℕ → ℂ → ℂ}
    (h : ∀ z, HasSum (fun m => t m z) (F z))
    {s z w : ℂ} (ht : ∀ m, t m w = s * t m z) : F w = s * F z := by
  have h2 := (h z).mul_left s
  rw [← funext ht] at h2
  exact (h w).unique h2

/-- **No coexistence** (Ince): for `q ≠ 0` the basic solutions `w_I`, `w_II` are not both
`2π`-periodic. -/
theorem not_mathieuWI_mathieuWII_two_pi_periodic {a q : ℂ} (hq : q ≠ 0)
    (hI : ∀ z, mathieuWI a q (z + 2 * π) = mathieuWI a q z)
    (hII : ∀ z, mathieuWII a q (z + 2 * π) = mathieuWII a q z) : False := by
  obtain ⟨h1, h10, h11⟩ := mathieuWI_spec a q
  obtain ⟨h2, h20, h21⟩ := mathieuWII_spec a q
  have hpi := mathieuWI_pi_eq_deriv_mathieuWII_pi a q
  set f := mathieuWI a q with hf
  set g := mathieuWII a q with hg
  let α : ℤ → ℂ := fun k => ∫ x in (0 : ℝ)..2 * π, f x * Complex.cos (k * x)
  let β : ℤ → ℂ := fun k => ∫ x in (0 : ℝ)..2 * π, g x * Complex.sin (k * x)
  have hα : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * α k = q * (α (k - 2) + α (k + 2)) :=
    fun k => integral_mul_cos_rec h1 hI k
  have hβ : ∀ k : ℤ, (a - (k : ℂ) ^ 2) * β k = q * (β (k - 2) + β (k + 2)) :=
    fun k => integral_mul_sin_rec h2 hII k
  have hαneg : ∀ k : ℤ, α (-k) = α k := by
    intro k; simp only [α]; push_cast; simp [neg_mul, Complex.cos_neg]
  have hβneg : ∀ k : ℤ, β (-k) = -β k := by
    intro k; simp only [β]; push_cast
    simp [neg_mul, Complex.sin_neg, intervalIntegral.integral_neg]
  have hβ0 : β 0 = 0 := by simp [β]
  let x : ℕ → ℂ := fun m => α m
  let y : ℕ → ℂ := fun m => β m
  let e : ℕ → ℂ := fun m => a - ((((m + 2 : ℕ) : ℤ) : ℂ)) ^ 2
  have hrw1 : ∀ m : ℕ, ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := fun m => by push_cast; ring
  have hrw2 : ∀ m : ℕ, ((m + 2 : ℕ) : ℤ) + 2 = ((m + 4 : ℕ) : ℤ) := fun m => by push_cast; ring
  have hx : ∀ m, e m * x (m + 2) = q * (x m + x (m + 4)) := by
    intro m; have := hα ((m + 2 : ℕ) : ℤ); rw [hrw1, hrw2] at this; exact this
  have hy : ∀ m, e m * y (m + 2) = q * (y m + y (m + 4)) := by
    intro m; have := hβ ((m + 2 : ℕ) : ℤ); rw [hrw1, hrw2] at this; exact this
  have hxe : ∀ m : ℕ, (∫ t in (0 : ℝ)..2 * π, f t * Complex.cos ((m : ℂ) * t)) = x m := by
    intro m; simp [x, α]
  have hye : ∀ m : ℕ, (∫ t in (0 : ℝ)..2 * π, g t * Complex.sin ((m : ℂ) * t)) = y m := by
    intro m; simp [y, β]
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have := (summable_cos_coeff_of_differentiable_periodic_even h1.differentiable hI
        (mathieuWI_neg a q)).tendsto_atTop_zero
    simp only [hxe] at this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr this
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have := (summable_sin_coeff_of_differentiable_periodic_odd h2.differentiable hII
        (mathieuWII_neg a q)).tendsto_atTop_zero
    simp only [hye] at this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr this
  -- low indices
  have hk0 : a * x 0 = q * (2 * x 2) := by
    have := hα 0
    have e2 : α (0 - 2) = α 2 := by rw [show (0 : ℤ) - 2 = -2 by norm_num, hαneg]
    rw [e2] at this
    simp only [x]; push_cast at this ⊢; linear_combination this
  have hk1x : q * x 3 = (a - 1) * x 1 - q * x 1 := by
    have := hα 1
    have e2 : α (1 - 2) = α 1 := by rw [show (1 : ℤ) - 2 = -1 by norm_num, hαneg]
    rw [e2] at this
    simp only [x]; push_cast at this ⊢; linear_combination -this
  have hk1y : q * y 3 = (a - 1) * y 1 + q * y 1 := by
    have := hβ 1
    have e2 : β (1 - 2) = -β 1 := by rw [show (1 : ℤ) - 2 = -1 by norm_num, hβneg]
    rw [e2] at this
    simp only [y]; push_cast at this ⊢; linear_combination -this
  have hy0' : y 0 = 0 := by simpa [y] using hβ0
  have hD0 : x 0 * y 2 = 0 := by
    have := casoratian_eq_zero_of_tendsto hq hx hy hx0 hy0 0
    rw [hy0'] at this; simpa using this
  have hD1 : x 1 * y 1 = 0 := by
    have := casoratian_eq_zero_of_tendsto hq hx hy hx0 hy0 1
    have h2q : (2 * q) * (x 1 * y 1) = 0 := by
      linear_combination q * this - x 1 * hk1y + y 1 * hk1x
    exact (mul_eq_zero.mp h2q).resolve_left (mul_ne_zero two_ne_zero hq)
  -- vanishing of the even / odd coefficients
  have evx : x 0 = 0 → ∀ j, x (2 * j) = 0 := by
    intro h j
    have h2 : x 2 = 0 := by
      rw [h, mul_zero] at hk0
      exact ((mul_eq_zero.mp hk0.symm).resolve_left hq |> mul_eq_zero.mp).resolve_left two_ne_zero
    simpa using eq_zero_of_two_step_rec hq hx h h2 j
  have evy : y 2 = 0 → ∀ j, y (2 * j) = 0 := by
    intro h j; simpa using eq_zero_of_two_step_rec hq hy hy0' h j
  have odx : x 1 = 0 → ∀ j, x (2 * j + 1) = 0 := by
    intro h j
    have h3 : x 3 = 0 := by
      rw [h] at hk1x; simpa [hq] using hk1x
    simpa [add_comm] using eq_zero_of_two_step_rec hq hx (r := 1) h h3 j
  have ody : y 1 = 0 → ∀ j, y (2 * j + 1) = 0 := by
    intro h j
    have h3 : y 3 = 0 := by
      rw [h] at hk1y; simpa [hq] using hk1y
    simpa [add_comm] using eq_zero_of_two_step_rec hq hy (r := 1) h h3 j
  -- the Fourier series
  have sf : ∀ z, HasSum (fun m : ℕ => (if m = 0 then 1 / (2 * π) else 1 / π : ℂ) * x m *
      Complex.cos (m * z)) (f z) := by
    intro z; have := hasSum_cos_of_differentiable_periodic_even h1.differentiable hI
        (mathieuWI_neg a q) z
    simpa only [hxe] using this
  have sg : ∀ z, HasSum (fun m : ℕ => (1 / π : ℂ) * y m * Complex.sin (m * z)) (g z) := by
    intro z; have := hasSum_sin_of_differentiable_periodic_odd h2.differentiable hII
        (mathieuWII_neg a q) z
    simpa only [hye] using this
  have sg' := hasSum_mul_sin_coeff_deriv_zero h2.differentiable hII (mathieuWII_neg a q)
  simp only [hye] at sg'
  rcases mul_eq_zero.mp hD0 with hA | hA <;> rcases mul_eq_zero.mp hD1 with hB | hB
  · -- all `x` vanish
    have hz : ∀ m, x m = 0 := fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · exact evx hA j
      · exact odx hB j
    have h0 := sf 0
    simp only [hz, mul_zero, zero_mul] at h0
    have := h0.unique hasSum_zero
    rw [h10] at this; exact one_ne_zero this
  · -- even `x`, odd `y` vanish
    have hfpi : f π = -1 * f 0 := eq_mul_of_hasSum_term_eq_mul sf (fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · simp [evx hA j]
      · rw [show ((2 * j + 1 : ℕ) : ℂ) * π = ((2 * j + 1 : ℕ) : ℂ) * (0 + π) by ring,
          cos_odd_mul_add_pi]; simp)
    have hgp : ∀ z, g (z + π) = 1 * g z := fun z => eq_mul_of_hasSum_term_eq_mul sg (fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · rw [sin_even_mul_add_pi]; ring
      · simp [ody hB j])
    have hd : deriv g π = deriv g 0 := by
      have := deriv_comp_add_const (f := g) (a := (π : ℂ)) (x := 0)
      simp only [hgp, one_mul, zero_add] at this
      exact this.symm
    rw [h10, hpi, hd, h21] at hfpi; norm_num at hfpi
  · -- odd `x`, even `y` vanish
    have hfpi : f π = 1 * f 0 := eq_mul_of_hasSum_term_eq_mul sf (fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · rw [show ((2 * j : ℕ) : ℂ) * π = ((2 * j : ℕ) : ℂ) * (0 + π) by ring,
          cos_even_mul_add_pi]; ring
      · simp [odx hB j])
    have hgp : ∀ z, g (z + π) = -1 * g z := fun z => eq_mul_of_hasSum_term_eq_mul sg (fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · simp [evy hA j]
      · rw [sin_odd_mul_add_pi]; ring)
    have hd : deriv g π = -deriv g 0 := by
      have := deriv_comp_add_const (f := g) (a := (π : ℂ)) (x := 0)
      simp only [hgp, zero_add] at this
      rw [← this]
      simp
    rw [h10, hpi, hd, h21] at hfpi; norm_num at hfpi
  · -- all `y` vanish
    have hz : ∀ m, y m = 0 := fun m => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · exact evy hA j
      · exact ody hB j
    have h0 := sg'
    simp only [hz, mul_zero] at h0
    have := h0.unique hasSum_zero
    rw [h21] at this; exact one_ne_zero this

/-- Two solutions with vanishing Wronskian at `0`, the first nontrivial, are proportional. -/
theorem exists_eq_const_mul_of_wronskian_eq_zero {a q : ℂ} {w v : ℂ → ℂ}
    (hw : IsMathieuSolution a q w)
    (hw0 : w ≠ 0) (hv : IsMathieuSolution a q v)
    (hW : w 0 * deriv v 0 - deriv w 0 * v 0 = 0) : ∃ c : ℂ, v = fun z => c * w z := by
  have hwc := congrFun hw.eq_combination
  have hvc := congrFun hv.eq_combination
  set w0 := w 0
  set w1 := deriv w 0
  set v0 := v 0
  set v1 := deriv v 0
  by_cases h0 : w0 = 0
  · have h1 : w1 ≠ 0 := by
      rintro h1
      exact hw0 (funext fun z => by rw [hwc z, h0, h1]; simp)
    have hv0 : v0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hW
      exact (mul_eq_zero.mp hW).resolve_left h1
    refine ⟨v1 / w1, funext fun z => ?_⟩
    rw [hvc z, hwc z, h0, hv0]
    field_simp
    ring
  · refine ⟨v0 / w0, funext fun z => ?_⟩
    rw [hvc z, hwc z]
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination (mathieuWII a q z) * hW

/-- Two solutions with nonvanishing Wronskian `W` at `0` span the solutions:
`u = ((u(0) v'(0) - u'(0) v(0)) w + (w(0) u'(0) - w'(0) u(0)) v) / W`. -/
theorem eq_lincomb_of_wronskian_ne_zero {a q : ℂ} {w v u : ℂ → ℂ} (hw : IsMathieuSolution a q w)
    (hv : IsMathieuSolution a q v) (hW : w 0 * deriv v 0 - deriv w 0 * v 0 ≠ 0)
    (hu : IsMathieuSolution a q u) :
    u = fun z => (u 0 * deriv v 0 - deriv u 0 * v 0) / (w 0 * deriv v 0 - deriv w 0 * v 0) *
      w z + (w 0 * deriv u 0 - deriv w 0 * u 0) / (w 0 * deriv v 0 - deriv w 0 * v 0) * v z := by
  set W := w 0 * deriv v 0 - deriv w 0 * v 0
  set α := (u 0 * deriv v 0 - deriv u 0 * v 0) / W
  set β := (w 0 * deriv u 0 - deriv w 0 * u 0) / W
  have hc := (hw.const_mul α).add (hv.const_mul β)
  have hd : deriv (fun z => α * w z + β * v z) 0 = α * deriv w 0 + β * deriv v 0 :=
    (((hw.differentiable 0).hasDerivAt.const_mul α).add
      ((hv.differentiable 0).hasDerivAt.const_mul β)).deriv
  refine hu.eq_of_initial hc (z₀ := 0) ?_ ?_
  · simp only [α, β]; field_simp; ring
  · rw [hd]; simp only [α, β]; field_simp; ring

/-- **Theorem of Ince** (DLMF §28.5(i)): for `q ≠ 0`, if a nontrivial solution has period `π` or
`2π`, any solution with period `2π` (in particular with period `π`) is a multiple of it. -/
@[dlmf 28.5.i]
theorem mathieu_ince {a q : ℂ} (hq : q ≠ 0) {w v : ℂ → ℂ} (hw : IsMathieuSolution a q w)
    (hw0 : w ≠ 0) (hwp : ∀ z, w (z + 2 * π) = w z) (hv : IsMathieuSolution a q v)
    (hvp : ∀ z, v (z + 2 * π) = v z) : ∃ c : ℂ, v = fun z => c * w z := by
  set W := w 0 * deriv v 0 - deriv w 0 * v 0
  by_cases hW : W = 0
  · exact exists_eq_const_mul_of_wronskian_eq_zero hw hw0 hv hW
  · exfalso
    have hI := eq_lincomb_of_wronskian_ne_zero hw hv hW (isMathieuSolution_mathieuWI a q)
    have hII := eq_lincomb_of_wronskian_ne_zero hw hv hW (isMathieuSolution_mathieuWII a q)
    refine not_mathieuWI_mathieuWII_two_pi_periodic hq (a := a) (fun z => ?_) (fun z => ?_)
    · rw [hI]; simp only [hwp, hvp]
    · rw [hII]; simp only [hwp, hvp]

/-- **DLMF 28.5.1**: `fe_n(z, q) = C_n(q)(z ce_n(z, q) + f_n(z, q))` whenever `C_n(q) ≠ 0`
(which holds for `q ≠ 0`, `mathieuFeC_ne_zero`, and for `(n, q) = (0, 0)`). -/
@[dlmf 28.5.E1]
theorem mathieuFe_eq {n : ℕ} {q : ℝ} (hC : mathieuFeC n q ≠ 0) (z : ℂ) :
    mathieuFe n z q = mathieuFeC n q * (z * mathieuCe n z q + mathieuFeF n z q) := by
  rw [mathieuFeF]; field_simp; ring

/-- **DLMF 28.5.2**: `ge_n(z, q) = S_n(q)(z se_n(z, q) + g_n(z, q))` whenever `S_n(q) ≠ 0`. -/
@[dlmf 28.5.E2]
theorem mathieuGe_eq {n : ℕ} {q : ℝ} (hS : mathieuGeS n q ≠ 0) (z : ℂ) :
    mathieuGe n z q = mathieuGeS n q * (z * mathieuSe n z q + mathieuGeG n z q) := by
  rw [mathieuGeG]; field_simp; ring

/-! ### Helpers -/

end DLMF.Mathieu
