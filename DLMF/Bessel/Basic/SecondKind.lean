/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
import DLMF.Bessel.Basic.Equation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Bounds
import DLMFMathlib.Analysis.Complex.NonInteger
import DLMFMathlib.Analysis.Complex.ParameterContinuity
import DLMF.Bessel.Basic.RegularizedSeries
public import DLMF.Bessel.Basic.WeberAndHankel

/-!
# Modified Bessel functions and negative orders: basic properties

The functions `I_ν`, `K_ν` (`K_ν` defined in `DLMF.Bessel.Basic` with integer orders as limits
in the order; DLMF §§10.25–10.29): continuity in the order, recurrences, derivatives, the
modified Bessel equation at every order and the Wronskians, together with the negative-order
relations of `J_ν`, `Y_ν` and the Hankel functions (DLMF §10.4). Weber's function `Y_ν`, the
continuity of `J_ν` in the order and the Wronskians of `J_ν`, `Y_ν`, `H_ν^{(1,2)}` live in
`DLMF.Bessel.Basic.WeberAndHankel`.

## Main definitions

* `besselE`: the numerator `I_{-ν} - I_ν` of `K_ν`.

## Main results

* `continuousAt_besselK`: `K_ν(z)` is jointly continuous in `(ν, z)`, including integer orders.
* `besselI_sub_add`, `hasDerivAt_besselI`, `besselI_neg_int`: recurrence, derivative and
  integer-order symmetry of `I_ν` (DLMF 10.29.1, 10.29.2, 10.27.1).
* `besselK_add_sub`, `hasDerivAt_besselK`, `besselK_ode_all`: recurrence, derivative and
  the modified Bessel equation for `K_ν` at every order (DLMF 10.29.1, 10.29.2, 10.25.1).
* `wronskian_besselI_neg`, `wronskian_besselK_besselI`: the Wronskians DLMF 10.28.1–10.28.2.
* `besselK_neg`: `K_{-ν} = K_ν` (DLMF 10.27.3).
* `besselJ_neg_eq`, `besselY_neg`, `besselY_neg_int`, `hankelH1_neg`, `hankelH2_neg`: negative
  orders (DLMF 10.4.1, 10.4.6).

## Implementation notes

As for `Y_ν` in `DLMF.Bessel.Basic.WeberAndHankel`, `E_ν(z) = I_{-ν}(z) - I_ν(z)` vanishes at
integer `ν`, so `E_ν(z)/sin νπ` has a removable singularity at each integer and `K_ν` at integer
order is the continuous extension, jointly in `(ν, z)`. Statements at every order are then
obtained from the noninteger case by continuity.
-/

public section

open Complex Filter Set
open scoped Real Nat Topology

noncomputable section

namespace DLMF.Bessel

/-! ### The modified functions `I_ν` and `K_ν` -/

/-- `I_ν' = (ν/z) I_ν + I_{ν+1}` (DLMF 10.29.2). -/
theorem hasDerivAt_besselI {ν z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (ν / z * besselI ν z + besselI (ν + 1) z) z := by
  have hu : HasDerivAt (fun w : ℂ => w ^ 2 / 4) (z / 2) z := by
    convert! ((hasDerivAt_id z).pow 2).div_const 4 using 1
    simp
    ring
  have hd := (hasDerivAt_besselPrefactor ν hz).mul
    ((hasDerivAt_regularized0F1 (ν + 1) (z ^ 2 / 4)).comp z hu)
  convert! hd using 1
  simp only [besselI, Function.comp_apply]
  rw [cpow_add _ _ (div_ne_zero (slitPlane_ne_zero hz) (by norm_num)), cpow_one]
  ring

/-- `I_{ν-1} - I_{ν+1} = (2ν/z) I_ν` (DLMF 10.29.1). -/
@[dlmf 10.29.E1]
theorem besselI_sub_add {ν z : ℂ} (hz : z ≠ 0) :
    (2 * ν / z) * besselI ν z = besselI (ν - 1) z - besselI (ν + 1) z := by
  have he := regularized0F1_contiguous ν (z ^ 2 / 4)
  unfold besselI
  rw [cpow_sub _ _ (div_ne_zero hz (by norm_num)),
    cpow_add _ _ (div_ne_zero hz (by norm_num)), cpow_one]
  rw [show ν - 1 + 1 = ν by ring]
  linear_combination (norm := (field_simp [hz]; ring)) (-2 * (z / 2) ^ ν / z) * he

/-- `I_ν' = I_{ν-1} - (ν/z) I_ν` (DLMF 10.29.2). -/
theorem hasDerivAt_besselI' {ν z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν - 1) z - ν / z * besselI ν z) z := by
  have h := hasDerivAt_besselI (ν := ν) hz
  convert h using 1
  have hr := besselI_sub_add (ν := ν) (slitPlane_ne_zero hz)
  have hz0 := slitPlane_ne_zero hz
  field_simp at hr ⊢
  linear_combination -hr

/-- `I_{-n} = I_n` for integer `n` (DLMF 10.27.1). -/
@[dlmf 10.27.E1]
theorem besselI_neg_int (n : ℤ) (z : ℂ) : besselI (-n) z = besselI n z := by
  wlog hn : 0 ≤ n
  · have he := this (-n) z (by omega)
    simp only [Int.cast_neg, neg_neg] at he
    exact he.symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hp : (z / 2) ^ (n : ℂ) = (z / 2) ^ (-(n : ℂ)) * ((z / 2) ^ 2) ^ n := by
    by_cases hz : z = 0
    · by_cases hn : n = 0 <;> simp [hz, hn]
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ (by simpa using hz)]
    congr 1
    push_cast
    ring
  simp only [besselI, Int.cast_natCast]
  have hshift := regularizedHGFun_zero_singleton_neg_nat_add_one n (z ^ 2 / 4)
  change regularizedHGFun ∅ {-(n : ℂ) + 1} (z ^ 2 / 4) =
    (z ^ 2 / 4) ^ n * regularizedHGFun ∅ {(n : ℂ) + 1} (z ^ 2 / 4) at hshift
  rw [hshift, hp]
  rw [show z ^ 2 / 4 = (z / 2) ^ 2 by ring]
  ring

/-- The function `(fun p : ℂ × ℂ => besselI p.1 p.2)` is continuous on `(univ ×ˢ slitPlane)`. -/
theorem continuousOn_besselI :
    ContinuousOn (fun p : ℂ × ℂ => besselI p.1 p.2) (univ ×ˢ slitPlane) := by
  rintro ⟨ν, z⟩ ⟨-, hz⟩
  refine ContinuousAt.continuousWithinAt ?_
  unfold besselI
  refine ContinuousAt.mul ?_ ?_
  · exact ContinuousAt.cpow (by fun_prop) (by fun_prop) (div_two_mem_slitPlane hz)
  · exact (continuous_regularized0F1.comp (by fun_prop :
      Continuous fun p : ℂ × ℂ => (p.1 + 1, p.2 ^ 2 / 4))).continuousAt

/-- Differentiability of the indicated parameterized function: `Differentiable ℂ fun ν : ℂ =>
besselI ν z`. -/
theorem differentiable_besselI_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν : ℂ => besselI ν z := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  unfold besselI
  exact ((differentiable_id.const_cpow (Or.inl hz2))).mul
    ((differentiable_regularized0F1_param _).comp (differentiable_id.add_const 1))

/-- The numerator `E_ν(z) = I_{-ν}(z) - I_ν(z)` of `K_ν`. -/
@[expose]
def besselE (ν z : ℂ) : ℂ := besselI (-ν) z - besselI ν z

/-- The defining formula of `besselE`. -/
theorem besselE_def (ν z : ℂ) :
    besselE ν z = besselI (-ν) z - besselI ν z := rfl

/-- The numerator `I_{-n}(z) - I_n(z)` of `K_ν` vanishes at integer order (DLMF 10.27.1). -/
theorem besselE_int (n : ℤ) (z : ℂ) : besselE n z = 0 := by
  rw [besselE, besselI_neg_int, sub_self]

/-- Off the integers, `K_ν(z) = (π/2) E_ν(z)/sin(νπ)` with the numerator `besselE`
(DLMF 10.27.4). -/
theorem besselK_eq_of_not_int {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) (z : ℂ) :
    besselK ν z = π / 2 * besselE ν z / sin (ν * π) := by
  have : ¬ ∃ k : ℤ, ν = k := fun ⟨k, hk⟩ => hν k hk
  simp [besselK, this, besselE]

/-- Differentiability of the indicated parameterized function: `Differentiable ℂ fun ν : ℂ =>
besselE ν z`. -/
theorem differentiable_besselE {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν : ℂ => besselE ν z := by
  unfold besselE
  exact ((differentiable_besselI_order hz).comp differentiable_neg).sub
    (differentiable_besselI_order hz)

/-- The function `(fun p : ℂ × ℂ => besselE p.2 p.1)` is continuous on `(slitPlane ×ˢ univ)`. -/
theorem continuousOn_besselE :
    ContinuousOn (fun p : ℂ × ℂ => besselE p.2 p.1) (slitPlane ×ˢ univ) := by
  rintro ⟨z, ν⟩ ⟨hz, -⟩
  have hI : ∀ f : ℂ × ℂ → ℂ, Continuous f →
      ContinuousAt (fun p : ℂ × ℂ => besselI (f p) p.1) (z, ν) := fun f hf =>
    ContinuousAt.comp (g := fun q : ℂ × ℂ => besselI q.1 q.2) (f := fun p : ℂ × ℂ => (f p, p.1))
      (continuousOn_besselI.continuousAt (prod_mem_nhds univ_mem (isOpen_slitPlane.mem_nhds hz)))
      (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  unfold besselE
  exact (hI _ continuous_snd.neg).sub (hI _ continuous_snd)

/-- Near an integer `n` and on the slit plane, `K_μ(z)` is the ratio of slopes at `n` of
`ν ↦ besselE ν z` and of `ν ↦ sin(νπ)`, times `π/2`; this extends `K` continuously to `μ = n`. -/
theorem besselK_eq_dslope (n : ℤ) {μ z : ℂ} (hμ : μ ∈ Metric.ball (n : ℂ) (1 / 2))
    (hz : z ∈ slitPlane) :
    besselK μ z = π / 2 * dslope (fun ν => besselE ν z) n μ /
      dslope (fun ν : ℂ => sin (ν * π)) n μ := by
  have hz0 := slitPlane_ne_zero hz
  by_cases hne : μ = n
  · subst hne
    have hE := differentiable_besselE hz0
    have hcont : ContinuousAt (fun μ => π / 2 * dslope (fun ν => besselE ν z) n μ /
        dslope (fun ν : ℂ => sin (ν * π)) n μ) n :=
      (continuousAt_const.mul (continuousAt_dslope_same.mpr (hE n))).div
        (continuousAt_dslope_same.mpr (by fun_prop)) (dslope_sin_ne_zero n (Metric.mem_ball_self
          (by norm_num)))
    have ht : Tendsto (fun μ => π / 2 * (besselI (-μ) z - besselI μ z) / sin (μ * π))
        (𝓝[≠] (n : ℂ)) (𝓝 (π / 2 * dslope (fun ν => besselE ν z) n n /
          dslope (fun ν : ℂ => sin (ν * π)) n n)) := by
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      rw [dslope_of_ne _ hμ, dslope_of_ne _ hμ, slope_def_field, slope_def_field,
        besselE_int, Complex.sin_int_mul_pi, sub_zero, sub_zero]
      have hμn : μ - n ≠ 0 := sub_ne_zero.mpr hμ
      simp only [besselE]
      field_simp
    have hex : ∃ k : ℤ, (n : ℂ) = k := ⟨n, rfl⟩
    simp only [besselK, hex, ite_true]
    exact ht.limUnder_eq
  · rw [besselK_eq_of_not_int (not_int_of_mem_ball hμ hne), dslope_of_ne _ hne,
      dslope_of_ne _ hne, slope_def_field, slope_def_field, besselE_int, Complex.sin_int_mul_pi,
      sub_zero, sub_zero]
    have hμn : μ - n ≠ 0 := sub_ne_zero.mpr hne
    field_simp

/-- **`K_ν(z)` is jointly continuous** in `(ν, z)` on `ℂ × slitPlane`, including integer orders. -/
theorem continuousAt_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousAt (fun p : ℂ × ℂ => besselK p.1 p.2) (ν, z) := by
  have hE := continuousOn_besselE
  by_cases hν : ∃ k : ℤ, ν = k
  · obtain ⟨n, rfl⟩ := hν
    have hds := continuousOn_dslope_param (X := ℂ) (f := fun w ν => besselE ν w)
      isOpen_slitPlane hE (fun w hw => differentiable_besselE (slitPlane_ne_zero hw)) n
    have h1 : ContinuousAt (fun p : ℂ × ℂ => dslope (fun ν => besselE ν p.2) n p.1) (n, z) :=
      ContinuousAt.comp (g := fun q : ℂ × ℂ => dslope (fun ν => besselE ν q.1) n q.2)
        (f := Prod.swap) (hds.continuousAt (prod_mem_nhds (isOpen_slitPlane.mem_nhds hz)
          univ_mem)) continuous_swap.continuousAt
    have h2 : ContinuousAt (fun p : ℂ × ℂ => dslope (fun ν : ℂ => sin (ν * π)) n p.1) (n, z) :=
      ContinuousAt.comp (g := dslope (fun ν : ℂ => sin (ν * π)) n) (f := Prod.fst)
        (continuousAt_dslope_same.mpr (by fun_prop)) continuous_fst.continuousAt
    refine (((continuousAt_const (y := (π / 2 : ℂ))).mul h1).div h2
      (dslope_sin_ne_zero n (Metric.mem_ball_self (by norm_num)))).congr ?_
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (n : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      (isOpen_slitPlane.mem_nhds hz)] with p hp
    exact (besselK_eq_dslope n hp.1 hp.2).symm
  · push Not at hν
    have hopen : IsOpen {μ : ℂ | sin (μ * π) ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hc : ContinuousAt (fun p : ℂ × ℂ => π / 2 * besselE p.1 p.2 / sin (p.1 * π)) (ν, z) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => besselE p.1 p.2) (ν, z) :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => besselE q.2 q.1) (f := Prod.swap)
          (hE.continuousAt (prod_mem_nhds (isOpen_slitPlane.mem_nhds hz) univ_mem))
          continuous_swap.continuousAt
      exact (continuousAt_const.mul h1).div (by fun_prop) (sin_mul_pi_ne_zero hν)
    refine hc.congr ?_
    filter_upwards [prod_mem_nhds (hopen.mem_nhds (sin_mul_pi_ne_zero hν)) univ_mem] with p hp
    have hp' : ∀ k : ℤ, p.1 ≠ k := fun k hk => hp.1 (by rw [hk]; exact Complex.sin_int_mul_pi k)
    exact (besselK_eq_of_not_int hp' p.2).symm

/-- The function `(fun μ => besselK (f μ) z)` is continuous at `ν`. -/
theorem continuousAt_besselK_order (f : ℂ → ℂ) (hf : Continuous f) (ν : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) : ContinuousAt (fun μ => besselK (f μ) z) ν :=
  ContinuousAt.comp (g := fun p : ℂ × ℂ => besselK p.1 p.2) (f := fun μ => (f μ, z))
    (continuousAt_besselK (f ν) hz) (by fun_prop)

/-- The function `(fun μ => besselI (f μ) z)` is continuous at `ν`. -/
theorem continuousAt_besselI_order (f : ℂ → ℂ) (hf : Continuous f) (ν : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) : ContinuousAt (fun μ => besselI (f μ) z) ν :=
  ContinuousAt.comp (g := fun p : ℂ × ℂ => besselI p.1 p.2) (f := fun μ => (f μ, z))
    (continuousOn_besselI.continuousAt (prod_mem_nhds univ_mem (isOpen_slitPlane.mem_nhds hz)))
    (by fun_prop)

/-- **The recurrence for `K_ν`** (DLMF 10.29.1), for every order:
`K_{ν+1} - K_{ν-1} = (2ν/z) K_ν`. -/
@[dlmf 10.29.E1]
theorem besselK_add_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * ν / z) * besselK ν z = besselK (ν + 1) z - besselK (ν - 1) z := by
  have hz0 := slitPlane_ne_zero hz
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun ν => (2 * ν / z) * besselK ν z)
    (g := fun ν => besselK (ν + 1) z - besselK (ν - 1) z)
    ((by fun_prop : Continuous fun ν : ℂ => 2 * ν / z).continuousAt.mul
      (continuousAt_besselK_order id continuous_id ν hz))
    ((continuousAt_besselK_order (· + 1) (by fun_prop) ν hz).sub
      (continuousAt_besselK_order (· - 1) (by fun_prop) ν hz)) fun c hc => ?_
  have hcz := Complex.forall_of_mem_integerComplement hc
  have hs := sin_mul_pi_ne_zero hcz
  rw [besselK_eq_of_not_int hcz, besselK_eq_of_not_int (not_int_sub_one hcz),
    besselK_eq_of_not_int (not_int_add_one hcz), sin_sub_one_mul_pi, sin_add_one_mul_pi]
  simp only [besselE]
  have h1 := besselI_sub_add (ν := c) hz0
  have h2 := besselI_sub_add (ν := -c) hz0
  rw [show -c - 1 = -(c + 1) by ring, show -c + 1 = -(c - 1) by ring] at h2
  rw [div_neg, div_neg]
  linear_combination (-(π / 2 / sin (c * π))) * h1 - (π / 2 / sin (c * π)) * h2

/-- At `z`, the function `(besselK ν)` has derivative `((ν / z) * besselK ν z - besselK (ν + 1)
z)`. -/
theorem hasDerivAt_besselK_of_not_int {ν : ℂ} (hν : ∀ k : ℤ, ν ≠ k) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) ((ν / z) * besselK ν z - besselK (ν + 1) z) z := by
  have hs := sin_mul_pi_ne_zero hν
  have hK : besselK ν = fun w => π / 2 * besselE ν w / sin (ν * π) :=
    funext fun w => besselK_eq_of_not_int hν w
  have hI1 := hasDerivAt_besselI (ν := ν) hz
  have hI2 := hasDerivAt_besselI' (ν := -ν) hz
  have hE : HasDerivAt (fun w => besselE ν w)
      ((besselI (-ν - 1) z - -ν / z * besselI (-ν) z) -
        (ν / z * besselI ν z + besselI (ν + 1) z)) z := by
    unfold besselE
    exact hI2.sub hI1
  have h := (hE.const_mul (π / 2 : ℂ)).div_const (sin (ν * π))
  rw [← hK] at h
  convert h using 1
  rw [besselK_eq_of_not_int hν, besselK_eq_of_not_int (not_int_add_one hν), sin_add_one_mul_pi]
  simp only [besselE, show -(ν + 1) = -ν - 1 by ring]
  field_simp
  ring

/-- **The derivative of `K_ν`** (DLMF 10.29.2), for every order: `K_ν' = (ν/z) K_ν - K_{ν+1}`. -/
@[dlmf 10.29.E2]
theorem hasDerivAt_besselK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselK ν) ((ν / z) * besselK ν z - besselK (ν + 1) z) z := by
  have := Complex.integerComplement_nhdsWithin_neBot ν
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[integerComplement] ν)
    (f := fun c => besselK c) (f' := fun c w => (c / w) * besselK c w - besselK (c + 1) w)
    (g' := fun w => (ν / w) * besselK ν w - besselK (ν + 1) w) ?_ ?_ ?_
  · have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1 / p.2) * besselK p.1 p.2 -
        besselK (p.1 + 1) p.2) (ν, z) := by
      have h1 := continuousAt_besselK ν hz
      have h2 : ContinuousAt (fun p : ℂ × ℂ => besselK (p.1 + 1) p.2) (ν, z) :=
        ContinuousAt.comp (g := fun p : ℂ × ℂ => besselK p.1 p.2)
          (f := fun p : ℂ × ℂ => (p.1 + 1, p.2)) (continuousAt_besselK (ν + 1) hz) (by fun_prop)
      exact ((continuousAt_fst.div continuousAt_snd (slitPlane_ne_zero hz)).mul h1).sub h2
    exact tendstoUniformlyOnFilter_of_continuousAt
      (F := fun c w => (c / w) * besselK c w - besselK (c + 1) w) hc nhdsWithin_le_nhds
  · have hm : integerComplement ×ˢ slitPlane ∈ 𝓝[integerComplement] ν ×ˢ 𝓝 z :=
      prod_mem_prod self_mem_nhdsWithin (isOpen_slitPlane.mem_nhds hz)
    filter_upwards [hm] with p hp
    exact hasDerivAt_besselK_of_not_int (Complex.forall_of_mem_integerComplement hp.1) hp.2
  · filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy
    exact ((continuousAt_besselK_order id continuous_id ν hy).tendsto).mono_left
      nhdsWithin_le_nhds

/-- **The modified Bessel equation for `K_ν`** (DLMF 10.25.1), for every order. -/
@[dlmf 10.25.E1]
theorem besselK_ode_all (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * iteratedDeriv 2 (besselK ν) z + z * deriv (besselK ν) z -
      (z ^ 2 + ν ^ 2) * besselK ν z = 0 := by
  have hz0 := slitPlane_ne_zero hz
  have hderiv : deriv (besselK ν) =ᶠ[𝓝 z] fun w => (ν / w) * besselK ν w - besselK (ν + 1) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_besselK ν hw).deriv
  have h2 : HasDerivAt (fun w => (ν / w) * besselK ν w - besselK (ν + 1) w)
      ((-(ν / z ^ 2)) * besselK ν z + (ν / z) * ((ν / z) * besselK ν z - besselK (ν + 1) z) -
        (((ν + 1) / z) * besselK (ν + 1) z - besselK (ν + 1 + 1) z)) z := by
    have hinv : HasDerivAt (fun w : ℂ => ν / w) (-(ν / z ^ 2)) z := by
      have := (hasDerivAt_inv hz0).const_mul ν
      convert this using 1 <;> [funext w; skip] <;> field_simp
    exact (hinv.mul (hasDerivAt_besselK ν hz)).sub (hasDerivAt_besselK (ν + 1) hz)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq, h2.deriv,
    (hasDerivAt_besselK ν hz).deriv]
  have hr := besselK_add_sub (ν + 1) hz
  rw [show ν + 1 - 1 = ν by ring] at hr
  have hK2 : besselK (ν + 1 + 1) z = (2 * (ν + 1) / z) * besselK (ν + 1) z + besselK ν z := by
    linear_combination -hr
  rw [hK2]
  field_simp
  ring

/-- **The Wronskian of `I_ν` and `I_{-ν}`** (DLMF 10.28.1). -/
@[dlmf 10.28.E1]
theorem wronskian_besselI_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI ν z * deriv (besselI (-ν)) z - deriv (besselI ν) z * besselI (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  have hz0 := slitPlane_ne_zero hz
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz0 two_ne_zero
  rw [(hasDerivAt_besselI' (ν := -ν) hz).deriv, (hasDerivAt_besselI (ν := ν) hz).deriv]
  have hW : besselI ν z * (besselI (-ν - 1) z - -ν / z * besselI (-ν) z) -
      (ν / z * besselI ν z + besselI (ν + 1) z) * besselI (-ν) z =
      besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z := by ring
  rw [hW]
  have hS := besselWronskianSeries_eq ν (z ^ 2 / 4)
  unfold besselWronskianSeries at hS
  unfold besselI
  rw [show -ν - 1 + 1 = -ν by ring, show -ν + 1 = 1 - ν by ring, show ν + 1 + 1 = ν + 2 by ring]
  have hp1 : (z / 2) ^ ν * (z / 2) ^ (-ν - 1) = 2 / z := by
    rw [← cpow_add _ _ hz2, show ν + (-ν - 1) = -1 by ring, cpow_neg_one, inv_div]
  have hp2 : (z / 2) ^ (ν + 1) * (z / 2) ^ (-ν) = z / 2 := by
    rw [← cpow_add _ _ hz2, show ν + 1 + -ν = 1 by ring, cpow_one]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz' : (2 / z) * (z ^ 2 / 4) = z / 2 := by field_simp; ring
  rw [show sin (ν * π) = sin (π * ν) by ring_nf]
  linear_combination (2 / z) * hS + (regularizedHGFun (∅ : Multiset ℂ) {ν + 1} (z ^ 2 / 4) *
    regularizedHGFun ∅ {-ν} (z ^ 2 / 4)) * hp1 - (regularizedHGFun (∅ : Multiset ℂ) {ν + 2}
      (z ^ 2 / 4) * regularizedHGFun ∅ {1 - ν} (z ^ 2 / 4)) * hp2 +
    (regularizedHGFun (∅ : Multiset ℂ) {ν + 2} (z ^ 2 / 4) *
      regularizedHGFun ∅ {1 - ν} (z ^ 2 / 4)) * hz'

/-- `K_ν(z) I_{ν+1}(z) + K_{ν+1}(z) I_ν(z) = 1/z` on the slit plane (DLMF 10.28.2). -/
theorem besselK_mul_besselI_succ_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z * besselI (ν + 1) z + besselK (ν + 1) z * besselI ν z = 1 / z := by
  have hz0 := slitPlane_ne_zero hz
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun ν => besselK ν z * besselI (ν + 1) z + besselK (ν + 1) z * besselI ν z)
    (g := fun _ => 1 / z)
    (((continuousAt_besselK_order id continuous_id ν hz).mul
      (continuousAt_besselI_order (· + 1) (by fun_prop) ν hz)).add
      ((continuousAt_besselK_order (· + 1) (by fun_prop) ν hz).mul
      (continuousAt_besselI_order id continuous_id ν hz))) continuousAt_const fun c hc => ?_
  have hcz := Complex.forall_of_mem_integerComplement hc
  have hs := sin_mul_pi_ne_zero hcz
  have hW := wronskian_besselI_neg c hz
  rw [(hasDerivAt_besselI' (ν := -c) hz).deriv, (hasDerivAt_besselI (ν := c) hz).deriv] at hW
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [besselK_eq_of_not_int hcz, besselK_eq_of_not_int (not_int_add_one hcz), sin_add_one_mul_pi]
  simp only [besselE, show -(c + 1) = -c - 1 by ring]
  field_simp at hW ⊢
  linear_combination (-1 : ℂ) * hW

/-- **The Wronskian of `K_ν` and `I_ν`** (DLMF 10.28.2): `W{K_ν, I_ν} = 1/z`, for every order. -/
@[dlmf 10.28.E2]
theorem wronskian_besselK_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselK ν z * deriv (besselI ν) z - deriv (besselK ν) z * besselI ν z = 1 / z := by
  rw [(hasDerivAt_besselK ν hz).deriv, (hasDerivAt_besselI (ν := ν) hz).deriv,
    ← besselK_mul_besselI_succ_add ν hz]
  ring

/-- `K_{-ν} = K_ν` (DLMF 10.27.3). -/
@[dlmf 10.27.E3]
theorem besselK_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : besselK (-ν) z = besselK ν z := by
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun μ => besselK (-μ) z) (g := fun μ => besselK μ z)
    (continuousAt_besselK_order (fun μ => -μ) continuous_neg ν hz)
    (continuousAt_besselK_order (fun μ => μ) continuous_id ν hz) (fun c hc => ?_)
  have hc' := Complex.forall_of_mem_integerComplement hc
  have hcn : ∀ k : ℤ, -c ≠ k := fun k h => hc' (-k) (by push_cast; linear_combination -h)
  have hs := sin_mul_pi_ne_zero hc'
  rw [besselK_eq_of_not_int hcn, besselK_eq_of_not_int hc', besselE, besselE, neg_neg, neg_mul,
    Complex.sin_neg]
  field_simp
  ring

/-! ### Negative orders -/

/-- `J_{-ν} = cos(νπ) J_ν - sin(νπ) Y_ν` for every order. -/
theorem besselJ_neg_eq (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (-ν) z = cos (ν * π) * besselJ ν z - sin (ν * π) * besselY ν z := by
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun μ => besselJ (-μ) z)
    (g := fun μ => cos (μ * π) * besselJ μ z - sin (μ * π) * besselY μ z)
    (continuousAt_besselJ_order (fun μ => -μ) continuous_neg ν hz)
    (((by fun_prop : Continuous fun μ : ℂ => cos (μ * π)).continuousAt.mul
      (continuousAt_besselJ_order (fun μ => μ) continuous_id ν hz)).sub
      ((by fun_prop : Continuous fun μ : ℂ => sin (μ * π)).continuousAt.mul
      (continuousAt_besselY_order (fun μ => μ) continuous_id ν hz)))
    (fun c hc => ?_)
  have hc' := Complex.forall_of_mem_integerComplement hc
  have hs := sin_mul_pi_ne_zero hc'
  rw [besselY_eq_of_not_int hc', besselD]
  field_simp
  ring

/-- `Y_{-ν} = sin(νπ) J_ν + cos(νπ) Y_ν` for every order (DLMF §10.4). -/
theorem besselY_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselY (-ν) z = sin (ν * π) * besselJ ν z + cos (ν * π) * besselY ν z := by
  refine Complex.eq_of_continuousAt_of_integerComplement
    (f := fun μ => besselY (-μ) z)
    (g := fun μ => sin (μ * π) * besselJ μ z + cos (μ * π) * besselY μ z)
    (continuousAt_besselY_order (fun μ => -μ) continuous_neg ν hz)
    (((by fun_prop : Continuous fun μ : ℂ => sin (μ * π)).continuousAt.mul
      (continuousAt_besselJ_order (fun μ => μ) continuous_id ν hz)).add
      ((by fun_prop : Continuous fun μ : ℂ => cos (μ * π)).continuousAt.mul
      (continuousAt_besselY_order (fun μ => μ) continuous_id ν hz)))
    (fun c hc => ?_)
  have hc' := Complex.forall_of_mem_integerComplement hc
  have hcn : ∀ k : ℤ, -c ≠ k := fun k h => hc' (-k) (by push_cast; linear_combination -h)
  have hs := sin_mul_pi_ne_zero hc'
  rw [besselY_eq_of_not_int hcn, besselY_eq_of_not_int hc', besselD, besselD, neg_neg,
    neg_mul, Complex.sin_neg, Complex.cos_neg]
  field_simp
  have := sin_sq_add_cos_sq (c * π)
  linear_combination (-besselJ c z) * this

/-- `Y_{-n} = (-1)ⁿ Y_n` (DLMF 10.4.1). -/
@[dlmf 10.4.E1]
theorem besselY_neg_int (n : ℤ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselY (-n) z = (-1) ^ n * besselY n z := by
  rw [besselY_neg _ hz, Complex.sin_int_mul_pi, cos_int_mul_pi_complex]; ring

/-- `H^{(1)}_{-ν}(z) = e^{iπν} H^{(1)}_ν(z)` (DLMF 10.4.6). -/
@[dlmf 10.4.E6]
theorem hankelH1_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 (-ν) z = exp (π * ν * I) * hankelH1 ν z := by
  rw [hankelH1, hankelH1, besselJ_neg_eq ν hz, besselY_neg ν hz,
    show (π : ℂ) * ν * I = (ν * π) * I by ring, ← cos_add_sin_I]
  ring_nf
  rw [I_sq]
  ring

/-- `H^{(2)}_{-ν}(z) = e^{-iπν} H^{(2)}_ν(z)` (DLMF 10.4.6). -/
@[dlmf 10.4.E6]
theorem hankelH2_neg (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH2 (-ν) z = exp (-(π * ν * I)) * hankelH2 ν z := by
  rw [hankelH2, hankelH2, besselJ_neg_eq ν hz, besselY_neg ν hz,
    show -((π : ℂ) * ν * I) = -(ν * π) * I by ring, ← cos_add_sin_I, cos_neg, sin_neg]
  ring_nf
  rw [I_sq]
  ring

/-- The normalized first-kind Bessel function tends to reciprocal Gamma at zero
along the positive real axis. Temme, *Special Functions* (1996), Chapter 9,
(9.1), (9.12), pp. 219, 227. The statement includes
exceptional orders where the limiting reciprocal Gamma factor vanishes. -/
theorem tendsto_cpow_neg_mul_besselJ (ν : ℂ) :
    Tendsto (fun x : ℝ => (x / 2 : ℂ) ^ (-ν) * besselJ ν x)
      (𝓝[>] 0) (𝓝 ((Gamma (ν + 1))⁻¹)) := by
  have hcmap : Continuous (fun x : ℝ =>
      ((ν + 1 : ℂ), -((x : ℂ) ^ 2) / 4)) :=
    continuous_const.prodMk ((continuous_ofReal.pow 2).neg.div_const 4)
  have hc := continuous_regularized0F1.comp hcmap
  have ht := hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have heq : (fun x : ℝ => (x / 2 : ℂ) ^ (-ν) * besselJ ν x) =ᶠ[𝓝[>] 0]
      (fun x : ℝ => regularizedHGFun (∅ : Multiset ℂ) {ν + 1}
        (-((x : ℂ) ^ 2) / 4)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : (x / 2 : ℂ) ≠ 0 :=
      div_ne_zero (ofReal_ne_zero.mpr hx.ne') (by norm_num)
    rw [besselJ_eq_regularized, ← mul_assoc, ← cpow_add _ _ hx0,
      neg_add_cancel, cpow_zero, one_mul]
    simp only [neg_div]
  apply Tendsto.congr' heq.symm
  simpa [Function.comp_def, Complex.regularizedHGFun_zero, regularizedHGFunCoeff] using ht

/-- The squared cylinder magnitude is even in the order. Olver,
*Asymptotics and Special Functions*, Chapter 9, Theorem 7.1, pp. 340–342.
The algebraic identity holds for complex order and every principal slit argument. -/
theorem besselJ_sq_add_besselY_sq_neg_order (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ (-ν) z ^ 2 + besselY (-ν) z ^ 2 = besselJ ν z ^ 2 + besselY ν z ^ 2 := by
  rw [besselJ_neg_eq ν hz, besselY_neg ν hz]
  linear_combination (besselJ ν z ^ 2 + besselY ν z ^ 2) *
    Complex.cos_sq_add_sin_sq (ν * π)

end DLMF.Bessel
