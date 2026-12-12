/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.Associated.QuadraticFerrers
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Legendre.Associated.BoundaryAndConnections
import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Integer
import DLMF.Legendre.Recurrences
import DLMF.Hypergeometric.ParameterHolomorphy
import DLMF.Hypergeometric.ArgumentContinuation
import DLMF.Legendre.Basic.Properties
import DLMF.Hypergeometric.Basic.Contiguous
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import DLMFMathlib.Analysis.SpecialFunctions.Trigonometric.ComplexNatMulPi

/-!
# Ferrers recurrences and Gauss-function relations

Contiguous relations of the regularized Gauss function used for the degree and order
recurrences, and the recurrences DLMF 14.10.1–14.10.5 for the Ferrers functions.

## Main results

* `ferrersP_order_recurrence`, …, `deriv_ferrersP_recurrence_degree_sub_one`: DLMF 14.10.1–14.10.5
  for `𝖯^μ_ν`.
* `ferrersQ_order_recurrence`, …, `deriv_ferrersQ_recurrence_degree_sub_one`: DLMF 14.10.1–14.10.5
  for `𝖰^μ_ν`.
* `ferrersP_ferrersQ_degree_cross_product`: the Casoratian DLMF 14.2.5.
* `ferrersQ_reflection`: `𝖰^μ_ν` through `𝖯^μ_ν(±x)` (DLMF 14.9.10 with `μ ↦ -μ`).

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

/-- The balanced upper-parameter contiguous relation, including zero upper parameters. -/
theorem regularizedGaussHypergeometric_balanced_ab (a c : ℂ) {w : ℂ} (hw : w ∈ cutPlane) :
    2*regularizedGaussHypergeometric (-a) a c w-regularizedGaussHypergeometric (1-a) a c w-
      regularizedGaussHypergeometric (-a) (a+1) c w=0 := by
  by_cases ha : a=0
  · subst a
    have h := regularizedGaussHypergeometric_contiguous_shift_b 0 0 c hw
    have hs := regularizedGaussHypergeometric_symm 1 0 c hw
    norm_num at h ⊢
    linear_combination 2*h-hs
  · have h := regularizedGaussHypergeometric_contiguous_ab (-a) a c hw
    rw [show -a+1=1-a by ring] at h
    apply (mul_left_cancel₀ ha)
    linear_combination h

/-- The degree recurrence before multiplying by the associated or Ferrers gauge. -/
theorem regularizedGaussHypergeometric_legendre_degree (ν c : ℂ) {w : ℂ} (hw : w ∈ cutPlane) :
    (ν+c)*regularizedGaussHypergeometric (-ν-1) (ν+2) c w-
      (2*ν+1)*(1-2*w)*regularizedGaussHypergeometric (-ν) (ν+1) c w+
      (ν+1-c)*regularizedGaussHypergeometric (-ν+1) ν c w=0 := by
  have E1 := regularizedGaussHypergeometric_contiguous_ab (-ν-1) (ν+1) c hw
  have E2 := regularizedGaussHypergeometric_contiguous_ab (-ν) ν c hw
  have E3 := regularizedGaussHypergeometric_contiguous_a (-ν) (ν+1) c hw
  have E4 := regularizedGaussHypergeometric_contiguous_a_b_pred (-ν) (ν+1) c hw
  have B1 := regularizedGaussHypergeometric_balanced_ab (ν+1) c hw
  have B2 := regularizedGaussHypergeometric_balanced_ab ν c hw
  rw [show -ν-1+1= -ν by ring,show ν+1+1=ν+2 by ring] at E1
  rw [show ν+1-1=ν by ring] at E4
  rw [show -(ν+1)= -ν-1 by ring,show 1-(ν+1)= -ν by ring,
    show ν+1+1=ν+2 by ring] at B1
  rw [show 1-ν= -ν+1 by ring] at B2
  linear_combination -E1-E2+2*E3+2*E4-(c-1)*(B1-B2)

/-- The derivative recurrence before multiplying by its gauge. -/
theorem regularizedGaussHypergeometric_legendre_derivative (ν c : ℂ) {w : ℂ} (hw : w ∈ cutPlane) :
    (1-c)*regularizedGaussHypergeometric (-ν) (ν+1) c w+
      2*w*(1-w)*ν*(ν+1)*regularizedGaussHypergeometric (-ν+1) (ν+2) (c+1) w-
      (ν+1-c)*regularizedGaussHypergeometric (-ν+1) ν c w+
      ν*(1-2*w)*regularizedGaussHypergeometric (-ν) (ν+1) c w=0 := by
  have R1 := regularizedGaussHypergeometric_contiguous_c_succ_deriv (-ν) (ν+1) c hw
  have R2 := regularizedGaussHypergeometric_contiguous_a_c_succ (-ν) (ν+1) c hw
  have E2 := regularizedGaussHypergeometric_contiguous_ab (-ν) ν c hw
  have E4 := regularizedGaussHypergeometric_contiguous_a_b_pred (-ν) (ν+1) c hw
  have B2 := regularizedGaussHypergeometric_balanced_ab ν c hw
  rw [show ν+1-1=ν by ring] at E4
  rw [show 1-ν= -ν+1 by ring] at B2
  rw [show ν+1+1=ν+2 by ring] at R1
  linear_combination (-2*w)*R1-2*R2+E2-2*E4-(c-1)*B2

/-- The simultaneous degree/order contiguous relation before applying either gauge. -/
theorem regularizedGaussHypergeometric_legendre_order (ν c : ℂ) {w : ℂ} (hw : w∈cutPlane) :
    (2-2*w)*regularizedGaussHypergeometric (ν+1) (-ν) (c-1) w-
      (ν+c)*regularizedGaussHypergeometric (ν+2) (-ν-1) c w+
      (ν+2-c)*(1-2*w)*regularizedGaussHypergeometric (ν+1) (-ν) c w=0 := by
  have he := regularizedGaussHypergeometric_contiguous_a_pred_c_pred (-ν) (ν+1) c hw
  have hb := regularizedGaussHypergeometric_balanced_ab (ν+1) c hw
  rw [show -(ν+1)= -ν-1 by ring,show 1-(ν+1)= -ν by ring,
    show ν+1+1=ν+2 by ring] at hb
  rw [regularizedGaussHypergeometric_symm (ν+1) (-ν) (c-1) hw,
    regularizedGaussHypergeometric_symm (ν+2) (-ν-1) c hw,
        regularizedGaussHypergeometric_symm (ν+1) (-ν) c hw]
  linear_combination -2*he+(ν+c)*hb

/-- The three-order relation retains all reciprocal-Gamma exceptional values. -/
theorem regularizedGaussHypergeometric_legendre_orders (ν c : ℂ) {w : ℂ} (hw : w∈cutPlane) :
    (2-2*w)*regularizedGaussHypergeometric (ν+1) (-ν) (c-2) w+
      2*(2-c)*(1-2*w)*regularizedGaussHypergeometric (ν+1) (-ν) (c-1) w+
      (ν+c-1)*(ν+2-c)*(2*w)*regularizedGaussHypergeometric (ν+1) (-ν) c w=0 := by
  have he := regularizedGaussHypergeometric_contiguous_c_three (ν+1) (-ν) (c-1) hw
  rw [show c-1-1=c-2 by ring,show c-1+1=c by ring] at he
  linear_combination -2*he

/-- The positive real Ferrers gauge has compatible square roots at consecutive orders. -/
theorem ferrers_gauge_shifts (μ : ℂ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    let r : ℂ := ((1+x)/(1-x):ℝ)
    (1-x^2:ℂ)^(1/2:ℂ)*r^((μ+1)/2)=(1+x)*r^(μ/2) ∧
    (1-x^2:ℂ)^(-1/2:ℂ)*r^((μ+1)/2)=r^(μ/2)/(1-x) ∧
    r^((μ+2)/2)=r*r^(μ/2) := by
  dsimp only
  let r : ℝ := (1+x)/(1-x)
  have hp : 0<1+x := by linarith [hx.1]
  have hm : 0<1-x := by linarith [hx.2]
  have ht : 0<1-x^2 := by nlinarith [hx.1,hx.2]
  have hr : 0<r := div_pos hp hm
  have ht0 : (1-x^2:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hr0 : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have he : (1-x^2)*r=(1+x)^2 := by dsimp [r]; field_simp; ring
  have hs : Real.sqrt (1-x^2)*Real.sqrt r=1+x := by
    rw [← Real.sqrt_mul ht.le,he,Real.sqrt_sq hp.le]
  have hpow : (1-x^2:ℂ)^(1/2:ℂ)*(r:ℂ)^(1/2:ℂ)=1+x := by
    have h := congrArg (fun t : ℝ=>(t:ℂ)) hs
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Complex.ofReal_mul,
      Complex.ofReal_cpow ht.le,Complex.ofReal_cpow hr.le] at h
    norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
    convert h using 1 <;> push_cast <;> ring
  have hsq : ((1-x^2:ℂ)^(1/2:ℂ))^2=1-x^2 := by
    rw [← cpow_nat_mul]
    norm_num
  have hhalf : (r:ℂ)^(1/2:ℂ)*(1-x)=(1-x^2:ℂ)^(1/2:ℂ) := by
    apply mul_left_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl ht0) : (1-x^2:ℂ)^(1/2:ℂ)≠0)
    rw [← mul_assoc,hpow]
    linear_combination -hsq
  have hi : (1-x^2:ℂ)^(-1/2:ℂ)*(r:ℂ)^(1/2:ℂ)=1/(1-x) := by
    rw [show (-1:ℂ)/2= -(1/2) by ring,cpow_neg]
    have hm0 : (1-x:ℂ)≠0 := by exact_mod_cast hm.ne'
    field_simp [cpow_ne_zero_iff.mpr (Or.inl ht0),hm0]
    linear_combination hhalf
  have h1 : (r:ℂ)^((μ+1)/2)=(r:ℂ)^(μ/2)*(r:ℂ)^(1/2:ℂ) := by
    rw [← cpow_add _ _ hr0]; congr 1; ring
  have h2 : (r:ℂ)^((μ+2)/2)=(r:ℂ)*(r:ℂ)^(μ/2) := by
    calc
      (r:ℂ)^((μ+2)/2)=(r:ℂ)^(1+μ/2) := by congr 1; ring
      _ = _ := by rw [cpow_add _ _ hr0,cpow_one]
  change _ ∧ _ ∧ _
  constructor
  · rw [h1]
    linear_combination (r:ℂ)^(μ/2)*hpow
  · constructor
    · rw [h1]
      linear_combination (r:ℂ)^(μ/2)*hi
    · exact h2

/-- The logarithmic associated-P gauge retains its inherited product branches under order shifts. -/
theorem associated_gauge_shifts (μ : ℂ) {z : ℂ} (hz : z-1∈slitPlane) :
    let E := exp (μ/2*(log (z+1)-log (z-1)))
    exp ((μ+2)/2*(log (z+1)-log (z-1)))=E*(z+1)/(z-1) ∧
    legendreBranchPower (-1) z*exp ((μ+1)/2*(log (z+1)-log (z-1)))=E/(z-1) ∧
    legendreBranchPower 1 z*exp ((μ+1)/2*(log (z+1)-log (z-1)))=E*(z+1) := by
  dsimp only
  have hm := slitPlane_ne_zero hz
  have hp : z+1≠0 := by
                       simpa [add_comm] using slitPlane_ne_zero
                         (one_add_mem_slitPlane_of_sub_one hz)
  constructor
  · rw [show (μ+2)/2*(log (z+1)-log (z-1))=
      μ/2*(log (z+1)-log (z-1))+(log (z+1)-log (z-1)) by ring,
      Complex.exp_add,Complex.exp_sub,Complex.exp_log hp,Complex.exp_log hm]
    ring
  · constructor
    · unfold legendreBranchPower
      rw [← Complex.exp_add,show (-1:ℂ)/2*(log (z-1)+log (z+1))+
        (μ+1)/2*(log (z+1)-log (z-1))=μ/2*(log (z+1)-log (z-1))-log (z-1) by ring,
        Complex.exp_sub,Complex.exp_log hm]
    · unfold legendreBranchPower
      rw [← Complex.exp_add,show (1:ℂ)/2*(log (z-1)+log (z+1))+
        (μ+1)/2*(log (z+1)-log (z-1))=μ/2*(log (z+1)-log (z-1))+log (z+1) by ring,
        Complex.exp_add,Complex.exp_log hp]

/-- DLMF 14.10.1: for `-1 < x < 1`, `𝖯^{μ+2}_ν(x) + 2(μ+1) x (1-x²)^{-1/2} 𝖯^{μ+1}_ν(x) +
(ν-μ)(ν+μ+1) 𝖯^μ_ν(x) = 0`. -/
@[dlmf 14.10.E1]
theorem ferrersP_order_recurrence (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP ν (μ+2) x+2*(μ+1)*x*(1-x^2:ℂ)^(-1/2:ℂ)*ferrersP ν (μ+1)
        x+(ν-μ)*(ν+μ+1)*ferrersP ν μ x=0 := by
  have hs : 1+(x:ℂ)∈slitPlane := Or.inl (by simp; linarith [hx.1])
  have hw := mem_cutPlane_of_one_add hs
  have hg := ferrers_gauge_shifts μ hx
  have he := regularizedGaussHypergeometric_legendre_orders ν (1-μ) hw
  dsimp only at hg
  simp only [ferrersP]
  rw [show (1:ℂ)-(μ+1)=1-μ-1 by ring,show (1:ℂ)-(μ+2)=1-μ-2 by ring]
  have hm : (1-x:ℂ)≠0 := by exact_mod_cast (show (1-x:ℝ)≠0 by linarith [hx.2])
  have hr : (((1+x)/(1-x):ℝ):ℂ)=(1+x)/(1-x) := by push_cast; rfl
  rw [hg.2.2]
  linear_combination (norm := (field_simp [hm]; ring))
    (((((1+x)/(1-x):ℝ):ℂ)^(μ/2))/(1-x))*he+
    2*(μ+1)*x*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ-1) ((1-(x:ℂ))/2)*hg.2.1+
    ((((1+x)/(1-x):ℝ):ℂ)^(μ/2))*regularizedGaussHypergeometric (ν+1) (-ν) (1-μ-2) ((1-(x:ℂ))/2)*hr

/-- DLMF 14.10.2: for `-1 < x < 1`, `(1-x²)^{1/2} 𝖯^{μ+1}_ν(x) - (ν-μ+1) 𝖯^μ_{ν+1}(x) + (ν+μ+1) x
𝖯^μ_ν(x) = 0`. -/
@[dlmf 14.10.E2]
theorem ferrersP_order_degree_recurrence (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)^(1/2:ℂ)*ferrersP ν (μ+1) x-(ν-μ+1)*ferrersP (ν+1) μ x+(ν+μ+1)*x*ferrersP ν μ x=0 := by
  have hs : 1+(x:ℂ)∈slitPlane := Or.inl (by simp; linarith [hx.1])
  have hw := mem_cutPlane_of_one_add hs
  have hg := ferrers_gauge_shifts μ hx
  have he := regularizedGaussHypergeometric_legendre_order ν (1-μ) hw
  dsimp only at hg
  simp only [ferrersP]
  rw [show (1:ℂ)-(μ+1)=1-μ-1 by ring,
    show ν+1+1=ν+2 by ring,show -(ν+1)= -ν-1 by ring]
  linear_combination ((((1+x)/(1-x):ℝ):ℂ)^(μ/2))*he+
    regularizedGaussHypergeometric (ν+1) (-ν) (1-μ-1) ((1-(x:ℂ))/2)*hg.1

/-- DLMF 14.10.3: for `-1 < x < 1`, `(ν-μ+2) 𝖯^μ_{ν+2}(x) - (2ν+3) x 𝖯^μ_{ν+1}(x) + (ν+μ+1) 𝖯^μ_ν(x)
= 0`. -/
@[dlmf 14.10.E3]
theorem ferrersP_degree_recurrence (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (ν-μ+2)*ferrersP (ν+2) μ x-(2*ν+3)*x*ferrersP (ν+1) μ x+(ν+μ+1)*ferrersP ν μ x=0 := by
  have hs : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  have hw := mem_cutPlane_of_one_add hs
  have he := regularizedGaussHypergeometric_legendre_degree (ν+1) (1-μ) hw
  simp only [ferrersP]
  rw [regularizedGaussHypergeometric_symm (ν+2+1) (-(ν+2)) (1-μ) hw,
    regularizedGaussHypergeometric_symm (ν+1+1) (-(ν+1)) (1-μ) hw,
    regularizedGaussHypergeometric_symm (ν+1) (-ν) (1-μ) hw]
  rw [show -(ν+2)= -(ν+1)-1 by ring,show ν+2+1=(ν+1)+2 by ring,
    show -ν= -(ν+1)+1 by ring,show ν+1+1=ν+2 by ring] at *
  linear_combination ((((1+x)/(1-x):ℝ):ℂ)^(μ/2))*he

/-- DLMF 14.10.5: for `-1 < x < 1`, `(1-x²) d𝖯^μ_ν(x)/dx = (ν+μ) 𝖯^μ_{ν-1}(x) - ν x 𝖯^μ_ν(x)`. -/
@[dlmf 14.10.E5]
theorem deriv_ferrersP_recurrence_degree_sub_one (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)*deriv (ferrersP ν μ) x=(ν+μ)*ferrersP (ν-1) μ x-ν*x*ferrersP ν μ x := by
  have hs : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  have hw := mem_cutPlane_of_one_add hs
  have hd : HasDerivAt (ferrersP ν μ) _ x :=
    hasDerivAt_ferrersP_form (ν+1) (-ν) (1-μ) (μ/2) hx
  rw [hd.deriv]
  have he := regularizedGaussHypergeometric_legendre_derivative ν (1-μ) hw
  have hn : 1-(x:ℂ)^2≠0 := by
    rw [show 1-(x:ℂ)^2=((1-x^2:ℝ):ℂ) by push_cast; ring,ofReal_ne_zero]
    nlinarith [hx.1,hx.2]
  simp only [ferrersP]
  rw [regularizedGaussHypergeometric_symm (ν+1) (-ν) (1-μ) hw,
    regularizedGaussHypergeometric_symm (ν-1+1) (-(ν-1)) (1-μ) hw,
    regularizedGaussHypergeometric_symm (ν+1+1) (-ν+1) (1-μ+1) hw]
  rw [show -(ν-1)= -ν+1 by ring,show ν-1+1=ν by ring]
  rw [show ν+1+1=ν+2 by ring] at *
  generalize (((1+x)/(1-x):ℝ):ℂ)^(μ/2)=A
  field_simp [hn]
  linear_combination (2*A)*he
/-- DLMF 14.10.4: for `-1 < x < 1`, `(1-x²) d𝖯^μ_ν(x)/dx = (μ-ν-1) 𝖯^μ_{ν+1}(x) + (ν+1) x
𝖯^μ_ν(x)`. -/
@[dlmf 14.10.E4]
theorem deriv_ferrersP_recurrence_degree_add_one (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)*deriv (ferrersP ν μ) x=(μ-ν-1)*ferrersP (ν+1) μ x+(ν+1)*x*ferrersP ν μ x := by
  have hd := deriv_ferrersP_recurrence_degree_sub_one ν μ hx
  have hr := ferrersP_degree_recurrence (ν-1) μ hx
  rw [show ν-1+2=ν+1 by ring,show ν-1+1=ν by ring] at hr
  linear_combination hd+hr

/-! ### Ferrers-Q recurrences by continuity in the degree

For non-real `ν+μ`, `𝖰` is a combination of `𝖯(±x)`; the recurrences then extend to all
regular parameters by continuity along `ν + i t`, `t → 0⁺`. -/

/-- A non-real `ν+μ` is a regular parameter pair. -/
theorem legendreQRegular_of_im_ne_zero {ν μ : ℂ} (h : (ν+μ).im ≠ 0) : LegendreQRegular ν μ := by
  intro n hn; apply h; rw [hn]; simp

/-- Limits along `ν₀ + i t`: an identity valid for non-real `ν+μ` extends to a point of
continuity. -/
theorem eq_zero_of_im_ne_zero {G : ℂ → ℂ} {ν₀ μ : ℂ} (hG : ContinuousAt G ν₀)
    (h : ∀ ν, (ν+μ).im ≠ 0 → G ν = 0) : G ν₀ = 0 := by
  set a := (ν₀+μ).im
  have hp : Tendsto (fun t : ℝ => ν₀+I*t) (𝓝[>] 0) (𝓝 ν₀) := by
    have : Tendsto (fun t : ℝ => ν₀+I*t) (𝓝 0) (𝓝 (ν₀+I*((0:ℝ):ℂ))) :=
      ((continuous_const.add (continuous_const.mul continuous_ofReal)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, G (ν₀+I*t) = 0 := by
    have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, a+t ≠ 0 := by
      rcases le_or_gt 0 a with ha | ha
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); linarith
      · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < -a by linarith)] with t ht
        linarith [ht.2]
    filter_upwards [hne] with t ht
    exact h _ (by simpa [a, add_comm, add_left_comm, add_assoc] using ht)
  have h1 : Tendsto (fun t : ℝ => G (ν₀+I*t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  exact tendsto_nhds_unique (hG.tendsto.comp hp) h1

/-- Explicit derivative of the even quadratic solution. -/
theorem hasDerivAt_ferrersEven (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (ferrersEven ν μ) ((1-(x:ℂ)^2)^(-μ/2)*(μ*x/(1-(x:ℂ)^2)*
      regularizedGaussHypergeometric (-(ν+μ)/2) ((ν-μ+1)/2) (1/2)
          ((x:ℂ)^2)+2*x*((-(ν+μ)/2)*((ν-μ+1)/2)*
      regularizedGaussHypergeometric (-(ν+μ)/2+1) ((ν-μ+1)/2+1) (1/2+1) ((x:ℂ)^2)))) x := by
  have h := (quadratic_gauss_gauge_jets (-(ν+μ)/2) ((ν-μ+1)/2) (1/2) μ
    (ferrers_one_sub_sq_mem_slitPlane hx)).1.comp_ofReal
  beta_reduce at h
  rw [deriv_regularizedGaussHypergeometric _ _ _ (ferrers_sq_mem_cutPlane hx)] at h
  exact h

/-- Explicit derivative of the odd quadratic solution. -/
theorem hasDerivAt_ferrersOdd (ν μ : ℂ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (ferrersOdd ν μ)
        ((1-(x:ℂ)^2)^(-μ/2)*regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) ((x:ℂ)^2)+
      x*((1-(x:ℂ)^2)^(-μ/2)*(μ*x/(1-(x:ℂ)^2)*
      regularizedGaussHypergeometric ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2)
          ((x:ℂ)^2)+2*x*(((1-ν-μ)/2)*((ν-μ+2)/2)*
      regularizedGaussHypergeometric ((1-ν-μ)/2+1) ((ν-μ+2)/2+1) (3/2+1) ((x:ℂ)^2))))) x := by
  have h := (quadratic_gauss_gauge_jets ((1-ν-μ)/2) ((ν-μ+2)/2) (3/2) μ
    (ferrers_one_sub_sq_mem_slitPlane hx)).1.comp_ofReal
  beta_reduce at h
  rw [deriv_regularizedGaussHypergeometric _ _ _ (ferrers_sq_mem_cutPlane hx)] at h
  exact ((hasDerivAt_id x).ofReal_comp.mul h).congr_deriv (by simp)

/-- The two Gamma numerators of `𝖰^μ_ν` are continuous at a regular degree. -/
theorem continuousAt_Gamma_ferrersQ {ν₀ μ : ℂ} (h : LegendreQRegular ν₀ μ) :
    ContinuousAt (fun ν => Gamma ((ν+μ+1)/2)) ν₀ ∧
        ContinuousAt (fun ν => Gamma ((ν+μ+2)/2)) ν₀ := by
  have h1 : ∀ m : ℕ, (ν₀+μ+1)/2 ≠ -m := fun m hm => h (2*m) (by push_cast; linear_combination 2*hm)
  have h2 : ∀ m : ℕ, (ν₀+μ+2)/2 ≠ -m := fun m hm =>
      h (2*m+1) (by push_cast; linear_combination 2*hm)
  exact ⟨ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ h1).continuousAt (by fun_prop),
    ContinuousAt.comp (g := Gamma) (differentiableAt_Gamma _ h2).continuousAt (by fun_prop)⟩

/-- `𝖰^μ_ν(x)` is continuous in the degree at a regular parameter. -/
theorem continuousAt_ferrersQ_degree {ν₀ μ : ℂ} (h : LegendreQRegular ν₀ μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ContinuousAt (fun ν => ferrersQ ν μ x) ν₀ := by
  obtain ⟨c1, c2⟩ := continuousAt_Gamma_ferrersQ h
  have hr1 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun ν : ℂ => (ν-μ+1)/2)).continuousAt (x := ν₀)
  have hr2 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun ν : ℂ => (ν-μ+2)/2)).continuousAt (x := ν₀)
  have hE : Continuous fun ν => ferrersEven ν μ x := continuous_const.mul
    (continuous_regularizedGaussHypergeometric_sq (by fun_prop) (by fun_prop) (by fun_prop) hx)
  have hO : Continuous fun ν => ferrersOdd ν μ x := continuous_const.mul (continuous_const.mul
    (continuous_regularizedGaussHypergeometric_sq (by fun_prop) (by fun_prop) (by fun_prop) hx))
  have hs : Continuous fun ν : ℂ => sin ((ν+μ)*π/2) := by fun_prop
  have hc : Continuous fun ν : ℂ => cos ((ν+μ)*π/2) := by fun_prop
  simp only [ferrersQ_even_odd]
  exact continuousAt_const.mul ((((hs.continuousAt.neg.mul c1).mul hr2).mul hE.continuousAt).add
    (((hc.continuousAt.mul c2).mul hr1).mul hO.continuousAt))

/-- `d𝖰^μ_ν/dx` is continuous in the degree at a regular parameter. -/
theorem continuousAt_deriv_ferrersQ_degree {ν₀ μ : ℂ} (h : LegendreQRegular ν₀ μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ContinuousAt (fun ν => deriv (ferrersQ ν μ) x) ν₀ := by
  obtain ⟨c1, c2⟩ := continuousAt_Gamma_ferrersQ h
  have hr1 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun ν : ℂ => (ν-μ+1)/2)).continuousAt (x := ν₀)
  have hr2 := (continuous_recip_Gamma.comp
      (by fun_prop : Continuous fun ν : ℂ => (ν-μ+2)/2)).continuousAt (x := ν₀)
  have hd : ∀ ν, deriv (ferrersQ ν μ) x =
      2^μ*π/2*(-sin ((ν+μ)*π/2)*Gamma ((ν+μ+1)/2)*(Gamma ((ν-μ+2)/2))⁻¹)*
      deriv (ferrersEven ν μ) x + 2^μ*π/2*(cos ((ν+μ)*π/2)*Gamma ((ν+μ+2)/2)*(Gamma ((ν-μ+1)/2))⁻¹)*
      deriv (ferrersOdd ν μ) x := by
    intro ν
    have hev := (ferrersQ_eqOn_even_odd ν μ).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)
    rw [hev.deriv_eq]
    exact ((((hasDerivAt_ferrersEven ν μ hx).const_mul _).add
      ((hasDerivAt_ferrersOdd ν μ hx).const_mul _))).deriv.trans
      (by rw [(hasDerivAt_ferrersEven ν μ hx).deriv, (hasDerivAt_ferrersOdd ν μ hx).deriv])
  simp only [hd, (hasDerivAt_ferrersEven _ μ hx).deriv, (hasDerivAt_ferrersOdd _ μ hx).deriv]
  have hF := fun (A B C : ℂ → ℂ) (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
      (hC : Differentiable ℂ C) =>
    (continuous_regularizedGaussHypergeometric_sq hA hB hC hx).continuousAt (x := ν₀)
  have hs : Continuous fun ν : ℂ => sin ((ν+μ)*π/2) := by fun_prop
  have hc : Continuous fun ν : ℂ => cos ((ν+μ)*π/2) := by fun_prop
  refine (continuousAt_const.mul (((hs.continuousAt.neg.mul c1).mul hr2))).mul ?_ |>.add
    ((continuousAt_const.mul ((hc.continuousAt.mul c2).mul hr1)).mul ?_)
  · exact continuousAt_const.mul
        ((continuousAt_const.mul (hF _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))).add
      (continuousAt_const.mul
          ((by fun_prop : Continuous fun ν : ℂ => (-(ν+μ)/2)*((ν-μ+1)/2)).continuousAt.mul
        (hF _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)))))
  · exact (continuousAt_const.mul (hF _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))).add
      (continuousAt_const.mul (continuousAt_const.mul ((continuousAt_const.mul
        (hF _ _ _ (by fun_prop) (by fun_prop) (by fun_prop))).add
      (continuousAt_const.mul
          ((by fun_prop : Continuous fun ν : ℂ => ((1-ν-μ)/2)*((ν-μ+2)/2)).continuousAt.mul
        (hF _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)))))))

/-- `𝖰^μ_ν` through `𝖯^μ_ν(±x)` (DLMF 14.9.10 with `μ ↦ -μ`), needing only regular `ν+μ`. -/
theorem ferrersQ_reflection {ν μ : ℂ} (h : LegendreQRegular ν μ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    2/π*sin ((ν+μ)*π)*ferrersQ ν μ x = cos ((ν+μ)*π)*ferrersP ν μ x-ferrersP ν μ (-x) := by
  have pyth := sin_sq_add_cos_sq ((ν+μ)*π/2)
  have hP : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ferrersQ_even_odd, ferrersP_regular h hx, ferrersP_regular h (ferrers_neg_mem_Ioo hx),
      ferrersEven_neg,
    ferrersOdd_neg, sin_mul_pi_eq_two_mul_sin_mul_cos_half,
        cos_mul_pi_eq_two_mul_cos_half_sq_sub_one]
  generalize sin ((ν+μ)*π/2) = sb at pyth
  generalize cos ((ν+μ)*π/2) = cb at pyth
  field_simp
  linear_combination (-(2*cb*Gamma ((ν+μ+1)/2)*ferrersEven ν μ x*(Gamma ((ν-μ+2)/2))⁻¹))*pyth

/-- The reflection formula differentiated in `x`. -/
theorem ferrersQ_reflection_deriv {ν μ : ℂ} (h : LegendreQRegular ν μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    2/π*sin ((ν+μ)*π)*deriv (ferrersQ ν μ) x =
      cos ((ν+μ)*π)*deriv (ferrersP ν μ) x+deriv (ferrersP ν μ) (-x) := by
  have hPd : ∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt (ferrersP ν μ) (deriv (ferrersP ν μ) y) y := fun y hy =>
    (hasDerivAt_ferrersP_form (ν+1) (-ν) (1-μ) (μ/2) hy).differentiableAt.hasDerivAt
  have hev : (fun y => 2/π*sin ((ν+μ)*π)*ferrersQ ν μ y) =ᶠ[𝓝 x]
      (fun y => cos ((ν+μ)*π)*ferrersP ν μ y-ferrersP ν μ (-y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using ferrersQ_reflection h hy
  have hR : HasDerivAt (fun y => cos ((ν+μ)*π)*ferrersP ν μ y-ferrersP ν μ (-y))
      (cos ((ν+μ)*π)*deriv (ferrersP ν μ) x+deriv (ferrersP ν μ) (-x)) x := by
    have h2 := (hPd (-x) (ferrers_neg_mem_Ioo hx)).scomp x (hasDerivAt_neg x)
    refine (((hPd x hx).const_mul _).sub h2).congr_deriv ?_
    simp
  rw [← deriv_const_mul_field, hev.deriv_eq, hR.deriv]

/-- DLMF 14.10.1 for `𝖰`: when `ν+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `𝖰^{μ+2}_ν(x) + 2(μ+1) x
(1-x²)^{-1/2} 𝖰^{μ+1}_ν(x) + (ν-μ)(ν+μ+1) 𝖰^μ_ν(x) = 0`. -/
@[dlmf 14.10.E1]
theorem ferrersQ_order_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ)
    1) :
    ferrersQ ν (μ+2) x+2*(μ+1)*x*(1-x^2:ℂ)^(-1/2:ℂ)*ferrersQ ν (μ+1)
        x+(ν-μ)*(ν+μ+1)*ferrersQ ν μ x=0 := by
  have h1 : LegendreQRegular ν (μ+1) := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  have h2 : LegendreQRegular ν (μ+2) := fun n hn => h (n+2) (by push_cast; linear_combination hn)
  refine eq_zero_of_im_ne_zero (G := fun ν => ferrersQ ν (μ+2) x+2*(μ+1)*x*(1-x^2:ℂ)^(-1/2:ℂ)*
    ferrersQ ν (μ+1) x+(ν-μ)*(ν+μ+1)*ferrersQ ν μ x) (μ := μ) ?_ ?_
  · exact ((continuousAt_ferrersQ_degree h2 hx).add (continuousAt_const.mul
      (continuousAt_ferrersQ_degree h1 hx))).add
      ((by fun_prop : Continuous fun ν : ℂ => (ν-μ)*(ν+μ+1)).continuousAt.mul
        (continuousAt_ferrersQ_degree h hx))
  intro ν hν
  have hs := Complex.sin_mul_pi_ne_zero_of_im_ne_zero hν
  have r0 := ferrersQ_reflection (legendreQRegular_of_im_ne_zero hν) hx
  have r1 := ferrersQ_reflection (μ := μ+1)
      (legendreQRegular_of_im_ne_zero (by simpa [← add_assoc] using hν)) hx
  have r2 := ferrersQ_reflection (μ := μ+2)
      (legendreQRegular_of_im_ne_zero (by simpa [← add_assoc] using hν)) hx
  rw [show (ν+(μ+1))*π = (ν+μ)*π+π by ring, sin_add_pi, cos_add_pi] at r1
  rw [show (ν+(μ+2))*π = (ν+μ)*π+2*π by ring, sin_add_two_pi, cos_add_two_pi] at r2
  have pa := ferrersP_order_recurrence ν μ hx
  have pb := ferrersP_order_recurrence ν μ (ferrers_neg_mem_Ioo hx)
  push_cast at pb
  rw [neg_sq] at pb
  have hk : (2/π*sin ((ν+μ)*π)) ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs
  refine (mul_eq_zero.mp (?_ : (2/π*sin ((ν+μ)*π))*_ = 0)).resolve_left hk
  linear_combination r2 - 2*(μ+1)*x*(1-x^2:ℂ)^(-1/2:ℂ)*r1 + (ν-μ)*(ν+μ+1)*r0 +
    cos ((ν+μ)*π)*pa - pb

/-- DLMF 14.10.2 for `𝖰`: when `ν+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `(1-x²)^{1/2} 𝖰^{μ+1}_ν(x) -
(ν-μ+1) 𝖰^μ_{ν+1}(x) + (ν+μ+1) x 𝖰^μ_ν(x) = 0`. -/
@[dlmf 14.10.E2]
theorem ferrersQ_order_degree_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ} (hx : x ∈ Ioo
    (-1:ℝ) 1) :
    (1-x^2:ℂ)^(1/2:ℂ)*ferrersQ ν (μ+1) x-(ν-μ+1)*ferrersQ (ν+1) μ x+(ν+μ+1)*x*ferrersQ ν μ x=0 := by
  have h1 : LegendreQRegular ν (μ+1) := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  have h1' : LegendreQRegular (ν+1) μ := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  refine eq_zero_of_im_ne_zero
      (G := fun ν => (1-x^2:ℂ)^(1/2:ℂ)*ferrersQ ν (μ+1) x-(ν-μ+1)*ferrersQ (ν+1) μ x+
    (ν+μ+1)*x*ferrersQ ν μ x) (μ := μ) ?_ ?_
  · have c1 : ContinuousAt (fun ν => ferrersQ (ν+1) μ x) ν :=
      (continuousAt_ferrersQ_degree h1' hx).comp (f := fun ν => ν+1) (by fun_prop)
    exact ((continuousAt_const.mul (continuousAt_ferrersQ_degree h1 hx)).sub
      ((by fun_prop : Continuous fun ν : ℂ => ν-μ+1).continuousAt.mul c1)).add
      ((by fun_prop : Continuous fun ν : ℂ => (ν+μ+1)*x).continuousAt.mul
          (continuousAt_ferrersQ_degree h hx))
  intro ν hν
  have hs := Complex.sin_mul_pi_ne_zero_of_im_ne_zero hν
  have r0 := ferrersQ_reflection (legendreQRegular_of_im_ne_zero hν) hx
  have ra := ferrersQ_reflection (μ := μ+1)
      (legendreQRegular_of_im_ne_zero (by simpa [← add_assoc] using hν)) hx
  have rb := ferrersQ_reflection (ν := ν+1)
      (legendreQRegular_of_im_ne_zero (by simpa [add_right_comm] using hν)) hx
  rw [show (ν+(μ+1))*π = (ν+μ)*π+π by ring, sin_add_pi, cos_add_pi] at ra
  rw [show (ν+1+μ)*π = (ν+μ)*π+π by ring, sin_add_pi, cos_add_pi] at rb
  have pa := ferrersP_order_degree_recurrence ν μ hx
  have pb := ferrersP_order_degree_recurrence ν μ (ferrers_neg_mem_Ioo hx)
  push_cast at pb
  rw [neg_sq] at pb
  have hk : (2/π*sin ((ν+μ)*π)) ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs
  refine (mul_eq_zero.mp (?_ : (2/π*sin ((ν+μ)*π))*_ = 0)).resolve_left hk
  linear_combination -(1-x^2:ℂ)^(1/2:ℂ)*ra + (ν-μ+1)*rb + (ν+μ+1)*x*r0 + cos ((ν+μ)*π)*pa + pb

/-- DLMF 14.10.3 for `𝖰`: when `ν+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `(ν-μ+2) 𝖰^μ_{ν+2}(x) -
(2ν+3) x 𝖰^μ_{ν+1}(x) + (ν+μ+1) 𝖰^μ_ν(x) = 0`. -/
@[dlmf 14.10.E3]
theorem ferrersQ_degree_recurrence (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ)
    1) :
    (ν-μ+2)*ferrersQ (ν+2) μ x-(2*ν+3)*x*ferrersQ (ν+1) μ x+(ν+μ+1)*ferrersQ ν μ x=0 := by
  have h1 : LegendreQRegular (ν+1) μ := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  have h2 : LegendreQRegular (ν+2) μ := fun n hn => h (n+2) (by push_cast; linear_combination hn)
  refine eq_zero_of_im_ne_zero
      (G := fun ν => (ν-μ+2)*ferrersQ (ν+2) μ x-(2*ν+3)*x*ferrersQ (ν+1) μ x+
    (ν+μ+1)*ferrersQ ν μ x) (μ := μ) ?_ ?_
  · have c2 : ContinuousAt (fun ν => ferrersQ (ν+2) μ x) ν :=
      (continuousAt_ferrersQ_degree h2 hx).comp (f := fun ν => ν+2) (by fun_prop)
    have c1 : ContinuousAt (fun ν => ferrersQ (ν+1) μ x) ν :=
      (continuousAt_ferrersQ_degree h1 hx).comp (f := fun ν => ν+1) (by fun_prop)
    exact (((by fun_prop : Continuous fun ν : ℂ => ν-μ+2).continuousAt.mul c2).sub
      ((by fun_prop : Continuous fun ν : ℂ => (2*ν+3)*x).continuousAt.mul c1)).add
      ((by fun_prop : Continuous fun ν : ℂ => ν+μ+1).continuousAt.mul
          (continuousAt_ferrersQ_degree h hx))
  intro ν hν
  have hs := Complex.sin_mul_pi_ne_zero_of_im_ne_zero hν
  have r0 := ferrersQ_reflection (legendreQRegular_of_im_ne_zero hν) hx
  have r1 := ferrersQ_reflection (ν := ν+1)
      (legendreQRegular_of_im_ne_zero (by simpa [add_right_comm] using hν)) hx
  have r2 := ferrersQ_reflection (ν := ν+2)
      (legendreQRegular_of_im_ne_zero (by simpa [add_right_comm] using hν)) hx
  rw [show (ν+1+μ)*π = (ν+μ)*π+π by ring, sin_add_pi, cos_add_pi] at r1
  rw [show (ν+2+μ)*π = (ν+μ)*π+2*π by ring, sin_add_two_pi, cos_add_two_pi] at r2
  have pa := ferrersP_degree_recurrence ν μ hx
  have pb := ferrersP_degree_recurrence ν μ (ferrers_neg_mem_Ioo hx)
  push_cast at pb
  have hk : (2/π*sin ((ν+μ)*π)) ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs
  refine (mul_eq_zero.mp (?_ : (2/π*sin ((ν+μ)*π))*_ = 0)).resolve_left hk
  linear_combination (ν-μ+2)*r2 + (2*ν+3)*x*r1 + (ν+μ+1)*r0 + cos ((ν+μ)*π)*pa - pb

/-- DLMF 14.10.4 for `𝖰`: when `ν+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `(1-x²) d𝖰^μ_ν(x)/dx =
(μ-ν-1) 𝖰^μ_{ν+1}(x) + (ν+1) x 𝖰^μ_ν(x)`. -/
@[dlmf 14.10.E4]
theorem deriv_ferrersQ_recurrence_degree_add_one (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ} (hx :
    x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)*deriv (ferrersQ ν μ) x=(μ-ν-1)*ferrersQ (ν+1) μ x+(ν+1)*x*ferrersQ ν μ x := by
  have h1' : LegendreQRegular (ν+1) μ := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  rw [← sub_eq_zero]
  refine eq_zero_of_im_ne_zero
      (G := fun ν => (1-x^2:ℂ)*deriv (ferrersQ ν μ) x-((μ-ν-1)*ferrersQ (ν+1) μ x+
    (ν+1)*x*ferrersQ ν μ x)) (μ := μ) ?_ ?_
  · have c1 : ContinuousAt (fun ν => ferrersQ (ν+1) μ x) ν :=
      (continuousAt_ferrersQ_degree h1' hx).comp (f := fun ν => ν+1) (by fun_prop)
    exact (continuousAt_const.mul (continuousAt_deriv_ferrersQ_degree h hx)).sub
      (((by fun_prop : Continuous fun ν : ℂ => μ-ν-1).continuousAt.mul c1).add
      ((by fun_prop : Continuous fun ν : ℂ => (ν+1)*x).continuousAt.mul
          (continuousAt_ferrersQ_degree h hx)))
  intro ν hν
  have hs := Complex.sin_mul_pi_ne_zero_of_im_ne_zero hν
  have hr := legendreQRegular_of_im_ne_zero hν
  have r0 := ferrersQ_reflection hr hx
  have rd := ferrersQ_reflection_deriv hr hx
  have r1 := ferrersQ_reflection (ν := ν+1)
      (legendreQRegular_of_im_ne_zero (by simpa [add_right_comm] using hν)) hx
  rw [show (ν+1+μ)*π = (ν+μ)*π+π by ring, sin_add_pi, cos_add_pi] at r1
  have pa := deriv_ferrersP_recurrence_degree_add_one ν μ hx
  have pb := deriv_ferrersP_recurrence_degree_add_one ν μ (ferrers_neg_mem_Ioo hx)
  push_cast at pb
  rw [neg_sq] at pb
  have hk : (2/π*sin ((ν+μ)*π)) ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs
  refine (mul_eq_zero.mp (?_ : (2/π*sin ((ν+μ)*π))*_ = 0)).resolve_left hk
  linear_combination (1-x^2:ℂ)*rd + (μ-ν-1)*r1 - (ν+1)*x*r0 + cos ((ν+μ)*π)*pa + pb

/-- DLMF 14.10.5 for `𝖰`: when `ν-1+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `(1-x²) d𝖰^μ_ν(x)/dx =
(ν+μ) 𝖰^μ_{ν-1}(x) - ν x 𝖰^μ_ν(x)`. -/
@[dlmf 14.10.E5]
theorem deriv_ferrersQ_recurrence_degree_sub_one (ν μ : ℂ) (h : LegendreQRegular (ν-1) μ) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    (1-x^2:ℂ)*deriv (ferrersQ ν μ) x=(ν+μ)*ferrersQ (ν-1) μ x-ν*x*ferrersQ ν μ x := by
  have h0 : LegendreQRegular ν μ := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  rw [← sub_eq_zero]
  refine eq_zero_of_im_ne_zero
      (G := fun ν => (1-x^2:ℂ)*deriv (ferrersQ ν μ) x-((ν+μ)*ferrersQ (ν-1) μ x-
    ν*x*ferrersQ ν μ x)) (μ := μ) ?_ ?_
  · have c1 : ContinuousAt (fun ν => ferrersQ (ν-1) μ x) ν :=
      (continuousAt_ferrersQ_degree h hx).comp (f := fun ν => ν-1) (by fun_prop)
    exact (continuousAt_const.mul (continuousAt_deriv_ferrersQ_degree h0 hx)).sub
      (((by fun_prop : Continuous fun ν : ℂ => ν+μ).continuousAt.mul c1).sub
      ((by fun_prop : Continuous fun ν : ℂ => ν*x).continuousAt.mul
          (continuousAt_ferrersQ_degree h0 hx)))
  intro ν hν
  have hs := Complex.sin_mul_pi_ne_zero_of_im_ne_zero hν
  have hr := legendreQRegular_of_im_ne_zero hν
  have r0 := ferrersQ_reflection hr hx
  have rd := ferrersQ_reflection_deriv hr hx
  have r1 := ferrersQ_reflection (ν := ν-1)
      (legendreQRegular_of_im_ne_zero (by simpa [sub_add_eq_add_sub] using hν)) hx
  rw [show (ν-1+μ)*π = (ν+μ)*π-π by ring, sin_sub_pi, cos_sub_pi] at r1
  have pa := deriv_ferrersP_recurrence_degree_sub_one ν μ hx
  have pb := deriv_ferrersP_recurrence_degree_sub_one ν μ (ferrers_neg_mem_Ioo hx)
  push_cast at pb
  rw [neg_sq] at pb
  have hk : (2/π*sin ((ν+μ)*π)) ≠ 0 := mul_ne_zero (div_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero)) hs
  refine (mul_eq_zero.mp (?_ : (2/π*sin ((ν+μ)*π))*_ = 0)).resolve_left hk
  linear_combination (1-x^2:ℂ)*rd + (ν+μ)*r1 + ν*x*r0 + cos ((ν+μ)*π)*pa + pb

/-- The Casoratian identity away from the exceptional value `μ = ν+1`. -/
theorem ferrersP_ferrersQ_degree_cross_product_of_ne_zero (ν μ : ℂ) (h : LegendreQRegular ν μ) (hd :
    ν-μ+1 ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersP (ν+1) μ x*ferrersQ ν μ x-ferrersP ν μ x*ferrersQ (ν+1) μ x=Gamma
        (ν+μ+1)/Gamma (ν-μ+2) := by
  have hP := deriv_ferrersP_recurrence_degree_add_one ν μ hx
  have hQ := deriv_ferrersQ_recurrence_degree_add_one ν μ h hx
  have hW := wronskian_ferrersP_ferrersQ ν μ h hx
  have hne := slitPlane_ne_zero (ferrers_one_sub_sq_mem_slitPlane hx)
  unfold ODE.wronskian at hW
  rw [show ν-μ+2 = (ν-μ+1)+1 by ring, Gamma_add_one _ hd]
  have key : (ν-μ+1)*(ferrersP (ν+1) μ x*ferrersQ ν μ x-ferrersP ν μ x*ferrersQ (ν+1) μ x) =
      Gamma (ν+μ+1)/Gamma (ν-μ+1) := by
    have : (1-(x:ℂ)^2)*(Gamma (ν+μ+1)/(Gamma (ν-μ+1)*(1-(x:ℂ)^2))) =
        Gamma (ν+μ+1)/Gamma (ν-μ+1) := by
      field_simp
    rw [← this, ← hW]
    linear_combination ferrersQ ν μ x*hP - ferrersP ν μ x*hQ
  rw [show Gamma (ν+μ+1)/((ν-μ+1)*Gamma (ν-μ+1)) = (Gamma (ν+μ+1)/Gamma (ν-μ+1))/(ν-μ+1) by
    rw [div_div, mul_comm], ← key]
  field_simp

/-- DLMF 14.2.5: when `ν+μ ∉ {-1,-2,…}` and for `-1 < x < 1`, `𝖯^μ_{ν+1}(x) 𝖰^μ_ν(x) - 𝖯^μ_ν(x)
𝖰^μ_{ν+1}(x) = Γ(ν+μ+1)/Γ(ν-μ+2)`. -/
@[dlmf 14.2.E5]
theorem ferrersP_ferrersQ_degree_cross_product (ν μ : ℂ) (h : LegendreQRegular ν μ) {x : ℝ} (hx : x
    ∈ Ioo (-1:ℝ) 1) :
    ferrersP (ν+1) μ x*ferrersQ ν μ x-ferrersP ν μ x*ferrersQ (ν+1) μ x=Gamma
        (ν+μ+1)/Gamma (ν-μ+2) := by
  by_cases hd : ν-μ+1 = 0
  swap
  · exact ferrersP_ferrersQ_degree_cross_product_of_ne_zero ν μ h hd hx
  have ht : ((1:ℂ)-x)/2 ∈ cutPlane := by
    rw [mem_cutPlane, show (1:ℂ) - (1-(x:ℂ))/2 = (((1+x)/2 : ℝ) : ℂ) by push_cast; ring]
    exact Or.inl (by simp only [ofReal_re]; linarith [hx.1])
  have hPc : Continuous fun v : ℂ => ferrersP v μ x := by
    unfold ferrersP
    exact continuous_const.mul
        (differentiable_regularizedGaussHypergeometric_comp (A := fun v => v+1) (B := fun v => -v)
      (C := fun _ => 1-μ) (by fun_prop) (by fun_prop) (by fun_prop) ht).continuous
  have h1 : LegendreQRegular (ν+1) μ := fun n hn => h (n+1) (by push_cast; linear_combination hn)
  have hQ0 := continuousAt_ferrersQ_degree h hx
  have hQ1 : ContinuousAt (fun v : ℂ => ferrersQ (v+1) μ x) ν :=
    ContinuousAt.comp (g := fun v => ferrersQ v μ x)
        (continuousAt_ferrersQ_degree h1 hx) (by fun_prop)
  have hG1 : ContinuousAt (fun v : ℂ => Gamma (v+μ+1)) ν :=
    ContinuousAt.comp (g := Gamma)
        (differentiableAt_Gamma _ (fun k hk => h k (by linear_combination hk))).continuousAt
      (by fun_prop)
  have hG2 : ContinuousAt (fun v : ℂ => (Gamma (v-μ+2))⁻¹) ν :=
    (continuous_recip_Gamma.comp (by fun_prop : Continuous fun v : ℂ => v-μ+2)).continuousAt
  set G : ℂ → ℂ := fun v => ferrersP (v+1) μ x*ferrersQ v μ x-ferrersP v μ x*ferrersQ (v+1) μ x
    - Gamma (v+μ+1)*(Gamma (v-μ+2))⁻¹
  have hGc : ContinuousAt G ν :=
    ((((hPc.comp (by fun_prop : Continuous fun v : ℂ => v+1)).continuousAt.mul hQ0).sub
      (hPc.continuousAt.mul hQ1)).sub (hG1.mul hG2))
  have hev : G =ᶠ[𝓝[≠] ν] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,
        eventually_affine_ne_neg_nat one_ne_zero (μ+1) ν] with v hv hr
    have hreg : LegendreQRegular v μ := fun n hn => hr n (by linear_combination hn)
    have hdv : v-μ+1 ≠ 0 := by
      intro h0; apply hv; show v = ν; linear_combination h0 - hd
    simp only [G]
    rw [ferrersP_ferrersQ_degree_cross_product_of_ne_zero v μ hreg hdv hx, div_eq_mul_inv, sub_self]
  have h0 : G ν = 0 := tendsto_nhds_unique (hGc.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hev.symm)
  simp only [G] at h0
  rw [div_eq_mul_inv]
  linear_combination h0

end DLMF.Legendre
