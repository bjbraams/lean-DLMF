/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Elementary.Basic.InverseTrigonometric
public import DLMF.Elementary.Basic.Trigonometric
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.Elementary.PathLifts

/-!
# Principal and general inverse trigonometric functions

This file defines the multivalued inverse trigonometric functions of a complex variable and
proves their path-integral characterization, and the logarithmic forms and cut values of the
principal branches (DLMF §4.23(i)–(v)). The principal branches, their cut planes, analyticity
and symmetry relations are in `DLMF.Elementary.Basic.InverseTrigonometric`.

## Main definitions

* `arcsinGeneral`, `arccosGeneral`, `arctanGeneral`, `arccscGeneral`, `arcsecGeneral`,
  `arccotGeneral`: the sets of all inverse values.
* `arcsinRightBank`, `arcsinLeftBank`, `arctanCutBank`: values on the two banks of the cuts
  (DLMF 4.23.20, 4.23.21, 4.23.27).

## Main results

* `arcsin_general_integral`, `arccos_general_integral`, `arctan_general_integral`: path-integral
  characterizations (DLMF 4.23.1–4.23.3).
* `arccsc_general_reciprocal`, `arcsec_general_reciprocal`, `arccot_general_reciprocal`:
  DLMF 4.23.4–4.23.6.
* `arcsin_right_cut_limit`, `arcsin_left_cut_limit`, `arccos_right_cut_limit`,
  `arccos_left_cut_limit`, `arctan_cut_limit`: cut values (DLMF 4.23.20–4.23.27).
* `arccos_principal_log`, `arctan_principal_log`: logarithmic forms (DLMF 4.23.22, 4.23.26).
* `sin_arcsin_principal`, `cos_arccos_principal`, `arcsin_general_values`: DLMF 4.23.28,
  4.23.29, 4.23.31.

## Implementation notes

Complex inverse functions use principal logarithms and square roots off their cuts; their two
boundary values are represented separately. General inverse values are sets, so identities
between multivalued functions retain every branch. Mathlib's complex sine and cosine fibers and
antiperiodicity give the inverse families; integer parity combines the two sine fibers without
discarding any branch or endpoint.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Polynomial

open scoped Real Topology Nat

namespace DLMF.Elementary

/-! ## Principal and general inverse functions, including cut banks -/

/-- The sign of the upper bank, or of the right bank for vertical cuts. -/
@[expose]
def trigBankSign (upper : Bool) : ℂ := if upper then 1 else -1

/-- The defining equation of `trigBankSign`. -/
theorem trigBankSign_def (upper : Bool) :
    trigBankSign upper = if upper then 1 else -1 := rfl

/-- General arcsine values, retaining every inverse image. -/
@[expose]
def arcsinGeneral (z : ℂ) : Set ℂ := {w | Complex.sin w=z}

/-- Membership in `arcsinGeneral`. -/
theorem mem_arcsinGeneral (z : ℂ) {w} :
    w ∈ arcsinGeneral z ↔ Complex.sin w=z := Iff.rfl

/-- General arccosine values, retaining every inverse image. -/
@[expose]
def arccosGeneral (z : ℂ) : Set ℂ := {w | Complex.cos w=z}

/-- Membership in `arccosGeneral`. -/
theorem mem_arccosGeneral (z : ℂ) {w} :
    w ∈ arccosGeneral z ↔ Complex.cos w=z := Iff.rfl

/-- General arctangent values; totalized tangent poles are excluded. -/
@[expose]
def arctanGeneral (z : ℂ) : Set ℂ := {w | Complex.cos w≠0 ∧ Complex.tan w=z}

/-- Membership in `arctanGeneral`. -/
theorem mem_arctanGeneral (z : ℂ) {w} :
    w ∈ arctanGeneral z ↔ Complex.cos w≠0 ∧ Complex.tan w=z := Iff.rfl

/-- General inverse cosecant values, excluding poles of cosecant. -/
@[expose]
def arccscGeneral (z : ℂ) : Set ℂ := {w | Complex.sin w≠0 ∧ csc w=z}

/-- Membership in `arccscGeneral`. -/
theorem mem_arccscGeneral (z : ℂ) {w} :
    w ∈ arccscGeneral z ↔ Complex.sin w≠0 ∧ csc w=z := Iff.rfl

/-- General inverse secant values, excluding poles of secant. -/
@[expose]
def arcsecGeneral (z : ℂ) : Set ℂ := {w | Complex.cos w≠0 ∧ sec w=z}

/-- Membership in `arcsecGeneral`. -/
theorem mem_arcsecGeneral (z : ℂ) {w} :
    w ∈ arcsecGeneral z ↔ Complex.cos w≠0 ∧ sec w=z := Iff.rfl

/-- General inverse cotangent values, excluding poles of cotangent. -/
@[expose]
def arccotGeneral (z : ℂ) : Set ℂ := {w | Complex.sin w≠0 ∧ Complex.cot w=z}

/-- Membership in `arccotGeneral`. -/
theorem mem_arccotGeneral (z : ℂ) {w} :
    w ∈ arccotGeneral z ↔ Complex.sin w≠0 ∧ Complex.cot w=z := Iff.rfl

/-- A path together with a continuously continued square root starting at +1. -/
@[expose]
def ArcsinLift (γ r : ℝ→ℂ) (z : ℂ) : Prop :=
  ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0=0 ∧ γ 1=z ∧ ContinuousOn r (Icc 0 1) ∧ r 0=1 ∧
    ∀ t∈Icc 0 1,r t≠0 ∧ (r t)^2=1-(γ t)^2

/-- The defining condition of `ArcsinLift`. -/
theorem arcsinLift_iff (γ r : ℝ→ℂ) (z : ℂ) :
    ArcsinLift γ r z ↔ ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0=0 ∧ γ 1=z ∧ ContinuousOn r (Icc 0 1) ∧ r
        0=1 ∧ ∀ t∈Icc 0 1,r t≠0 ∧ (r t)^2=1-(γ t)^2 := Iff.rfl

/-- DLMF 4.23.E1: arcsin general integral. -/
@[dlmf 4.23.E1]
theorem arcsin_general_integral {z w : ℂ} (hzp : z≠1) (hzm : z≠ -1) :
    w∈arcsinGeneral z ↔ ∃ γ r : ℝ→ℂ,ArcsinLift γ r z ∧
      (∫ t in (0:ℝ)..1,deriv γ t/r t)=w := by
  constructor
  · intro hw
    obtain ⟨hcd, hc, hint⟩ := arcsin_lift_exists hzp hzm hw
    refine ⟨_, fun t => Complex.cos (pathDetour w (pathDetourSign w) t),
      ⟨hcd, by simp, by simp only [pathDetour_one]; exact hw,
        (Complex.continuous_cos.comp (contDiff_pathDetour _ _).continuous).continuousOn,
        by simp, fun t ht => ⟨hc t ht, Complex.cos_sq' _⟩⟩, hint⟩
  · rintro ⟨γ, r, ⟨hγ, h0, h1, hr, hr0, hrr⟩, hint⟩
    exact hint ▸ (sin_of_arcsin_lift hγ h0 h1 hr hr0 hrr).2

/-- The integral from z to 1, normalized by the principal segment from zero to one. -/
@[dlmf 4.23.E2]
theorem arccos_general_integral {z w : ℂ} (hzp : z≠1) (hzm : z≠ -1) :
    w∈arccosGeneral z ↔ ∃ γ r : ℝ→ℂ,ArcsinLift γ r z ∧
      π/2-(∫ t in (0:ℝ)..1,deriv γ t/r t)=w := by
  have key := fun v => arcsin_general_integral (w := v) hzp hzm
  constructor
  · intro hw
    have hv : π / 2 - w ∈ arcsinGeneral z := by
      change Complex.sin _ = z
      rw [Complex.sin_pi_div_two_sub]; exact hw
    obtain ⟨γ, r, hl, hint⟩ := (key _).mp hv
    exact ⟨γ, r, hl, by rw [hint]; ring⟩
  · rintro ⟨γ, r, hl, hint⟩
    have hv := (key _).mpr ⟨γ, r, hl, rfl⟩
    change Complex.cos w = z
    rw [← hint, Complex.cos_pi_div_two_sub]; exact hv

/-- DLMF 4.23.E3: arctan general integral. Stronger than DLMF, which assumes `z ≠ ±i`. -/
@[dlmf 4.23.E3]
theorem arctan_general_integral' {z w : ℂ} :
    w∈arctanGeneral z ↔ ∃ γ : ℝ→ℂ,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0=0 ∧ γ 1=z ∧
      (∀ t∈Icc 0 1,γ t≠I ∧ γ t≠ -I) ∧
      (∫ t in (0:ℝ)..1,deriv γ t/(1+(γ t)^2))=w := by
  constructor
  · rintro ⟨hc, ht⟩
    obtain ⟨hcd, hI, hint⟩ := arctan_lift_exists hc
    exact ⟨_, hcd, by simp, by simpa using ht, hI, hint⟩
  · rintro ⟨γ, hγ, h0, h1, hI, hint⟩
    obtain ⟨-, hc, ht⟩ := tan_of_arctan_lift hγ h0 h1 hI
    exact hint ▸ ⟨hc, ht⟩

/-- DLMF 4.23.E3: arctan general integral. -/
@[dlmf 4.23.E3]
theorem arctan_general_integral {z w : ℂ} (_hzp : z≠I) (_hzm : z≠ -I) :
    w∈arctanGeneral z ↔ ∃ γ : ℝ→ℂ,
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0=0 ∧ γ 1=z ∧
      (∀ t∈Icc 0 1,γ t≠I ∧ γ t≠ -I) ∧
      (∫ t in (0:ℝ)..1,deriv γ t/(1+(γ t)^2))=w :=
  arctan_general_integral'

/-- DLMF 4.23.E4: arccsc general reciprocal. -/
@[dlmf 4.23.E4]
theorem arccsc_general_reciprocal {z : ℂ} (hz : z≠0) : arccscGeneral z=arcsinGeneral z⁻¹ := by
  ext w
  change (Complex.sin w≠0 ∧ (Complex.sin w)⁻¹=z) ↔ Complex.sin w=z⁻¹
  constructor
  · intro h
    have := congrArg Inv.inv h.2
    simpa using this
  · intro h
    exact ⟨by simpa [h] using inv_ne_zero hz,by simp [h]⟩

/-- DLMF 4.23.E5: arcsec general reciprocal. -/
@[dlmf 4.23.E5]
theorem arcsec_general_reciprocal {z : ℂ} (hz : z≠0) : arcsecGeneral z=arccosGeneral z⁻¹ := by
  ext w
  change (Complex.cos w≠0 ∧ (Complex.cos w)⁻¹=z) ↔ Complex.cos w=z⁻¹
  constructor
  · intro h
    have := congrArg Inv.inv h.2
    simpa using this
  · intro h
    exact ⟨by simpa [h] using inv_ne_zero hz,by simp [h]⟩

/-- DLMF 4.23.E6: arccot general reciprocal. -/
@[dlmf 4.23.E6]
theorem arccot_general_reciprocal {z : ℂ} (hz : z≠0) : arccotGeneral z=arctanGeneral z⁻¹ := by
  ext w
  change (Complex.sin w≠0 ∧ Complex.cot w=z) ↔ Complex.cos w≠0 ∧ Complex.tan w=z⁻¹
  rw [cot_eq_inv_tan]
  constructor
  · rintro ⟨hs,ht⟩
    have ht0 : Complex.tan w≠0 := by
      intro h
      apply hz
      simpa [h] using ht.symm
    refine ⟨?_,?_⟩
    · intro h; exact ht0 (by simp [Complex.tan,h])
    · simpa using congrArg Inv.inv ht
  · rintro ⟨hc,ht⟩
    refine ⟨?_,by simp [ht]⟩
    intro h
    have : (z⁻¹:ℂ)=0 := by simpa [Complex.tan,h] using ht.symm
    exact inv_ne_zero hz this

/-- Arcsine on either bank of the positive real cut. -/
@[expose,
  dlmf 4.23.E20]
def arcsinRightBank (upper : Bool) (x : ℝ) : ℂ :=
  π/2+trigBankSign upper*I*(Real.log (Real.sqrt (x^2-1)+x):ℂ)

/-- The defining equation of `arcsinRightBank`. -/
theorem arcsinRightBank_def (upper : Bool) (x : ℝ) :
    arcsinRightBank upper x = π/2+trigBankSign upper*I*(Real.log (Real.sqrt (x^2-1)+x):ℂ) := rfl

/-- Arcsine on either bank of the negative real cut. -/
@[expose,
  dlmf 4.23.E21]
def arcsinLeftBank (upper : Bool) (x : ℝ) : ℂ :=
  -π/2+trigBankSign upper*I*(Real.log (Real.sqrt (x^2-1)-x):ℂ)

/-- The defining equation of `arcsinLeftBank`. -/
theorem arcsinLeftBank_def (upper : Bool) (x : ℝ) :
    arcsinLeftBank upper x = -π/2+trigBankSign upper*I*(Real.log (Real.sqrt (x^2-1)-x):ℂ) := rfl

/-- The principal square root formula valid on the lower half-plane, extended continuously. -/
@[expose]
def sqrtLowerBank (w : ℂ) : ℂ := (Real.sqrt ((‖w‖ + w.re)/2) : ℂ) - I * Real.sqrt ((‖w‖ - w.re)/2)

/-- The defining equation of `sqrtLowerBank`. -/
theorem sqrtLowerBank_def (w : ℂ) :
    sqrtLowerBank w = (Real.sqrt ((‖w‖ + w.re)/2) : ℂ) - I * Real.sqrt ((‖w‖ - w.re)/2) := rfl

/-- The principal square root formula valid on the closed upper half-plane. -/
@[expose]
def sqrtUpperBank (w : ℂ) : ℂ := (Real.sqrt ((‖w‖ + w.re)/2) : ℂ) + I * Real.sqrt ((‖w‖ - w.re)/2)

/-- The defining equation of `sqrtUpperBank`. -/
theorem sqrtUpperBank_def (w : ℂ) :
    sqrtUpperBank w = (Real.sqrt ((‖w‖ + w.re)/2) : ℂ) + I * Real.sqrt ((‖w‖ - w.re)/2) := rfl

/-- On the lower half-plane the principal root is `sqrtLowerBank`. -/
private lemma sqrt_eq_sqrtLowerBank {w : ℂ} (h : w.im < 0) : Complex.sqrt w = sqrtLowerBank w := by
  rw [Complex.sqrt_eq_real_add_ite, sqrtLowerBank,
      ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr h))]; ring

/-- On the closed upper half-plane the principal root is `sqrtUpperBank`. -/
lemma sqrt_eq_sqrtUpperBank {w : ℂ} (h : 0 ≤ w.im) : Complex.sqrt w = sqrtUpperBank w := by
  rw [Complex.sqrt_eq_real_add_ite, sqrtUpperBank, ite_eq_left_of_eq_true _ _ (eq_true h)]; ring

/-- The lower-bank root formula is continuous. -/
private lemma continuous_sqrtLowerBank : Continuous sqrtLowerBank := by
  unfold sqrtLowerBank; fun_prop

/-- The upper-bank root formula is continuous. -/
lemma continuous_sqrtUpperBank : Continuous sqrtUpperBank := by
  unfold sqrtUpperBank; fun_prop

/-- Lower-bank root of a nonpositive real. -/
private lemma sqrtLowerBank_neg_ofReal {t : ℝ} (ht : 0 ≤ t) : sqrtLowerBank (-(t:ℂ)) = -I *
    Real.sqrt t := by
  simp [sqrtLowerBank, abs_of_nonneg ht]

/-- Upper-bank root of a nonpositive real. -/
lemma sqrtUpperBank_neg_ofReal {t : ℝ} (ht : 0 ≤ t) : sqrtUpperBank (-(t:ℂ)) = I * Real.sqrt t := by
  simp [sqrtUpperBank, abs_of_nonneg ht]

/-- Logarithm of a point on the positive imaginary axis. -/
lemma log_I_mul_ofReal_of_pos {s : ℝ} (hs : 0 < s) :
    Complex.log (I * s) = Real.log s + π/2 * I := by
  apply Complex.ext
  · simp [Complex.log_re, abs_of_pos hs]
  · simp [Complex.log_im, mul_comm I, Complex.arg_real_mul _ hs]

/-- Logarithm of a point on the negative imaginary axis. -/
private lemma log_I_mul_ofReal_of_neg {s : ℝ} (hs : s < 0) :
    Complex.log (I * s) = Real.log (-s) - π/2 * I := by
  have he : I * (s:ℂ) = ((-s:ℝ):ℂ) * (-I) := by push_cast; ring
  apply Complex.ext
  · simp [Complex.log_re, abs_of_neg hs]
  · rw [he, Complex.log_im, Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]; simp

/-- Arcsine limits along a bank where the square root follows a continuous formula. -/
private lemma tendsto_arcsinPrincipal_of_sqrt_eventuallyEq {x : ℝ} {T : Set ℂ} {G : ℂ → ℂ}
    (hG : Continuous G)
    (hev : ∀ᶠ z in 𝓝[T] (x:ℂ), Complex.sqrt (1 - z^2) = G (1 - z^2))
    (hP : G (1 - (x:ℂ)^2) + I*x ∈ Complex.slitPlane) :
    Tendsto arcsinPrincipal (𝓝[T] (x:ℂ)) (𝓝 (-I * Complex.log (G (1 - (x:ℂ)^2) + I*x))) := by
  have hc : ContinuousAt (fun z : ℂ => -I * Complex.log (G (1 - z^2) + I*z)) (x:ℂ) := by
    apply ContinuousAt.mul continuousAt_const
    exact (((hG.comp (by fun_prop : Continuous fun z : ℂ => 1 - z^2)).add
      (by fun_prop : Continuous fun z : ℂ => I*z)).continuousAt).clog hP
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with z hz
  simp only [arcsinPrincipal, hz]

/-- Imaginary part of `1 - z^2`. -/
private lemma im_one_sub_sq (z : ℂ) : (1 - z^2).im = -(2 * z.re * z.im) := by
  simp [pow_two, Complex.mul_im]; ring

/-- `1 - x^2` as the negative of a real number. -/
lemma one_sub_ofReal_sq_eq_neg (x : ℝ) : (1:ℂ) - (x:ℂ)^2 = -((x^2 - 1 : ℝ) : ℂ) := by
  push_cast; ring

/-- DLMF 4.23.E20: arcsin right cut limit. -/
@[dlmf 4.23.E20]
theorem arcsin_right_cut_limit {x : ℝ} (hx : 1≤x) (upper : Bool) :
    Tendsto arcsinPrincipal (𝓝[{z : ℂ | if upper then 0<z.im else z.im<0}] (x:ℂ))
      (𝓝 (arcsinRightBank upper x)) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 ≤ x^2 - 1 := by nlinarith
  set r := Real.sqrt (x^2 - 1) with hr
  have hrx : r < x + 1 := by
    rw [hr, Real.sqrt_lt' (by linarith)]; nlinarith
  have hrr : r * r = x^2 - 1 := Real.mul_self_sqrt hr0
  have hxr : 0 < x - r := by
    rw [hr, sub_pos, Real.sqrt_lt' hx0]; linarith
  have hxr' : 0 < x + r := by positivity
  have hprod : (x - r) * (x + r) = 1 := by nlinarith
  have hlog : Real.log (x - r) = -Real.log (r + x) := by
    have : x - r = (r + x)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linarith [hprod])
    rw [this, Real.log_inv]
  have hre : ∀ᶠ z in 𝓝 (x:ℂ), 0 < z.re :=
    (Complex.continuous_re.tendsto (x:ℂ)).eventually (lt_mem_nhds (by simpa using hx0))
  cases upper
  · -- lower bank: im z < 0, so im (1 - z^2) > 0
    have hev : ∀ᶠ z in 𝓝[{z : ℂ | if false = true then 0<z.im else z.im<0}] (x:ℂ),
        Complex.sqrt (1 - z^2) = sqrtUpperBank (1 - z^2) := by
      filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with z hz hzT
      simp only [Bool.false_eq_true, ite_false] at hzT
      apply sqrt_eq_sqrtUpperBank
      rw [im_one_sub_sq]; nlinarith
    have hP : sqrtUpperBank (1 - (x:ℂ)^2) + I*x = I * ((x + r : ℝ):ℂ) := by
      rw [one_sub_ofReal_sq_eq_neg, sqrtUpperBank_neg_ofReal hr0]; push_cast; ring
    have h := tendsto_arcsinPrincipal_of_sqrt_eventuallyEq continuous_sqrtUpperBank hev
      (by rw [hP]; exact Or.inr (by simp; linarith))
    rw [hP, log_I_mul_ofReal_of_pos hxr'] at h
    convert h using 2
    simp only [arcsinRightBank, trigBankSign, Bool.false_eq_true, ite_false]
    rw [add_comm r x]
    linear_combination ((π:ℂ)/2)*Complex.I_sq
  · have hev : ∀ᶠ z in 𝓝[{z : ℂ | if true = true then 0<z.im else z.im<0}] (x:ℂ),
        Complex.sqrt (1 - z^2) = sqrtLowerBank (1 - z^2) := by
      filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with z hz hzT
      simp only [ite_true] at hzT
      apply sqrt_eq_sqrtLowerBank
      rw [im_one_sub_sq]; nlinarith
    have hP : sqrtLowerBank (1 - (x:ℂ)^2) + I*x = I * ((x - r : ℝ):ℂ) := by
      rw [one_sub_ofReal_sq_eq_neg, sqrtLowerBank_neg_ofReal hr0]; push_cast; ring
    have h := tendsto_arcsinPrincipal_of_sqrt_eventuallyEq continuous_sqrtLowerBank hev
      (by rw [hP]; exact Or.inr (by simp; linarith))
    rw [hP, log_I_mul_ofReal_of_pos hxr, hlog] at h
    convert h using 2
    simp only [arcsinRightBank, trigBankSign, ite_true]
    push_cast
    linear_combination ((π:ℂ)/2)*Complex.I_sq

/-- DLMF 4.23.E21: arcsin left cut limit. -/
@[dlmf 4.23.E21]
theorem arcsin_left_cut_limit {x : ℝ} (hx : x≤ -1) (upper : Bool) :
    Tendsto arcsinPrincipal (𝓝[{z : ℂ | if upper then 0<z.im else z.im<0}] (x:ℂ))
      (𝓝 (arcsinLeftBank upper x)) := by
  have hx0 : x < 0 := by linarith
  have hr0 : 0 ≤ x^2 - 1 := by nlinarith
  set r := Real.sqrt (x^2 - 1) with hr
  have hrr : r * r = x^2 - 1 := Real.mul_self_sqrt hr0
  have hrn : 0 ≤ r := Real.sqrt_nonneg _
  have hxr : x + r < 0 := by
    have : r < -x := by rw [hr, Real.sqrt_lt' (by linarith)]; nlinarith
    linarith
  have hxr' : x - r < 0 := by linarith
  have hlog : Real.log (-(x + r)) = -Real.log (r - x) := by
    have : -(x + r) = (r - x)⁻¹ := eq_inv_of_mul_eq_one_left (by nlinarith [hrr])
    rw [this, Real.log_inv]
  have hre : ∀ᶠ z in 𝓝 (x:ℂ), z.re < 0 :=
    (Complex.continuous_re.tendsto (x:ℂ)).eventually (gt_mem_nhds (by simpa using hx0))
  cases upper
  · have hev : ∀ᶠ z in 𝓝[{z : ℂ | if false = true then 0<z.im else z.im<0}] (x:ℂ),
        Complex.sqrt (1 - z^2) = sqrtLowerBank (1 - z^2) := by
      filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with z hz hzT
      simp only [Bool.false_eq_true, ite_false] at hzT
      apply sqrt_eq_sqrtLowerBank
      rw [im_one_sub_sq]; nlinarith
    have hP : sqrtLowerBank (1 - (x:ℂ)^2) + I*x = I * ((x - r : ℝ):ℂ) := by
      rw [one_sub_ofReal_sq_eq_neg, sqrtLowerBank_neg_ofReal hr0]; push_cast; ring
    have h := tendsto_arcsinPrincipal_of_sqrt_eventuallyEq continuous_sqrtLowerBank hev
      (by rw [hP]; exact Or.inr (by simp; linarith))
    rw [hP, log_I_mul_ofReal_of_neg hxr', show -(x - r) = r - x by ring] at h
    convert h using 2
    simp only [arcsinLeftBank, trigBankSign, Bool.false_eq_true, ite_false]
    linear_combination (-(π:ℂ)/2)*Complex.I_sq
  · have hev : ∀ᶠ z in 𝓝[{z : ℂ | if true = true then 0<z.im else z.im<0}] (x:ℂ),
        Complex.sqrt (1 - z^2) = sqrtUpperBank (1 - z^2) := by
      filter_upwards [nhdsWithin_le_nhds hre, self_mem_nhdsWithin] with z hz hzT
      simp only [ite_true] at hzT
      apply sqrt_eq_sqrtUpperBank
      rw [im_one_sub_sq]; nlinarith
    have hP : sqrtUpperBank (1 - (x:ℂ)^2) + I*x = I * ((x + r : ℝ):ℂ) := by
      rw [one_sub_ofReal_sq_eq_neg, sqrtUpperBank_neg_ofReal hr0]; push_cast; ring
    have h := tendsto_arcsinPrincipal_of_sqrt_eventuallyEq continuous_sqrtUpperBank hev
      (by rw [hP]; exact Or.inr (by simp; linarith))
    rw [hP, log_I_mul_ofReal_of_neg hxr, hlog] at h
    convert h using 2
    simp only [arcsinLeftBank, trigBankSign, ite_true]
    push_cast
    linear_combination (-(π:ℂ)/2)*Complex.I_sq

/-- DLMF 4.23.E22: arccos principal log. -/
@[dlmf 4.23.E22]
theorem arccos_principal_log (z : ℂ) :
    arccosPrincipal z=π/2+I*Complex.log (Complex.sqrt (1-z^2)+I*z) := by
  unfold arccosPrincipal arcsinPrincipal; ring

/-- DLMF 4.23.E24: arccos right cut limit. -/
@[dlmf 4.23.E24]
theorem arccos_right_cut_limit {x : ℝ} (hx : 1≤x) (upper : Bool) :
    Tendsto arccosPrincipal (𝓝[{z : ℂ | if upper then 0<z.im else z.im<0}] (x:ℂ))
      (𝓝 (π/2-arcsinRightBank upper x)) := by
  exact (arcsin_right_cut_limit hx upper).const_sub ((π:ℂ)/2)

/-- DLMF 4.23.E25: arccos left cut limit. -/
@[dlmf 4.23.E25]
theorem arccos_left_cut_limit {x : ℝ} (hx : x≤ -1) (upper : Bool) :
    Tendsto arccosPrincipal (𝓝[{z : ℂ | if upper then 0<z.im else z.im<0}] (x:ℂ))
      (𝓝 (π/2-arcsinLeftBank upper x)) := by
  exact (arcsin_left_cut_limit hx upper).const_sub ((π:ℂ)/2)

/-- DLMF 4.23.E26: arctan principal log. -/
@[dlmf 4.23.E26]
theorem arctan_principal_log {z : ℂ} (hz : z∈arctanCutPlane) :
    Complex.arctan z=I/2*Complex.log ((I+z)/(I-z)) := by
  have hs := Trigonometric.arctan_quotient_slit hz
  have hv : (I+z)/(I-z) = ((1+z*I)/(1-z*I))⁻¹ := by
    rw [inv_div, show (1-z*I) = (-I)*(I+z) by linear_combination Complex.I_sq,
      show (1+z*I) = (-I)*(I-z) by linear_combination Complex.I_sq,
      mul_div_mul_left _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
  rw [hv, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hs), Complex.arctan]
  ring

/-- Arctangent bank values on the two exterior imaginary cuts. -/
@[expose,
  dlmf 4.23.E27]
def arctanCutBank (right : Bool) (y : ℝ) : ℂ :=
  trigBankSign right*π/2+I/2*(Real.log ((y+1)/(y-1)):ℂ)

/-- The defining equation of `arctanCutBank`. -/
theorem arctanCutBank_def (right : Bool) (y : ℝ) :
    arctanCutBank right y = trigBankSign right*π/2+I/2*(Real.log ((y+1)/(y-1)):ℂ) := rfl

/-- Imaginary part of the arctangent logarithm argument. -/
private lemma im_one_add_mul_I_div_one_sub_mul_I (z : ℂ) :
    ((1+z*I)/(1-z*I)).im=(2*z.re)/((1+z.im)^2+z.re^2) := by
  simp [Complex.div_im,Complex.normSq]
  ring

/-- DLMF 4.23.E27: arctan cut limit. -/
@[dlmf 4.23.E27]
theorem arctan_cut_limit {y : ℝ} (hy : 1< |y|) (right : Bool) :
    Tendsto Complex.arctan (𝓝[{z : ℂ | if right then 0<z.re else z.re<0}] ((y:ℂ)*I))
      (𝓝 (arctanCutBank right y)) := by
  have hy1 : y + 1 ≠ 0 := by
    intro h; rw [show y = -1 by linarith] at hy; norm_num at hy
  have hym : y - 1 ≠ 0 := by
    intro h; rw [show y = 1 by linarith] at hy; norm_num at hy
  have hden : (1:ℂ) - (y:ℂ)*I*I ≠ 0 := by
    rw [mul_assoc, Complex.I_mul_I]
    exact_mod_cast (show (1:ℝ) - y * -1 ≠ 0 by intro h; apply hy1; linarith)
  set w0 : ℂ := (1+(y:ℂ)*I*I)/(1-(y:ℂ)*I*I) with hw0
  have hw0r : w0 = (((1 - y)/(1 + y) : ℝ) : ℂ) := by
    rw [hw0, mul_assoc, Complex.I_mul_I]; push_cast; ring_nf
  have hneg : (1 - y)/(1 + y) < 0 := by
    rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; norm_num at hy) with h | h
    · have : y < -1 := by rw [abs_of_neg h] at hy; linarith
      exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    · have : 1 < y := by rw [abs_of_pos h] at hy; linarith
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hw0re : w0.re < 0 := by rw [hw0r, Complex.ofReal_re]; exact hneg
  have hw0im : w0.im = 0 := by rw [hw0r, Complex.ofReal_im]
  have hnorm : Real.log ‖w0‖ = -Real.log ((y+1)/(y-1)) := by
    rw [hw0r, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← Real.log_inv, inv_div,
      ← neg_div, neg_sub, add_comm 1 y]
  have hcont : ContinuousAt (fun z : ℂ => (1+z*I)/(1-z*I)) ((y:ℂ)*I) :=
    ((by fun_prop : Continuous fun z : ℂ => 1+z*I).continuousAt).div
      ((by fun_prop : Continuous fun z : ℂ => 1-z*I).continuousAt) hden
  have hD : ∀ z : ℂ, z.re ≠ 0 → 0 < (1+z.im)^2+z.re^2 := fun z hz =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  cases right
  · have hw : Tendsto (fun z : ℂ => (1+z*I)/(1-z*I))
        (𝓝[{z : ℂ | if false = true then 0<z.re else z.re<0}] ((y:ℂ)*I))
        (𝓝[{z : ℂ | z.im < 0}] w0) := by
      apply tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z.re < 0 := by simpa using hz
      show ((1+z*I)/(1-z*I)).im < 0
      rw [im_one_add_mul_I_div_one_sub_mul_I]
      exact div_neg_of_neg_of_pos (by linarith) (hD z hz'.ne)
    have h := ((Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hw0re hw0im).comp
      hw).const_mul (-I/2)
    have h' : Tendsto Complex.arctan _ (𝓝 (-I/2 * (Real.log ‖w0‖ - π * I))) := h
    convert h' using 2
    simp only [arctanCutBank, trigBankSign, Bool.false_eq_true, ite_false, hnorm]
    push_cast
    linear_combination (-(π:ℂ)/2)*Complex.I_sq
  · have hw : Tendsto (fun z : ℂ => (1+z*I)/(1-z*I))
        (𝓝[{z : ℂ | if true = true then 0<z.re else z.re<0}] ((y:ℂ)*I))
        (𝓝[{z : ℂ | 0 ≤ z.im}] w0) := by
      apply tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : 0 < z.re := by simpa using hz
      show 0 ≤ ((1+z*I)/(1-z*I)).im
      rw [im_one_add_mul_I_div_one_sub_mul_I]
      exact (div_pos (by linarith) (hD z hz'.ne')).le
    have h := ((Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hw0re hw0im).comp
      hw).const_mul (-I/2)
    have h' : Tendsto Complex.arctan _ (𝓝 (-I/2 * (Real.log ‖w0‖ + π * I))) := h
    convert h' using 2
    simp only [arctanCutBank, trigBankSign, ite_true, hnorm]
    push_cast
    linear_combination ((π:ℂ)/2)*Complex.I_sq

/-- DLMF 4.23.iv: reciprocal reverses real cut bank. -/
@[dlmf 4.23.iv]
theorem reciprocal_reverses_real_cut_bank {x : ℝ} (hx : x≠0) :
    Tendsto (fun y : ℝ => ((x:ℂ)+I*y)⁻¹) (𝓝[>] 0) (𝓝 ((x:ℂ)⁻¹)) ∧
    ∀ y : ℝ,0<y→(((x:ℂ)+I*y)⁻¹).im<0 := by
  constructor
  · have hc : ContinuousAt (fun y : ℝ => ((x:ℂ)+I*y)⁻¹) 0 := by
      apply ContinuousAt.inv₀ (by fun_prop)
      simpa using hx
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  · intro y hy
    rw [Complex.inv_im]
    have : 0 < Complex.normSq ((x:ℂ)+I*y) := by
      rw [Complex.normSq_pos]; intro h; have := congrArg Complex.re h; simp at this; exact hx this
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    have h2 : (0:ℝ) < (0 * y + 1 * y) := by linarith
    rw [neg_div]
    simpa [zero_add] using div_pos (by linarith : (0:ℝ) < 0 + (0 * 0 + 1 * y)) this

/-- DLMF 4.23.E28: sin arcsin principal. -/
@[dlmf 4.23.E28]
theorem sin_arcsin_principal (z : ℂ) : Complex.sin (arcsinPrincipal z)=z := by
  let w:=Complex.sqrt (1-z^2)+I*z
  have hw:w≠0 := Trigonometric.arcsin_log_arg_ne z
  have hp:w*(Complex.sqrt (1-z^2)-I*z)=1 := Trigonometric.arcsin_product z
  have hi:w⁻¹=Complex.sqrt (1-z^2)-I*z := by
    apply (mul_left_cancel₀ hw)
    rw [mul_inv_cancel₀ hw,hp]
  have he:Complex.exp (arcsinPrincipal z*I)=w := by
    rw [arcsinPrincipal,
        show -I*Complex.log w*I=Complex.log w by linear_combination -Complex.log w*Complex.I_sq]
    exact Complex.exp_log hw
  have hn:Complex.exp (-(arcsinPrincipal z)*I)=w⁻¹ := by
    rw [neg_mul,Complex.exp_neg,he]
  rw [Complex.sin,he,hn,hi]
  dsimp [w]
  linear_combination -z*Complex.I_sq

/-- DLMF 4.23.E29: cos arccos principal. -/
@[dlmf 4.23.E29]
theorem cos_arccos_principal (z : ℂ) : Complex.cos (arccosPrincipal z)=z := by
  rw [arccosPrincipal,Complex.cos_pi_div_two_sub,sin_arcsin_principal]

/-- Mathlib gives the two sine fibers separately; this combines them using integer parity. -/
private lemma Trigonometric.sine_fiber_forms (A w : ℂ) :
    (∃ k : ℤ,w=2*k*π+A ∨ w=(2*k+1)*π-A) ↔
      ∃ k : ℤ,w=(-1:ℂ)^k*A+k*π := by
  constructor
  · rintro ⟨k,hk|hk⟩
    · have he:Even (2*k:ℤ) := ⟨k,by ring⟩
      refine ⟨2*k,?_⟩
      rw [he.neg_one_zpow]
      push_cast
      linear_combination hk
    · have ho:Odd (2*k+1:ℤ) := ⟨k,by ring⟩
      refine ⟨2*k+1,?_⟩
      rw [ho.neg_one_zpow]
      push_cast
      linear_combination hk
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk|hk⟩:=Int.even_or_odd' n
    · have he:Even (2*k:ℤ) := ⟨k,by ring⟩
      rw [hk,he.neg_one_zpow] at hn
      refine ⟨k,Or.inl ?_⟩
      push_cast at hn
      linear_combination hn
    · have ho:Odd (2*k+1:ℤ) := ⟨k,by ring⟩
      rw [hk,ho.neg_one_zpow] at hn
      refine ⟨k,Or.inr ?_⟩
      push_cast at hn
      linear_combination hn

/-- DLMF 4.23.E31: arcsin general values. -/
@[dlmf 4.23.E31]
theorem arcsin_general_values (z w : ℂ) :
    w∈arcsinGeneral z ↔ ∃ k : ℤ,w=(-1:ℂ)^k*arcsinPrincipal z+k*π := by
  change Complex.sin w=z ↔ _
  have hb:=sin_arcsin_principal z
  constructor
  · intro h
    exact (Trigonometric.sine_fiber_forms _ _).mp (Complex.sin_eq_sin_iff.mp (hb.trans h.symm))
  · intro h
    exact (Complex.sin_eq_sin_iff.mpr ((Trigonometric.sine_fiber_forms _ _).mpr h)).symm.trans hb

end DLMF.Elementary
end
