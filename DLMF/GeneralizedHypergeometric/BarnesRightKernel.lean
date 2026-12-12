/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
public import DLMFMathlib.Analysis.Complex.AbsolutelyContinuousContour
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Contour.Residue.SimplePole
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.Gamma.VerticalBounds
import DLMF.GeneralizedHypergeometric.Convergence
public import DLMF.GeneralizedHypergeometric.MeijerGHypergeometric
import DLMF.GeneralizedHypergeometric.MeijerGIntegrability
import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.MellinBarnesSeries
import DLMFMathlib.Analysis.Integral.TailIntegrability
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity

/-!
# Kernel estimates and residues for the right-loop Barnes integral

The right-loop kernel reduces to a Meijer G kernel with first bottom parameter zero.
The integral over a closed truncation is a finite residue sum, and vertical connectors at
right half-integers tend to zero.
-/

public noncomputable section

open Complex Filter Set MeasureTheory DLMF.Core TauCeti.Contour
open Complex.AbsolutelyContinuousContour
open scoped Topology Real Interval

namespace DLMF.Hypergeometric.BarnesKernel

/-- The shifted Gamma product is differentiable away from its pole families. -/
private theorem differentiableAt_gammaProduct_shift (a : Multiset ℂ) (z : ℂ)
    (hz : ∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n) :
    DifferentiableAt ℂ (fun w => gammaProduct (shiftParameters a w)) z := by
  induction a using Multiset.induction_on with
  | empty => simp [gammaProduct, shiftParameters]
  | cons a A ih =>
    have hA := ih fun x hx => hz x (Multiset.mem_cons_of_mem hx)
    have ha : ∀ n : ℕ, a + z ≠ -n := fun n hn =>
      hz a (Multiset.mem_cons_self _ _) n (by linear_combination hn)
    have hAdd : DifferentiableAt ℂ (fun w : ℂ => a + w) z := by fun_prop
    have hd := (Complex.differentiableAt_Gamma (a + z) ha).comp z hAdd
    simpa only [gammaProduct, shiftParameters, Multiset.map_cons, Multiset.prod_cons,
      Function.comp_def] using (hd.hasDerivAt.fun_mul hA.hasDerivAt).differentiableAt

/-- The reciprocal shifted Gamma product is entire. -/
private theorem differentiable_inv_gammaProduct_shift (b : Multiset ℂ) :
    Differentiable ℂ (fun z => (gammaProduct (shiftParameters b z))⁻¹) := by
  induction b using Multiset.induction_on with
  | empty => simp [gammaProduct, shiftParameters]
  | cons b B ih =>
    have hd : Differentiable ℂ (fun z => (Gamma (b + z))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ (fun z : ℂ => b + z))
    intro z
    simpa only [gammaProduct, shiftParameters, Multiset.map_cons, Multiset.prod_cons,
      mul_inv_rev, Function.comp_def, mul_comm] using
      ((hd z).hasDerivAt.fun_mul (ih z).hasDerivAt).differentiableAt

/-- The regular factors remaining after removing Gamma of the negative Barnes variable. -/
private def remainder (a b : Multiset ℂ) (w z : ℂ) : ℂ :=
  gammaProduct (shiftParameters a z) / gammaProduct (shiftParameters b z) * exp (z * w)

/-- The remaining factors are differentiable away from numerator poles. -/
private theorem differentiableAt_remainder (a b : Multiset ℂ) (w z : ℂ)
    (hz : ∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n) :
    DifferentiableAt ℂ (remainder a b w) z := by
  have hExp : DifferentiableAt ℂ (fun z : ℂ => exp (z * w)) z := by fun_prop
  change DifferentiableAt ℂ (fun t => gammaProduct (shiftParameters a t) *
    (gammaProduct (shiftParameters b t))⁻¹ * exp (t * w)) z
  have hA := (differentiableAt_gammaProduct_shift a z hz).hasDerivAt
  have hB := (differentiable_inv_gammaProduct_shift b z).hasDerivAt
  exact ((hA.fun_mul hB).fun_mul hExp.hasDerivAt).differentiableAt

/-- Regular parameters remain away from Gamma poles at natural shifts. -/
private theorem gamma_regular_at_natCast (a : Multiset ℂ) (ha : LowerParametersRegular a) (n : ℕ) :
    ∀ x ∈ a, ∀ k : ℕ, (n : ℂ) ≠ -x - k := by
  intro x hx k he
  apply ha x hx (n + k)
  push_cast
  linear_combination he

/-- A natural shift converts the Gamma product into a rising-factorial product times its initial
value. -/
private theorem gammaProduct_shift_natCast_eq (a : Multiset ℂ) (ha : LowerParametersRegular a)
    (n : ℕ) :
    gammaProduct (shiftParameters a (n : ℂ)) = pochhammerProduct a n * gammaProduct a := by
  simp only [gammaProduct, shiftParameters, pochhammerProduct, Multiset.map_map]
  rw [← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun x hx => ?_)
  have hg := Complex.Gamma_add_nat_div_Gamma_eq (n := n) x (ha x hx)
  exact (div_eq_iff (Complex.Gamma_ne_zero (ha x hx))).mp hg

/-- Gamma is meromorphic throughout the Barnes plane. -/
private theorem meromorphicAt_Gamma_local (z : ℂ) : MeromorphicAt Gamma z := by
  have h := (differentiable_one_div_Gamma.analyticAt z).meromorphicAt.inv
  change MeromorphicAt (fun t => ((Gamma t)⁻¹)⁻¹) z at h
  simpa only [inv_inv] using h

/-- Avoiding the upper-parameter pole family is an open condition. -/
theorem isOpen_avoids_upper_poles (a : Multiset ℂ) :
    IsOpen {z : ℂ | ∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n} := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    rw [show {z : ℂ | ∀ v ∈ x ::ₘ a, ∀ n : ℕ, z ≠ -v - n} =
        {z : ℂ | ∀ n : ℕ, z ≠ -x - n} ∩ {z : ℂ | ∀ v ∈ a, ∀ n : ℕ, z ≠ -v - n} by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · intro h
        exact ⟨h x (Multiset.mem_cons_self _ _), fun y hy => h y (Multiset.mem_cons_of_mem hy)⟩
      · rintro ⟨hx, ha⟩ v hv
        rcases Multiset.mem_cons.mp hv with rfl | hv
        · exact hx
        · exact ha v hv]
    exact (BarnesResidue.isOpen_ne_sub_nat (-x)).inter ih

/-- The residue of an analytic factor times Γ(-z) has the alternating factorial coefficient. -/
private theorem residue_mul_Gamma_neg_at_natCast {G : ℂ → ℂ} (n : ℕ)
    (hG : AnalyticAt ℂ G (n : ℂ)) :
    residue (fun s => G s * Gamma (-s)) (n : ℂ) = -((-1) ^ n * G (n : ℂ) / n.factorial) := by
  let z : ℂ := n
  let N (s : ℂ) :=
    G s * Gamma (-s + n + 1) / ∏ j ∈ Finset.range n, (-s + (j : ℂ))
  have hzj (j : ℕ) (hj : j < n) : -z + (j : ℂ) ≠ 0 := by
    intro he
    have hEq : (j : ℂ) = n := by dsimp [z] at he; linear_combination he
    exact hj.ne (by exact_mod_cast hEq)
  have he (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ∀ᶠ s in 𝓝[≠] z, -s + (j : ℂ) ≠ 0 := by
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) with rfl | hj'
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      exact fun he => hs (Set.mem_singleton_iff.mpr (by dsimp [z]; linear_combination -he))
    · have hcont : ContinuousAt (fun s : ℂ => -s + (j : ℂ)) z := by fun_prop
      exact (hcont.eventually_ne (hzj j hj')).filter_mono nhdsWithin_le_nhds
  have hEq : (fun s => (s - z) * (G s * Gamma (-s))) =ᶠ[𝓝[≠] z] fun s => -N s := by
    filter_upwards [(Finset.range (n + 1)).eventually_all.mpr he] with s hs
    have hF := MellinBarnesSeries.Gamma_mul_eq_div (fun t => G (-t)) 0 n (s := -s)
      (fun j hj => by simpa only [add_zero] using hs j (Finset.mem_range.mpr (by omega)))
    have hh : -s + z ≠ 0 := hs n (Finset.mem_range.mpr (by omega))
    rw [show G s * Gamma (-s) = N s / (-s + z) by
        simpa only [N, z, add_zero, sub_zero, neg_neg, sub_neg_eq_add] using hF]
    field_simp [hh]
    ring
  have hΓ : ContinuousAt (fun s : ℂ => Gamma (-s + n + 1)) z := by
    have hArg : ContinuousAt (fun s : ℂ => -s + (n : ℂ) + 1) z := by fun_prop
    have hx : -z + (n : ℂ) + 1 = 1 := by simp [z]
    have hGamma : ContinuousAt Gamma (-z + (n : ℂ) + 1) := by
      rw [hx]
      exact Complex.differentiableAt_Gamma_one.continuousAt
    change ContinuousAt (Gamma ∘ (fun s : ℂ => -s + (n : ℂ) + 1)) z
    apply ContinuousAt.comp
    · exact hGamma
    · exact hArg
  have hden : Continuous (fun s : ℂ => ∏ j ∈ Finset.range n, (-s + (j : ℂ))) :=
    continuous_finsetProd _ fun _ _ => continuous_id.neg.add continuous_const
  have hN : ContinuousAt N z := (hG.continuousAt.mul hΓ).div hden.continuousAt
    (Finset.prod_ne_zero_iff.mpr fun j hj => hzj j (Finset.mem_range.mp hj))
  have hm : MeromorphicAt (fun s => Gamma (-s)) z :=
    (meromorphicAt_Gamma_local (-z)).comp_analyticAt (analyticAt_id.neg)
  rw [show (-1 : ℂ) ^ n * G (n : ℂ) / n.factorial = N z by
    simpa only [N, z, sub_zero, add_zero, neg_neg] using
      (MellinBarnesSeries.Gamma_residue (fun t => G (-t)) 0 n).symm]
  exact residue_eq_of_tendsto_sub_mul (hG.meromorphicAt.mul hm)
    ((hN.neg.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq.symm)

/-- Regular upper parameters give analyticity of the remainder at natural indices. -/
private theorem analyticAt_remainder_natCast (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (n : ℕ) :
    AnalyticAt ℂ (remainder a b w) (n : ℂ) := by
  have hd : DifferentiableOn ℂ (remainder a b w)
      {z : ℂ | ∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n} :=
    fun z hz => (differentiableAt_remainder a b w z hz).differentiableWithinAt
  exact hd.analyticOnNhd (isOpen_avoids_upper_poles a) (n : ℂ)
    (gamma_regular_at_natCast a ha n)

/-- The Barnes kernel factors into its regular part and Γ(-z). -/
private theorem eq_remainder_mul (a b : Multiset ℂ) (w : ℂ) :
    barnesKernelLog a b w = fun t => remainder a b w t * Gamma (-t) := by
  funext t
  simp only [barnesKernelLog, remainder]
  ring

/-- The Barnes kernel is meromorphic at the nonnegative integers. -/
theorem meromorphicAt_barnesKernelLog_of_natCast (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (n : ℕ) : MeromorphicAt (barnesKernelLog a b w) (n : ℂ) := by
  rw [eq_remainder_mul]
  have hGamma : MeromorphicAt (fun z : ℂ => Gamma (-z)) (n : ℂ) :=
    (meromorphicAt_Gamma_local (-(n : ℂ))).comp_analyticAt (analyticAt_id.neg)
  exact (analyticAt_remainder_natCast a b w ha n).meromorphicAt.mul hGamma

/-- The Barnes kernel is holomorphic away from both Gamma pole families. -/
theorem differentiableAt_barnesKernelLog (a b : Multiset ℂ) (w z : ℂ)
    (hu : ∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n) (hl : ∀ n : ℕ, z ≠ n) :
    DifferentiableAt ℂ (barnesKernelLog a b w) z := by
  rw [eq_remainder_mul]
  have hg := differentiableAt_remainder a b w z hu
  have hn : ∀ n : ℕ, -z ≠ -n := fun n h => hl n (neg_injective h)
  have hg' := (Complex.differentiableAt_Gamma (-z) hn).comp z differentiableAt_id.neg
  exact (hg.hasDerivAt.fun_mul hg'.hasDerivAt).differentiableAt

/-- The residue at a nonnegative integer gives the negated series coefficient. -/
theorem residue_barnesKernelLog_at_natCast (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (n : ℕ) :
    residue (barnesKernelLog a b w) (n : ℂ) =
      -(gammaProduct a / gammaProduct b *
        (generalizedHypergeometricCoeff a b n * (-exp w) ^ n)) := by
  rw [eq_remainder_mul, residue_mul_Gamma_neg_at_natCast n
    (analyticAt_remainder_natCast a b w ha n)]
  dsimp only [remainder]
  rw [gammaProduct_shift_natCast_eq a ha, gammaProduct_shift_natCast_eq b hb,
    generalizedHypergeometricCoeff]
  have hp : (-exp w) ^ n = (-1 : ℂ) ^ n * exp ((n : ℂ) * w) := by
    rw [Complex.exp_nat_mul, ← mul_pow, neg_one_mul]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


/-- The hypergeometric Barnes kernel is the corresponding Meijer G kernel. -/
theorem eq_meijerGKernelLog (A B : List ℂ) (w z : ℂ) :
    barnesKernelLog (A : Multiset ℂ) (B : Multiset ℂ) w z =
      meijerGKernelLog (meijerHypergeomData A B) w z := by
  simp [meijerGKernelLog, meijerHypergeomData, barnesKernelLog, gammaProduct, shiftParameters,
    List.map_map, Function.comp_def]
  have htake (f : ℂ → ℂ) : (A.map f).take A.length = A.map f := by
    rw [← List.length_map (f := f), List.take_length]
  have hdrop (f : ℂ → ℂ) : (A.map f).drop A.length = [] := by
    rw [← List.length_map (f := f), List.drop_length]
  have hInv : (B.map fun x => (Gamma (x + z))⁻¹).prod =
      (B.map fun x => Gamma (x + z)).prod⁻¹ := by
    simpa only [List.map_map, Function.comp_def] using
      (List.prod_inv (B.map fun x => Gamma (x + z))).symm
  rw [htake, hdrop, List.prod_nil, hInv, mul_one]
  ring

/-- The right-loop hypergeometric convergence regions give the Meijer G parameter bounds. -/
theorem meijerHypergeomData_right_region (a b : Multiset ℂ) (w : ℂ)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0)) :
    let P := meijerHypergeomData a.toList b.toList
    P.p < P.q ∨ (P.p = P.q ∧ w.re < 0) := by
  simp only [meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q, List.length_map,
    List.length_cons, Multiset.length_toList]
  exact h.imp_left Nat.lt_succ_of_le

/-- A Barnes plane point in rectangular coordinates. -/
private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The abscissa is the real coordinate. -/
@[simp] private theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]
/-- The height is the imaginary coordinate. -/
@[simp] private theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]

/-- Vertical closing segments at right half-integers have vanishing integral. -/
theorem tendsto_segmentIntegral_right_halfIntegers (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0))
    (h₁ h₀ : ℝ) :
    Tendsto (fun n : ℕ => segmentIntegral (barnesKernelLog a b w)
      (↑((n : ℝ) + 1 / 2) + (h₁ : ℂ) * I)
      (↑((n : ℝ) + 1 / 2) + (h₀ : ℂ) * I)) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => segmentIntegral (barnesKernelLog a b w)
    (point (n + 1 / 2) h₁) (point (n + 1 / 2) h₀)) atTop (𝓝 0)
  let P := meijerHypergeomData a.toList b.toList
  have hP : P.Valid := valid_meijerHypergeomData (by simpa using ha)
  have hreg := meijerHypergeomData_right_region a b w h
  have hEq : barnesKernelLog a b w = meijerGKernelLog P w := by
    funext z
    simpa [P] using eq_meijerGKernelLog a.toList b.toList w z
  have hsine (b : ℂ) (hb : b ∈ P.b.take P.m) : Real.sin (π * (b.re - 1 / 2)) ≠ 0 := by
    have hb0 : b = 0 := by simpa [P, meijerHypergeomData] using hb
    norm_num [hb0, show π * -(1 / 2 : ℝ) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  obtain ⟨C, hC, K, ε, hε, T, hbound⟩ :=
    exists_meijerGKernelLog_right_line_bound P hP w hsine hreg
  let x (n : ℕ) : ℝ := n + 1 / 2
  have ht : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let W (y : ℝ) : ℝ := (1 + |y|) ^ K * Real.exp (-(P.verticalGap w * |y|))
  have hW : Continuous W := by unfold W; fun_prop
  obtain ⟨D, hD⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hW.continuousOn (s := uIcc h₁ h₀))
  let E (n : ℕ) : ℝ := C * (1 + x n) ^ K * Real.exp (-ε * x n)
  have hE (n : ℕ) : 0 ≤ E n := by dsimp [E, x]; positivity
  have hEt : Tendsto E atTop (𝓝 0) := by
    have hlim := ((BarnesResidue.tendsto_one_add_pow_mul_exp_neg hε K).comp ht).const_mul C
    simpa only [E, mul_zero, Function.comp_def, mul_assoc, neg_mul] using hlim
  have hDt := hEt.const_mul (|h₀ - h₁| * D)
  rw [mul_zero] at hDt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDt
  filter_upwards [ht.eventually (eventually_ge_atTop T)] with n hn
  rw [hEq, segmentIntegral_def, ← intervalIntegral.integral_const_mul]
  have hline (t : ℝ) : point (x n) h₁ + t • (point (x n) h₀ - point (x n) h₁) =
      point (x n) (h₁ + t * (h₀ - h₁)) := by
    apply Complex.ext <;> simp [point, add_re, sub_re, add_im, sub_im, Complex.real_smul, mul_re,
      mul_im]
  have hδ : ‖point (x n) h₀ - point (x n) h₁‖ = |h₀ - h₁| := by
    rw [show point (x n) h₀ - point (x n) h₁ = ((h₀ - h₁ : ℝ) : ℂ) * I by
      simp only [point, ofReal_sub]; ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hM (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖(point (x n) h₀ - point (x n) h₁) *
        meijerGKernelLog P w (point (x n) h₁ + t • (point (x n) h₀ - point (x n) h₁))‖ ≤
      |h₀ - h₁| * D * E n := by
    rw [norm_mul, hδ, hline]
    let y := h₁ + t * (h₀ - h₁)
    change |h₀ - h₁| * ‖meijerGKernelLog P w (point (x n) y)‖ ≤ _
    have hy : y ∈ uIcc h₁ h₀ := by
      rw [uIoc_of_le zero_le_one] at ht
      have H := (convex_uIcc (𝕜 := ℝ) h₁ h₀) left_mem_uIcc right_mem_uIcc
        (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      convert H using 1
      dsimp [y]
      ring
    have h₀' := hbound (point (x n) y) (by rwa [point_re]) ⟨n, point_re _ _⟩
    have h₁' : W y ≤ D := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hD y hy)
    calc
      _ ≤ |h₀ - h₁| * (E n * W y) := by
        simpa only [E, W, point_re, point_im] using
          mul_le_mul_of_nonneg_left h₀' (abs_nonneg (h₀ - h₁))
      _ ≤ |h₀ - h₁| * (E n * D) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁' (hE n)) (abs_nonneg _)
      _ = _ := by ring
  simpa only [sub_zero, abs_one, mul_one, Complex.real_smul] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := |h₀ - h₁| * D * E n) hM)

/-- An eventually unit-slope right tail eventually has derivative one. -/
private theorem eventually_deriv_of_affine_right {L : ℝ → ℂ} {u : ℂ}
    (h : ∀ᶠ t : ℝ in atTop, L t = u + (t : ℂ)) :
    ∀ᶠ t : ℝ in atTop, deriv L t = 1 := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop B] with t ht
  have he : L =ᶠ[𝓝 t] (fun v => u + (v : ℂ)) :=
    (eventually_gt_nhds ht).mono fun v hv => hB v hv.le
  have hd : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  exact ((hd.const_add u).congr_of_eventuallyEq he).deriv

/-- An eventually negative-unit-slope left tail eventually has derivative minus one. -/
private theorem eventually_deriv_of_affine_left {L : ℝ → ℂ} {u : ℂ}
    (h : ∀ᶠ t : ℝ in atBot, L t = u + (-t : ℝ)) :
    ∀ᶠ t : ℝ in atBot, deriv L t = -1 := by
  obtain ⟨B, hB⟩ := eventually_atBot.mp h
  filter_upwards [eventually_lt_atBot B] with t ht
  have he : L =ᶠ[𝓝 t] (fun v => u + (-v : ℝ)) :=
    (eventually_lt_nhds ht).mono fun v hv => hB v hv.le
  have hd : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd' : HasDerivAt (fun v : ℝ => u + (-v : ℝ)) (-1) t := by
    simpa only [ofReal_neg, Pi.neg_apply] using hd.neg.const_add u
  exact (hd'.congr_of_eventuallyEq he).deriv

/-- A horizontal tail avoiding all natural poles has nonzero height. -/
private theorem im_ne_zero_of_affine_avoids_natCast {L : ℝ → ℂ} {u : ℂ}
    (hAvoid : ∀ t, ∀ n : ℕ, L t ≠ n)
    (h : ∀ᶠ t : ℝ in atTop, L t = u + (t : ℂ)) : u.im ≠ 0 := by
  intro hi
  obtain ⟨B, hB⟩ := eventually_atTop.mp h
  obtain ⟨n, hn⟩ := exists_nat_gt (B + u.re)
  apply hAvoid ((n : ℝ) - u.re) n
  rw [hB _ (by linarith)]
  apply Complex.ext <;> simp [hi]

set_option maxHeartbeats 600000 in
/-- The Barnes kernel is absolutely integrable along a right-loop contour. -/
theorem integrable_of_horizontal_tails (a b : Multiset ℂ) (w : ℂ)
    (L : ℝ → ℂ) (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval L (-T) T)
    (hAvoidUpper : ∀ t : ℝ, ∀ x ∈ a, ∀ n : ℕ, L t ≠ -x - n)
    (hAvoidLower : ∀ t : ℝ, ∀ n : ℕ, L t ≠ n)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0))
    {u v : ℂ}
    (hu : ∀ᶠ t : ℝ in atBot, L t = u + (-t : ℝ))
    (hv : ∀ᶠ t : ℝ in atTop, L t = v + (t : ℂ)) :
    Integrable (fun t => deriv L t * barnesKernelLog a b w (L t)) := by
  let f := barnesKernelLog a b w
  let P := meijerHypergeomData a.toList b.toList
  have hEq : f = meijerGKernelLog P w := by
    funext z
    simpa [f, P] using eq_meijerGKernelLog a.toList b.toList w z
  have hreg := meijerHypergeomData_right_region a b w h
  have hu' : ∀ᶠ t : ℝ in atTop, L (-t) = u + (t : ℂ) :=
    (tendsto_neg_atTop_atBot.eventually hu).mono fun t ht => by simpa using ht
  have hk (x : ℂ) (hIm : x.im ≠ 0) : ∀ r ∈ P.b.take P.m, r.im ≠ x.im := by
    intro r hr
    have hr' : r = 0 := by simpa [P, meijerHypergeomData] using hr
    simpa [hr'] using Ne.symm hIm
  obtain ⟨C₀, _, K₀, δ₀, hδ₀, h₀⟩ :=
    exists_meijer_right_tail_bound P u w (hk u
      (im_ne_zero_of_affine_avoids_natCast (fun t => hAvoidLower (-t)) hu')) hreg
  obtain ⟨C₁, _, K₁, δ₁, hδ₁, h₁⟩ :=
    exists_meijer_right_tail_bound P v w (hk v
      (im_ne_zero_of_affine_avoids_natCast hAvoidLower hv)) hreg
  have hL : Continuous L := continuous_of_locally_absolutelyContinuous hAC
  have hf : Continuous (fun t => f (L t)) := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_barnesKernelLog a b w (L t) (hAvoidUpper t)
      (hAvoidLower t)).continuousAt.comp hL.continuousAt
  change Integrable (fun t => deriv L t * f (L t))
  refine integrable_deriv_mul_comp_of_tail_bounds hAC hf
    ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ₁ K₁).const_mul C₁)
    ((DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hδ₀ K₀).const_mul C₀) ?_ ?_
  · filter_upwards [h₁, hv, eventually_deriv_of_affine_right hv] with t ht he hd
    rw [hd, he, one_mul, hEq]
    simpa only [neg_mul, mul_assoc] using ht
  · have h₀' : ∀ᶠ t : ℝ in atBot,
        ‖meijerGKernelLog P w (u + (-t : ℝ))‖ ≤ C₀ * (1 + |t|) ^ K₀ *
          Real.exp (-δ₀ * |t|) :=
      (tendsto_neg_atBot_atTop.eventually h₀).mono fun t ht => by
        simpa only [Function.comp_apply, abs_neg, neg_mul] using ht
    filter_upwards [h₀', hu, eventually_deriv_of_affine_left hu] with t ht he hd
    rw [hd, he, neg_one_mul, norm_neg, hEq]
    simpa only [neg_mul, mul_assoc] using ht

set_option maxHeartbeats 700000 in
/-- Integrating an absolutely continuous loop with the Barnes winding certificate
gives its residue sum. -/
theorem integral_closed_eq_residue_sum (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (γ : ℝ → ℂ) {l r : ℝ}
    (hL : AbsolutelyContinuousOnInterval γ l r) (hClosed : γ l = γ r) (N : ℕ)
    (hAvoid : ∀ t ∈ uIcc l r, (∀ x ∈ a, ∀ n : ℕ, γ t ≠ -x - n) ∧
      (∀ n : ℕ, γ t ≠ n))
    (hWlower : ∀ k : ℕ, windingNumber γ l r k = if k ≤ N then -1 else 0)
    (hWupper : ∀ x ∈ a, ∀ k : ℕ, windingNumber γ l r (-x - k) = 0) :
    (∫ t in l..r, deriv γ t * barnesKernelLog a b w (γ t)) =
      (2 * Real.pi * I * gammaProduct a / gammaProduct b) *
        ∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k := by
  classical
  let S : Finset ℂ := (Finset.range (N + 1)).image ((↑) : ℕ → ℂ)
  let U : Set ℂ := {s | ∀ x ∈ a, ∀ n : ℕ, s ≠ -x - n} ∩
    {s | ∀ k : ℕ, s ≠ (↑(N + 1 + k) : ℂ)}
  let f := barnesKernelLog a b w
  have hU : IsOpen U := by
    refine (isOpen_avoids_upper_poles a).inter ?_
    have hpre : {s : ℂ | ∀ k : ℕ, s ≠ (↑(N + 1 + k) : ℂ)} =
        (fun s : ℂ => -s) ⁻¹' {s : ℂ | ∀ k : ℕ, s ≠ -((N : ℂ) + 1) - k} := by
      ext z
      simp only [mem_ofPred_eq, mem_preimage]
      constructor <;> intro H k hEq
      · apply H k
        push_cast
        linear_combination -hEq
      · apply H k
        push_cast at hEq
        linear_combination -hEq
    rw [hpre]
    exact (BarnesResidue.isOpen_ne_sub_nat (-((N : ℂ) + 1))).preimage continuous_neg
  have hS (z : ℂ) : z ∈ S ↔ ∃ k : ℕ, k ≤ N ∧ (k : ℂ) = z := by
    simp [S, Finset.mem_image]
  have hDiff : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)) := by
    intro z hz
    refine (differentiableAt_barnesKernelLog a b w z hz.1.1 ?_).differentiableWithinAt
    intro k hk
    by_cases h : k ≤ N
    · exact hz.2 ((hS z).mpr ⟨k, h, hk.symm⟩)
    · apply hz.1.2 (k - (N + 1))
      rwa [show N + 1 + (k - (N + 1)) = k by omega]
  have hMero (z : ℂ) (hz : z ∈ S) : MeromorphicAt f z := by
    obtain ⟨k, hk, rfl⟩ := (hS z).mp hz
    exact meromorphicAt_barnesKernelLog_of_natCast a b w ha k
  have hγU : ∀ t ∈ uIcc l r, γ t ∈ U := fun t ht =>
    ⟨(hAvoid t ht).1, fun k => (hAvoid t ht).2 (N + 1 + k)⟩
  have hγS : ∀ t ∈ uIcc l r, γ t ∉ (↑S : Set ℂ) := by
    intro t ht hs
    obtain ⟨k, -, hEq⟩ := (hS (γ t)).mp hs
    exact (hAvoid t ht).2 k hEq.symm
  have hnull : IsNullHomologous γ l r U := by
    refine isNullHomologous_iff.mpr fun p hp => ?_
    by_cases hu : ∀ x ∈ a, ∀ n : ℕ, p ≠ -x - n
    · have hnot : ¬ ∀ k : ℕ, p ≠ (↑(N + 1 + k) : ℂ) := fun h => hp ⟨hu, h⟩
      push Not at hnot
      obtain ⟨k, rfl⟩ := hnot
      rw [hWlower, ite_eq_right (by omega)]
    · push Not at hu
      obtain ⟨x, hx, k, rfl⟩ := hu
      exact hWupper x hx k
  have hInt := Complex.AbsolutelyContinuousContour.integral_eq_sum_windingNumber_mul_residue
    hU hDiff hMero hL hγU hClosed hγS hnull
  simp only [smul_eq_mul] at hInt
  rw [hInt]
  have hsum : ∑ p ∈ S, windingNumber γ l r p * residue f p =
      ∑ k ∈ Finset.range (N + 1),
        gammaProduct a / gammaProduct b *
          (generalizedHypergeometricCoeff a b k * (-exp w) ^ k) := by
    dsimp only [S]
    rw [Finset.sum_image (Nat.cast_injective.injOn)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [hWlower, ite_eq_left hk', residue_barnesKernelLog_at_natCast a b w ha hb]
    ring
  rw [hsum, ← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
/-- A closed right truncation gives the finite hypergeometric residue sum. -/
theorem integral_and_closingSegment_eq_residue_sum (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (L : ℝ → ℂ) {l r : ℝ}
    (hlr : l ≤ r) (hL : AbsolutelyContinuousOnInterval L l r) (N : ℕ)
    (hl : (L l).re = (N : ℝ) + 1 / 2) (hr : (L r).re = (N : ℝ) + 1 / 2)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2)
    (hAvoidUpper : ∀ t : ℝ, ∀ x ∈ a, ∀ n : ℕ, L t ≠ -x - n)
    (hAvoidLower : ∀ t : ℝ, ∀ n : ℕ, L t ≠ n)
    (hWlower : ∀ k : ℕ, windingNumber L l r (k : ℂ) +
      windingNumber (closingSegment L l r) 0 1 k = if k ≤ N then -1 else 0)
    (hWupper : ∀ x ∈ a, ∀ k : ℕ, windingNumber L l r (-x - k) +
      windingNumber (closingSegment L l r) 0 1 (-x - k) = 0) :
    (∫ t in l..r, deriv L t * barnesKernelLog a b w (L t)) +
        segmentIntegral (barnesKernelLog a b w) (L r) (L l) =
      (2 * Real.pi * I * gammaProduct a / gammaProduct b) *
        ∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k := by
  let γ := closeWithSegment L l r
  let f := barnesKernelLog a b w
  have hClosingRe (t : ℝ) : (closingSegment L l r t).re = (N : ℝ) + 1 / 2 := by
    simp only [closingSegment, Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero, hr, hl]
    ring
  have hClosingUpper (t : ℝ) (x : ℂ) (hx : x ∈ a) (n : ℕ) :
      closingSegment L l r t ≠ -x - n := by
    intro he
    have H := congrArg Complex.re he
    rw [hClosingRe, sub_re, neg_re, Complex.natCast_re] at H
    linarith [hFar x hx, Nat.cast_nonneg (α := ℝ) n]
  have hClosingLower (t : ℝ) (k : ℕ) : closingSegment L l r t ≠ k := by
    intro he
    have H := congrArg Complex.re he
    rw [hClosingRe, Complex.natCast_re] at H
    have H' : (2 * N + 1 : ℕ) = 2 * k := by
      exact_mod_cast (show 2 * (N : ℝ) + 1 = 2 * k by linarith)
    omega
  have hAvoid (t : ℝ) (ht : t ∈ uIcc l (r + 1)) :
      (∀ x ∈ a, ∀ n : ℕ, γ t ≠ -x - n) ∧ (∀ n : ℕ, γ t ≠ n) := by
    by_cases h : t ≤ r
    · simpa only [γ, closeWithSegment, ite_eq_left h] using And.intro
        (hAvoidUpper t) (hAvoidLower t)
    · exact ⟨fun x hx k => by
        simpa only [γ, closeWithSegment, ite_eq_right h] using hClosingUpper (t - r) x hx k,
        fun k => by simpa only [γ, closeWithSegment, ite_eq_right h] using
          hClosingLower (t - r) k⟩
  have hW (p : ℂ) (hp : p ∉ γ '' uIcc l (r + 1)) :
      windingNumber γ l (r + 1) p =
        windingNumber L l r p + windingNumber (closingSegment L l r) 0 1 p :=
    windingNumber_closeWithSegment_eq_add hlr hL hp
  have hWlower' (k : ℕ) :
      windingNumber γ l (r + 1) k = if k ≤ N then -1 else 0 := by
    have hk : (k : ℂ) ∉ γ '' uIcc l (r + 1) := by
      rintro ⟨t, ht, he⟩
      exact (hAvoid t ht).2 k he
    rw [hW _ hk, hWlower]
  have hWupper' (x : ℂ) (hx : x ∈ a) (n : ℕ) :
      windingNumber γ l (r + 1) (-x - n) = 0 := by
    have hn : -x - (n : ℂ) ∉ γ '' uIcc l (r + 1) := by
      rintro ⟨t, ht, he⟩
      exact (hAvoid t ht).1 x hx n he
    rw [hW _ hn, hWupper x hx n]
  have hInt := integral_closed_eq_residue_sum a b w ha hb γ
    (absolutelyContinuous_closeWithSegment hlr hL) (closeWithSegment_eq_endpoints L hlr)
    N hAvoid hWlower' hWupper'
  have hf₁ : ContinuousOn (fun t => f (L t)) (uIcc l r) := by
    intro t ht
    exact (differentiableAt_barnesKernelLog a b w (L t) (hAvoidUpper t)
      (hAvoidLower t)).continuousAt.comp_continuousWithinAt (hL.continuousOn t ht)
  have hf₂ : ContinuousOn (fun t => f (closingSegment L l r t)) (uIcc 0 1) := by
    intro t ht
    have hSeg : Continuous (closingSegment L l r) := by unfold closingSegment; fun_prop
    have hUpper : ∀ x ∈ a, ∀ n : ℕ, closingSegment L l r t ≠ -x - n := by
      intro x hx n
      exact hClosingUpper t x hx n
    exact (differentiableAt_barnesKernelLog a b w (closingSegment L l r t) hUpper
      (hClosingLower t)).continuousAt.comp_continuousWithinAt hSeg.continuousAt.continuousWithinAt
  have hc : (L l - L r) * (∫ t in (0 : ℝ)..1, f (closingSegment L l r t)) =
      segmentIntegral f (L r) (L l) := by
    rw [segmentIntegral_def]
    apply congrArg ((L l - L r) * ·)
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg f
    simp only [closingSegment, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have he := integral_closeWithSegment_eq_add hlr hL hf₁ hf₂
  rw [smul_eq_mul, hc] at he
  simp only [smul_eq_mul] at he
  exact he.symm.trans hInt

/-- The finite residue sums converge to the normalized whole-line Barnes value. -/
theorem hasBarnesValueLog_of_limit (a b : Multiset ℂ) (w : ℂ) (L : ℝ → ℂ)
    (hb : LowerParametersRegular b)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0))
    (hI : Integrable (fun t => deriv L t * barnesKernelLog a b w (L t)))
    {lower upper : ℕ → ℝ} (hl : Tendsto lower atTop atBot) (hu : Tendsto upper atTop atTop)
    (hclose : Tendsto (fun n => segmentIntegral (barnesKernelLog a b w) (L (upper n)) (L (lower n)))
      atTop (𝓝 0))
    (hRes : ∀ᶠ n in atTop, (∫ t in lower n..upper n, deriv L t * barnesKernelLog a b w (L t)) +
        segmentIntegral (barnesKernelLog a b w) (L (upper n)) (L (lower n)) =
      (2 * Real.pi * I * gammaProduct a / gammaProduct b) *
        ∑ k ∈ Finset.range (n + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k) :
    HasBarnesValueLog a b L w (generalizedHypergeometric a b (-exp w)) := by
  let z := -exp w
  have hs : HasSum (fun k : ℕ => generalizedHypergeometricCoeff a b k * z ^ k)
      (generalizedHypergeometric a b z) := by
    rcases h with h | ⟨h, hw⟩
    · exact hasSum_generalizedHypergeometric h hb z
    · exact hasSum_generalizedHypergeometric_of_norm_lt_one h.le hb (by
        dsimp only [z]
        rw [norm_neg, norm_exp, Real.exp_lt_one_iff]
        exact hw)
  have HI := (intervalIntegral_tendsto_integral hI hl hu).add hclose
  rw [add_zero] at HI
  have HS := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul
    (2 * Real.pi * I * gammaProduct a / gammaProduct b)
  have hValue := tendsto_nhds_unique_of_eventuallyEq HI HS hRes
  unfold HasBarnesValueLog
  rw [← hValue]
  exact hasIntegralWholeLine_of_integrable hI

end DLMF.Hypergeometric.BarnesKernel
