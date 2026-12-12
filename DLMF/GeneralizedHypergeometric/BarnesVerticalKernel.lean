/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.BarnesContours
public import DLMF.GeneralizedHypergeometric.Basic.BilateralAndBarnes
public import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuation
import DLMF.Gamma.VerticalBounds
import DLMF.GeneralizedHypergeometric.BarnesRightKernel
import DLMF.GeneralizedHypergeometric.Basic.PrincipalContinuationExistence
import DLMF.GeneralizedHypergeometric.Basic.SeriesProperties
import DLMF.GeneralizedHypergeometric.Convergence
import DLMF.GeneralizedHypergeometric.MeijerGContourClosure
import DLMF.GeneralizedHypergeometric.MeijerGHypergeometric
import DLMF.GeneralizedHypergeometric.MeijerGKernelBounds
import DLMFMathlib.Analysis.Complex.BarnesResidue
import DLMFMathlib.Analysis.Complex.VerticalContourClosure
import DLMFMathlib.Analysis.Integral.ExponentialParameter
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Topology.ConnectedComponents

/-!
# Vertical Barnes integrals and their expansions

Component separation determines the winding of the truncated contours. Moving the contour
to a right half-integer picks up the nonnegative-integer residues. The resulting finite sum
and vertical-line remainder give both the convergent-series formula and the divergent-series
asymptotic expansion. Holomorphy in the logarithmic argument supplies the balanced principal
continuation.
-/

public noncomputable section

open Complex Filter Set MeasureTheory DLMF.Core TauCeti.Contour
open Complex.AbsolutelyContinuousContour
open scoped Topology Real Interval

namespace DLMF.Hypergeometric

namespace BarnesKernel

open MeijerGContour (point point_re point_im point_re_im returnIntegral
  returnIntegral_eq_coordinates)

/-- The affine vertical tail eventually has derivative i. -/
private theorem eventually_deriv_of_affine_vertical {L : ℝ → ℂ} {σ : ℝ} {l : Filter ℝ}
    (hNhds : ∀ᶠ t : ℝ in l, L =ᶠ[𝓝 t] (fun u => (σ : ℂ) + (u : ℂ) * I)) :
    ∀ᶠ t : ℝ in l, deriv L t = I := by
  filter_upwards [hNhds] with t ht
  have hd : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hd' : HasDerivAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * I) I t := by
    simpa only [one_mul] using (hd.mul_const I).const_add (σ : ℂ)
  exact (hd'.congr_of_eventuallyEq ht).deriv

/-- Integrability on the vertical tails suffices for the whole regular contour. -/
private theorem integrable_of_vertical_tails (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a)
    (L : ℝ → ℂ) (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval L (-T) T)
    (hAvoidUpper : ∀ t : ℝ, ∀ x ∈ a, ∀ n : ℕ, L t ≠ -x - n)
    (hAvoidLower : ∀ t : ℝ, ∀ n : ℕ, L t ≠ n)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2)
    (htails : HasVerticalTails L) :
    Integrable (fun t => deriv L t * barnesKernelLog a b w (L t)) := by
  let f := barnesKernelLog a b w
  let P := meijerHypergeomData a.toList b.toList
  have hP : P.Valid := valid_meijerHypergeomData (by simpa using ha)
  have hEq : f = meijerGKernelLog P w := by
    funext z
    simpa [f, P] using eq_meijerGKernelLog a.toList b.toList w z
  have hgap : 0 < P.verticalGap w := by
    change 0 < ((P.m : ℝ) + P.n - ((P.p : ℝ) + P.q) / 2) * π - |w.im|
    dsimp only [P, meijerHypergeomData, MeijerGParameters.p, MeijerGParameters.q]
    simp only [List.length_map, List.length_cons, Multiset.length_toList, Nat.cast_one,
      Nat.cast_add]
    linarith
  obtain ⟨u, v, hu, hv⟩ := htails
  obtain ⟨A, hA⟩ := eventually_atBot.mp hu
  obtain ⟨B, hB⟩ := eventually_atTop.mp hv
  have hu' : ∀ᶠ t : ℝ in atBot, L =ᶠ[𝓝 t] (fun t => (u : ℂ) + (t : ℂ) * I) :=
    (eventually_lt_atBot A).mono fun _ ht => (eventually_lt_nhds ht).mono fun _ hs => hA _ hs.le
  have hv' : ∀ᶠ t : ℝ in atTop, L =ᶠ[𝓝 t] (fun t => (v : ℂ) + (t : ℂ) * I) :=
    (eventually_gt_atTop B).mono fun _ ht => (eventually_gt_nhds ht).mono fun _ hs => hB _ hs.le
  obtain ⟨C, -, K, T, hbound⟩ := exists_meijerGKernelLog_vertical_strip_bound P hP
    w (min u v) (max u v)
  have hI := (DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hgap K).const_mul C
  have hL : Continuous L := continuous_of_locally_absolutelyContinuous hAC
  have hf : Continuous (fun t => f (L t)) := continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_barnesKernelLog a b w (L t) (hAvoidUpper t)
      (hAvoidLower t)).continuousAt.comp hL.continuousAt
  change Integrable (fun t => deriv L t * f (L t))
  refine integrable_deriv_mul_comp_of_tail_bounds hAC hf hI hI ?_ ?_
  · filter_upwards [hv, eventually_deriv_of_affine_vertical hv',
      eventually_ge_atTop T] with t he hd ht
    have h := hbound (L t) (by rw [he]; simpa using ht.trans (le_abs_self t))
      (by rw [he]; simp)
    rw [hd, norm_mul, norm_I, one_mul, hEq]
    simpa only [he, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero, ofReal_re, mul_assoc] using h
  · filter_upwards [hu, eventually_deriv_of_affine_vertical hu',
      eventually_le_atBot (-T)] with t he hd ht
    have h := hbound (L t) (by rw [he]; simpa using (by linarith [neg_le_abs t] : T ≤ |t|))
      (by rw [he]; simp)
    rw [hd, norm_mul, norm_I, one_mul, hEq]
    simpa only [he, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero, ofReal_re, mul_assoc] using h

/-- An integrable admissible contour supplies its own Barnes value. -/
private theorem hasBarnesValueLog_self_of_integrable (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (L : ℝ → ℂ)
    (hI : Integrable (fun t => deriv L t * barnesKernelLog a b w (L t))) :
    HasBarnesValueLog a b L w (barnesHypergeometricLog a b L w) := by
  have hLim : Tendsto (fun T : ℝ => ∫ t in -T..T, deriv L t * barnesKernelLog a b w (L t))
      atTop (𝓝 (∫ t, deriv L t * barnesKernelLog a b w (L t))) :=
    intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnorm : (2 * π * I * gammaProduct a / gammaProduct b) *
      (gammaProduct b / (2 * π * I * gammaProduct a)) = 1 := by
    field_simp [hp, I_ne_zero, gammaProduct_ne_zero ha, gammaProduct_ne_zero hb]
  unfold HasBarnesValueLog barnesHypergeometricLog
  rw [hLim.limUnder_eq, ← mul_assoc, hnorm, one_mul]
  exact hasIntegralWholeLine_of_integrable hI

/-- Only finitely many left poles lie beyond a fixed real cutoff. -/
private theorem finite_left_poles_re_ge (a : Multiset ℂ) (B : ℝ) :
    Set.Finite {z : ℂ | -B ≤ z.re ∧ ∃ x ∈ a, ∃ n : ℕ, z = -x - n} := by
  classical
  let D : ℝ := B + ∑ x ∈ a.toFinset, |x.re|
  obtain ⟨K, hK⟩ := exists_nat_gt D
  let F : Finset ℂ := (a.toFinset.product (Finset.range K)).image (fun (x, n) => -x - (n : ℂ))
  apply F.finite_toSet.subset
  rintro z ⟨h, x, hx, n, rfl⟩
  have hx' : |x.re| ≤ ∑ y ∈ a.toFinset, |y.re| :=
    Finset.single_le_sum (f := fun y : ℂ => |y.re|)
      (fun y _ => abs_nonneg y.re) (by simpa using hx)
  have hn : n < K := by
    simp only [sub_re, neg_re, Complex.natCast_re] at h
    dsimp only [D] at hK
    exact_mod_cast (show (n : ℝ) < K by linarith [neg_le_abs x.re])
  exact Finset.mem_image.mpr ⟨(x, n), Finset.mem_product.mpr
    ⟨by simpa using hx, Finset.mem_range.mpr hn⟩, rfl⟩

/-- Points in the same component of the open domain can be joined inside it. -/
private theorem joinedIn_of_mem_same_connectedComponentIn {U : Set ℂ} (hU : IsOpen U)
    {u p q : ℂ} (hp : p ∈ connectedComponentIn U u) (hq : q ∈ connectedComponentIn U u) :
    JoinedIn U p q :=
  ((hU.joinedIn_of_mem_connectedComponentIn hp).symm.trans
    (hU.joinedIn_of_mem_connectedComponentIn hq)).mono (connectedComponentIn_subset _ _)

set_option maxHeartbeats 600000 in
/-- Barnes separation eventually fixes the winding of the right-hand return. -/
private theorem eventually_windingNumber_returnFromRight_of_barnes_separates
    {a : Multiset ℂ} {γ : ℝ → ℂ}
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval γ (-T) T)
    (htails : HasVerticalTails γ) (hsep : GeneralizedBarnesSeparates a γ)
    {B : ℝ} (hB : ∀ t, |(γ t).re| ≤ B)
    (N : ℕ) (hN : B < N) (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2) :
    ∀ᶠ T : ℝ in atTop,
      (∀ k : ℕ, windingNumber (returnFromRight γ (-T) T ((N : ℝ) + 1 / 2))
          (-T) (T + 1 + 1 + 1) k = if k ≤ N then -1 else 0) ∧
        ∀ x ∈ a, ∀ k : ℕ,
          windingNumber (returnFromRight γ (-T) T ((N : ℝ) + 1 / 2))
            (-T) (T + 1 + 1 + 1) (-x - k) = 0 := by
  classical
  let r : ℝ := N + 1 / 2
  have hBr : B < r := by dsimp [r]; linarith
  have hRe (t : ℝ) : (γ t).re ≤ B := (le_abs_self _).trans (hB t)
  have hRe' (t : ℝ) : -B ≤ (γ t).re := (abs_le.mp (hB t)).1
  have hOpen : IsOpen (range γ)ᶜ :=
    (isClosed_range_of_vertical_tails (continuous_of_locally_absolutelyContinuous hAC)
      htails).isOpen_compl
  obtain ⟨hLo, hHi⟩ := eventually_im_eq_of_vertical_tails htails
  rcases hsep with ⟨u, v, -, -, -, hU, hV⟩
  let W (T : ℝ) (z : ℂ) :=
    windingNumber (returnFromRight γ (-T) T r) (-T) (T + 1 + 1 + 1) z
  have hxre (x : ℂ) (hx : x ∈ a) (k : ℕ) : (-x - (k : ℂ)).re < r := by
    simp only [sub_re, neg_re, Complex.natCast_re]
    dsimp only [r]
    linarith [hFar x hx, Nat.cast_nonneg (α := ℝ) k]
  have hWref : ∀ᶠ T : ℝ in atTop, W T N = -1 := by
    filter_upwards [hLo, hHi, eventually_gt_atTop 0] with T ht₀ ht₁ hT
    exact windingNumber_returnFromRight_eq_one_neg_of_re_lt hT (hAC T hT) ht₀ ht₁ hRe
      ⟨by simpa using hN, by simp [r]⟩ ⟨by simpa using neg_neg_of_pos hT, by simpa using hT⟩
  have hWlower : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Finset.range (N + 1), W T k = W T N := by
    refine (eventually_all_finset _).mpr fun k hk => ?_
    have hkr : (k : ℂ).re < r := by
      have hk' : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      simp only [Complex.natCast_re, r]
      linarith
    have hj : JoinedIn (range γ)ᶜ (k : ℂ) N :=
      joinedIn_of_mem_same_connectedComponentIn hOpen (hV ⟨k, rfl⟩) (hV ⟨N, rfl⟩)
    exact eventually_windingNumber_returnFromRight_eq_of_joinedIn hAC hLo hHi hRe hBr
      hkr (by simp [r]) hj
  have hWupper : ∀ᶠ T : ℝ in atTop,
      ∀ z ∈ {z : ℂ | -B ≤ z.re ∧ ∃ x ∈ a, ∃ n : ℕ, z = -x - n}, W T z = 0 := by
    refine (eventually_all_finite (finite_left_poles_re_ge a B)).mpr ?_
    rintro z ⟨hz, x, hx, k, rfl⟩
    obtain ⟨j, hj⟩ := exists_nat_gt (B - x.re)
    have hLeft : (-x - (j : ℂ)).re < -B := by
      simp only [sub_re, neg_re, Complex.natCast_re]
      linarith
    have h₁ : -x - (k : ℂ) ∈ connectedComponentIn (range γ)ᶜ u := hU ⟨x, hx, k, rfl⟩
    have h₂ : -x - (j : ℂ) ∈ connectedComponentIn (range γ)ᶜ u := hU ⟨x, hx, j, rfl⟩
    have hJoin := joinedIn_of_mem_same_connectedComponentIn hOpen h₁ h₂
    filter_upwards [eventually_windingNumber_returnFromRight_eq_of_joinedIn hAC hLo hHi hRe
      hBr (hxre x hx k) (hxre x hx j) hJoin, eventually_gt_atTop 0] with T hW hT
    change W T (-x - k) = W T (-x - j) at hW
    rw [hW]
    exact windingNumber_returnFromRight_eq_zero_of_outside (by linarith) (hAC T hT)
      (fun t => (hRe t).trans hBr.le) (Or.inr fun t => hLeft.trans_le (hRe' t))
  filter_upwards [hWref, hWlower, hWupper, eventually_gt_atTop 0] with T href hlow hupp hT
  constructor
  · intro k
    by_cases hk : k ≤ N
    · exact (hlow k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
        (by simpa only [ite_eq_left hk] using href)
    · rw [ite_eq_right hk]
      have hkr : r < (k : ℂ).re := by
        have hn := (Nat.lt_of_not_ge hk)
        have hk' : (N : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hn
        simp only [r, Complex.natCast_re]
        linarith
      exact windingNumber_returnFromRight_eq_zero_of_outside (by linarith) (hAC T hT)
        (fun t => (hRe t).trans hBr.le) (Or.inl hkr)
  · intro x hx k
    by_cases hk : -B ≤ (-x - (k : ℂ)).re
    · exact hupp _ ⟨hk, x, hx, k, rfl⟩
    · exact windingNumber_returnFromRight_eq_zero_of_outside (by linarith) (hAC T hT)
        (fun t => (hRe t).trans hBr.le) (Or.inr fun t => (lt_of_not_ge hk).trans_le (hRe' t))

/-- The integrals across bounded widths vanish at large vertical heights. -/
private theorem tendsto_kernel_horizontal_integral (P : MeijerGParameters) (hP : P.Valid)
    (w : ℂ) (hδ : 0 < P.verticalGap w) (l r : ℝ) {d : ℝ} (hd : |d| = 1) :
    Tendsto (fun T : ℝ => ∫ x in l..r, meijerGKernelLog P w (point x (d * T))) atTop (𝓝 0) := by
  obtain ⟨C, _, K, T₀, hC⟩ :=
    exists_meijerGKernelLog_vertical_strip_bound P hP w (min l r) (max l r)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := (BarnesResidue.tendsto_one_add_pow_mul_exp_neg hδ K).const_mul (C * |r - l|)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop T₀] with T hT hT₀
  have he : |d * T| = T := by rw [abs_mul, hd, one_mul, abs_of_nonneg hT]
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r)
    (C := C * (1 + T) ^ K * Real.exp (-(P.verticalGap w * T)))
    (f := fun x => meijerGKernelLog P w (point x (d * T))) (fun x hx => by
      have hh := hC (point x (d * T)) (by simp only [point_im, he]; exact hT₀)
        (by simpa only [point_re, uIcc] using uIoc_subset_uIcc hx)
      simpa only [point_im, he] using hh)
  exact hNorm.trans_eq (by ring)

/-- The hypergeometric parameters simplify the Meijer vertical convergence gap. -/
private theorem verticalGap_meijerHypergeomData (a b : Multiset ℂ) (w : ℂ) :
    (meijerHypergeomData a.toList b.toList).verticalGap w =
      (a.card + 1 - b.card : ℝ) * π / 2 - |w.im| := by
  simp only [MeijerGParameters.verticalGap, meijerHypergeomData, MeijerGParameters.p,
    MeijerGParameters.q, List.length_map, List.length_cons, Multiset.length_toList,
    Nat.cast_one, Nat.cast_add]
  ring

/-- The separation conditions imply avoidance of the Barnes poles. -/
private theorem poleAvoidance_of_barnes_separates {a : Multiset ℂ} {L : ℝ → ℂ}
    (hL : GeneralizedBarnesSeparates a L) :
    (∀ t : ℝ, ∀ x ∈ a, ∀ n : ℕ, L t ≠ -x - n) ∧ (∀ t : ℝ, ∀ n : ℕ, L t ≠ n) := by
  rcases hL with ⟨u, v, -, -, -, hU, hV⟩
  exact ⟨fun t x hx n he =>
      (connectedComponentIn_subset (range L)ᶜ u (hU ⟨x, hx, n, he⟩)) ⟨t, rfl⟩,
    fun t n he => (connectedComponentIn_subset (range L)ᶜ v (hV ⟨n, he⟩)) ⟨t, rfl⟩⟩

/-- The upward integral along a vertical closing line. -/
private abbrev rightLineIntegral (a b : Multiset ℂ) (w : ℂ) (r : ℝ) : ℂ :=
  ∫ t : ℝ, I * barnesKernelLog a b w (point r t)

/-- An integer cannot equal a half-integer cutoff. -/
private theorem re_ne_of_half_natCast (N k : ℕ) : (N : ℝ) + 1 / 2 ≠ (k : ℝ) := by
  intro he
  have H : 2 * N + 1 = 2 * k := by
    exact_mod_cast (show 2 * (N : ℝ) + 1 = 2 * k by linarith)
  omega

/-- The kernel on a regular right line is integrable under the vertical decay hypothesis. -/
private theorem integrable_rightLineKernel (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (N : ℕ)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    Integrable (fun t : ℝ => I * barnesKernelLog a b w (point ((N : ℝ) + 1 / 2) t)) := by
  let r : ℝ := N + 1 / 2
  have hSmooth : ContDiff ℝ 1 (point r) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff (n := 1)).mul contDiff_const)
  have hAC (T : ℝ) (_ : 0 < T) : AbsolutelyContinuousOnInterval (point r) (-T) T :=
    hSmooth.contDiffOn.absolutelyContinuousOnInterval
  have hUpper (t : ℝ) (x : ℂ) (hx : x ∈ a) (n : ℕ) : point r t ≠ -x - n := by
    intro he
    have H := congrArg Complex.re he
    rw [point_re, sub_re, neg_re, Complex.natCast_re] at H
    dsimp only [r] at H
    linarith [hFar x hx, Nat.cast_nonneg (α := ℝ) n]
  have hLower (t : ℝ) (n : ℕ) : point r t ≠ n := by
    intro he
    exact re_ne_of_half_natCast N n (by simpa only [point_re, Complex.natCast_re] using
      (congrArg Complex.re he))
  have hTails : HasVerticalTails (point r) :=
    ⟨r, r, Eventually.of_forall fun _ => rfl, Eventually.of_forall fun _ => rfl⟩
  have hI := integrable_of_vertical_tails a b w ha (point r) hAC hUpper hLower hw hTails
  have hd (t : ℝ) : deriv (point r) t = I := by
    have H : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    unfold point
    simpa only [one_mul] using ((H.mul_const I).const_add (r : ℂ)).deriv
  simpa only [hd] using hI

set_option maxHeartbeats 650000 in
/-- Closing the vertical contour gives the finite sum of enclosed residues. -/
private theorem integral_and_returnIntegral_eq_residue_sum_of_vertical
    (a b : Multiset ℂ) (w : ℂ) (ha : LowerParametersRegular a) (hb : LowerParametersRegular b)
    {L : ℝ → ℂ} (hL : GeneralizedVerticalBarnesContour a L) {B : ℝ}
    (hB : ∀ t, |(L t).re| ≤ B) (N : ℕ) (hN : B < N)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2) :
    ∀ᶠ T : ℝ in atTop,
      (∫ t in -T..T, deriv L t * barnesKernelLog a b w (L t)) +
        returnIntegral (barnesKernelLog a b w) (L T) (L (-T)) ((N : ℝ) + 1 / 2) =
      (2 * Real.pi * I * gammaProduct a / gammaProduct b) *
        ∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k := by
  classical
  let r : ℝ := N + 1 / 2
  let f := barnesKernelLog a b w
  let U : Set ℂ := {z | (∀ x ∈ a, ∀ n : ℕ, z ≠ -x - n) ∧ (∀ n : ℕ, z ≠ n)}
  have hU : ContinuousOn f U := fun z hz =>
    (differentiableAt_barnesKernelLog a b w z hz.1 hz.2).continuousAt.continuousWithinAt
  have hMap : ∀ t, L t ∈ U := by
    obtain ⟨hUpper, hLower⟩ := poleAvoidance_of_barnes_separates hL.2.1
    exact fun t => ⟨hUpper t, hLower t⟩
  let A : ℝ := 1 + ∑ x ∈ a.toFinset, |x.im|
  have hA : 0 < A := by
    have H : 0 ≤ ∑ x ∈ a.toFinset, |x.im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [A]
    linarith
  have hAbs (x : ℂ) (hx : x ∈ a) (n : ℕ) : |(-x - (n : ℂ)).im| < A := by
    have H : |x.im| ≤ ∑ y ∈ a.toFinset, |y.im| :=
      Finset.single_le_sum (f := fun y : ℂ => |y.im|)
        (fun y _ => abs_nonneg y.im) (by simpa using hx)
    simp only [sub_im, neg_im, Complex.natCast_im, sub_zero, abs_neg, A]
    linarith
  have hIm (T : ℝ) (hT : A < |T|) (z : ℂ) (hz : z.im = T) : z ∈ U := by
    constructor
    · intro x hx n he
      have hh := hAbs x hx n
      rw [← he, hz] at hh
      exact hT.not_ge hh.le
    · intro n he
      have hh := congrArg Complex.im he
      rw [hz, Complex.natCast_im] at hh
      rw [hh, abs_zero] at hT
      exact hA.not_gt hT
  have hRe (z : ℂ) (hz : z.re = r) : z ∈ U := by
    constructor
    · intro x hx n he
      have hh := congrArg Complex.re he
      rw [hz, sub_re, neg_re, Complex.natCast_re] at hh
      dsimp only [r] at hh
      linarith [hFar x hx, Nat.cast_nonneg (α := ℝ) n]
    · intro n he
      exact re_ne_of_half_natCast N n (by simpa only [hz, Complex.natCast_re] using
        (congrArg Complex.re he))
  obtain ⟨hLo, hHi⟩ := eventually_im_eq_of_vertical_tails hL.2.2
  filter_upwards [eventually_windingNumber_returnFromRight_of_barnes_separates hL.1 hL.2.2
    hL.2.1 hB N hN hFar, hLo, hHi, eventually_gt_atTop A] with T hW hl hh hAT
  have hT : 0 < T := hA.trans hAT
  have hab : -T ≤ T := by linarith
  have hClose := returnFromRight_closed (γ := L) (r := r) hab
  have hAC := absolutelyContinuous_returnFromRight (r := r) hab (hL.1 T hT)
  have hTop : segment ℝ (L T) (point r (L T).im) ⊆ U := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨d, -, rfl⟩
    exact hIm T (by simpa [abs_of_pos hT] using hAT) _
      ((im_lineMap_eq_of_same_im _ _ (by simp) _).trans hh)
  have hBottom : segment ℝ (point r (L (-T)).im) (L (-T)) ⊆ U := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨d, -, rfl⟩
    exact hIm (-T) (by simpa [abs_of_pos hT] using hAT) _
      ((im_lineMap_eq_of_same_im _ _ (by simp) _).trans (by simpa using hl))
  have hRight : segment ℝ (point r (L T).im) (point r (L (-T)).im) ⊆ U := by
    rw [segment_eq_image_lineMap]
    rintro z ⟨d, -, rfl⟩
    exact hRe _ ((re_lineMap_eq_of_same_re _ _ (by simp) _).trans (by simp))
  have hMap' := mapsTo_returnFromRight (fun t (_ : t ∈ Icc (-T) T) => hMap t)
    hTop hRight hBottom
  have hClosedRes := integral_closed_eq_residue_sum a b w ha hb _ hAC hClose N
    (by
      intro t ht
      rw [uIcc_of_le (by linarith : -T ≤ T + 1 + 1 + 1)] at ht
      exact hMap' ht) hW.1 hW.2
  have he := MeijerGContour.integral_returnFromRight hab (hL.1 T hT) hU (fun t _ => hMap t)
    hTop hRight hBottom
  simp only [smul_eq_mul] at he
  exact he.symm.trans hClosedRes

set_option maxHeartbeats 650000 in
/-- The original contour integral equals the residue contribution plus the right-line integral. -/
private theorem integral_eq_residue_sum_add_rightLine (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b)
    {L : ℝ → ℂ} (hL : GeneralizedVerticalBarnesContour a L) {B : ℝ}
    (hB : ∀ t, |(L t).re| ≤ B) (N : ℕ) (hN : B < N)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    (∫ t : ℝ, deriv L t * barnesKernelLog a b w (L t)) =
      (2 * Real.pi * I * gammaProduct a / gammaProduct b) *
        ∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k +
      rightLineIntegral a b w ((N : ℝ) + 1 / 2) := by
  let r : ℝ := N + 1 / 2
  let f := barnesKernelLog a b w
  let P := meijerHypergeomData a.toList b.toList
  have hP : P.Valid := valid_meijerHypergeomData (by simpa using ha)
  have hEq : f = meijerGKernelLog P w := by
    funext z
    simpa [f, P] using eq_meijerGKernelLog a.toList b.toList w z
  have hgap : 0 < P.verticalGap w := sub_pos.mpr hw |>.trans_eq
    (verticalGap_meijerHypergeomData a b w).symm
  obtain ⟨hAvoidUpper, hAvoidLower⟩ := poleAvoidance_of_barnes_separates hL.2.1
  have hI := integrable_of_vertical_tails a b w ha L hL.1 hAvoidUpper hAvoidLower hw hL.2.2
  have hIr := integrable_rightLineKernel a b w ha N hFar hw
  obtain ⟨u, v, hu, hv⟩ := hL.2.2
  have hIL : Tendsto (fun T => ∫ t in -T..T, deriv L t * f (L t)) atTop
      (𝓝 (∫ t : ℝ, deriv L t * f (L t))) :=
    intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have hIR : Tendsto (fun T : ℝ => ∫ t in -T..T, I * f (point r t)) atTop
      (𝓝 (rightLineIntegral a b w r)) :=
    intervalIntegral_tendsto_integral hIr tendsto_neg_atTop_atBot tendsto_id
  have hU := tendsto_kernel_horizontal_integral P hP w hgap v r (d := 1) (by simp)
  have hD := tendsto_kernel_horizontal_integral P hP w hgap r u (d := -1) (by simp)
  simp only [one_mul, neg_one_mul, ← hEq] at hU hD
  have hLim := ((hIL.add hU).sub hIR).add hD
  simp only [add_zero] at hLim
  have hRes := integral_and_returnIntegral_eq_residue_sum_of_vertical a b w ha hb hL hB N hN hFar
  have hEv :
      ∀ᶠ T : ℝ in atTop, ((∫ t in -T..T, deriv L t * f (L t)) +
          (∫ t in v..r, f (point t T))) -
            (∫ t in -T..T, I * f (point r t)) + (∫ t in r..u, f (point t (-T))) =
        (2 * π * I * gammaProduct a / gammaProduct b) *
          ∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k := by
    filter_upwards [hRes, hv, tendsto_neg_atTop_atBot.eventually hu] with T hT hTop hBot
    have hl : L (-T) = point u (-T) := hBot
    have hh : L T = point v T := hTop
    change (∫ t in -T..T, deriv L t * f (L t)) + returnIntegral f (L T) (L (-T)) r = _ at hT
    rw [returnIntegral_eq_coordinates, hh, hl] at hT
    simp only [point_re, point_im, intervalIntegral.integral_symm (-T) T,
      intervalIntegral.integral_const_mul] at hT
    simp only [intervalIntegral.integral_const_mul]
    linear_combination hT
  exact sub_eq_iff_eq_add.mp (tendsto_nhds_unique_of_eventuallyEq hLim tendsto_const_nhds hEv)

/-- The normalized Barnes value splits into a partial series and a right-line remainder. -/
private theorem eq_sum_add_rightLine (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b)
    {L : ℝ → ℂ} (hL : GeneralizedVerticalBarnesContour a L) {B : ℝ}
    (hB : ∀ t, |(L t).re| ≤ B) (N : ℕ) (hN : B < N)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    barnesHypergeometricLog a b L w =
      (∑ k ∈ Finset.range (N + 1), generalizedHypergeometricCoeff a b k * (-exp w) ^ k) +
        gammaProduct b / (2 * π * I * gammaProduct a) *
          rightLineIntegral a b w ((N : ℝ) + 1 / 2) := by
  obtain ⟨hUpper, hLower⟩ := poleAvoidance_of_barnes_separates hL.2.1
  have hI := integrable_of_vertical_tails a b w ha L hL.1 hUpper hLower hw hL.2.2
  have hLim : Tendsto (fun T : ℝ => ∫ t in -T..T, deriv L t * barnesKernelLog a b w (L t))
      atTop (𝓝 (∫ t, deriv L t * barnesKernelLog a b w (L t))) :=
    intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have hShift := integral_eq_residue_sum_add_rightLine a b w ha hb hL hB N hN hFar hw
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNorm : gammaProduct b / (2 * π * I * gammaProduct a) *
      (2 * π * I * gammaProduct a / gammaProduct b) = 1 := by
    field_simp [hπ, I_ne_zero, gammaProduct_ne_zero ha, gammaProduct_ne_zero hb]
  rw [barnesHypergeometricLog, hLim.limUnder_eq, hShift, mul_add, ← mul_assoc, hNorm, one_mul]

/-- Sufficiently distant cutoffs lie beyond the left poles. -/
private theorem exists_eventually_rightCutoff (a : Multiset ℂ) (B : ℝ) :
    ∀ᶠ M : ℕ in atTop, B < (M : ℝ) ∧ ∀ x ∈ a, -x.re < (M : ℝ) + 1 / 2 := by
  classical
  let R : ℝ := max B (1 + ∑ x ∈ a.toFinset, |x.re|)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)] with M hM
  refine ⟨(le_max_left _ _).trans_lt hM, fun x hx => ?_⟩
  have hAbs : |x.re| ≤ ∑ y ∈ a.toFinset, |y.re| :=
    Finset.single_le_sum (f := fun y : ℂ => |y.re|)
      (fun y _ => abs_nonneg y.re) (by simpa using hx)
  have hMR := (le_max_right B _).trans_lt hM
  linarith [neg_le_abs x.re]



set_option maxHeartbeats 600000 in
/-- The return integral vanishes as the half-integer cutoff tends right. -/
private theorem tendsto_rightLineIntegral_at_halfIntegers (a b : Multiset ℂ) (w : ℂ)
    (ha : LowerParametersRegular a)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0))
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    Tendsto (fun n : ℕ => rightLineIntegral a b w ((n : ℝ) + 1 / 2)) atTop (𝓝 0) := by
  let P := meijerHypergeomData a.toList b.toList
  have hP : P.Valid := valid_meijerHypergeomData (by simpa using ha)
  have hgap : 0 < P.verticalGap w := by
    change 0 < (meijerHypergeomData a.toList b.toList).verticalGap w
    rw [verticalGap_meijerHypergeomData]
    exact sub_pos.mpr hw
  have hReg := meijerHypergeomData_right_region a b w h
  have hEq : barnesKernelLog a b w = meijerGKernelLog P w := by
    funext z
    simpa [P] using eq_meijerGKernelLog a.toList b.toList w z
  have hsine (b : ℂ) (hb : b ∈ P.b.take P.m) : Real.sin (π * (b.re - 1 / 2)) ≠ 0 := by
    have hb0 : b = 0 := by simpa [P, meijerHypergeomData] using hb
    norm_num [hb0, show π * -(1 / 2 : ℝ) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  obtain ⟨C, hC, K, ε, hε, T, hbound⟩ :=
    exists_meijerGKernelLog_right_line_bound P hP w hsine hReg
  let x (n : ℕ) : ℝ := n + 1 / 2
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let g (t : ℝ) := (1 + |t|) ^ K * Real.exp (-(P.verticalGap w * |t|))
  have hg : Integrable g := DLMF.Gamma.integrable_one_add_abs_pow_mul_exp_neg hgap K
  let B (r : ℝ) := C * (1 + r) ^ K * Real.exp (-ε * r)
  have hB : Tendsto (fun n => B (x n)) atTop (𝓝 0) := by
    have hb := ((BarnesResidue.tendsto_one_add_pow_mul_exp_neg hε K).comp hx).const_mul C
    simpa only [B, Function.comp_apply, neg_mul, mul_assoc, mul_zero] using hb
  have hLim := hB.mul_const (∫ t, g t)
  rw [zero_mul] at hLim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
  filter_upwards [hx.eventually (eventually_ge_atTop T),
    exists_eventually_rightCutoff a 0] with n hn hFar
  have hI := integrable_rightLineKernel a b w ha n hFar.2 hw
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono hI.norm (hg.const_mul _)
  intro t
  have hPoint := hbound (point (x n) t) (by rwa [point_re]) ⟨n, by rw [point_re]⟩
  simpa only [hEq, point_re, point_im, norm_mul, norm_I, one_mul, g, B, neg_mul] using hPoint

/-- Closing to the right recovers the generalized hypergeometric function. -/
private theorem eq_generalizedHypergeometric_of_right_region (a b : Multiset ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (L : ℝ → ℂ)
    (hL : GeneralizedVerticalBarnesContour a L) (w : ℂ)
    (h : a.card ≤ b.card ∨ (a.card = b.card + 1 ∧ w.re < 0))
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    barnesHypergeometricLog a b L w = generalizedHypergeometric a b (-exp w) := by
  let c := gammaProduct b / (2 * π * I * gammaProduct a)
  have hs : HasSum (fun k : ℕ => generalizedHypergeometricCoeff a b k * (-exp w) ^ k)
      (generalizedHypergeometric a b (-exp w)) := by
    rcases h with h | ⟨h, hw⟩
    · exact generalizedHypergeometric_hasSum_entire h hb _
    · exact generalizedHypergeometric_hasSum_disk h.le hb (by
        rw [norm_neg, norm_exp, Real.exp_lt_one_iff]
        exact hw)
  have ht := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add
    ((tendsto_rightLineIntegral_at_halfIntegers a b w ha h hw).const_mul c)
  simp only [mul_zero, add_zero] at ht
  obtain ⟨B, -, hB⟩ :=
    exists_abs_re_le_of_vertical_tails (continuous_of_locally_absolutelyContinuous hL.1) hL.2.2
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_
  filter_upwards [exists_eventually_rightCutoff a B] with n hn
  exact eq_sum_add_rightLine a b w ha hb hL hB n hn.1 hn.2 hw

/-- The vertical logarithmic Barnes representation is analytic in its convergence region. -/
private theorem analyticOnNhd_barnesHypergeometricLog_vertical (a b : Multiset ℂ)
    (ha : LowerParametersRegular a) {L : ℝ → ℂ}
    (hL : GeneralizedVerticalBarnesContour a L) :
    AnalyticOnNhd ℂ (barnesHypergeometricLog a b L)
      {w : ℂ | |w.im| < (a.card + 1 - b.card : ℝ) * π / 2} := by
  let U : Set ℂ := {w : ℂ | |w.im| < (a.card + 1 - b.card : ℝ) * π / 2}
  let c (t : ℝ) := deriv L t * barnesKernelLog a b 0 (L t)
  let A := gammaProduct b / (2 * π * I * gammaProduct a)
  have he (z : ℂ) (t : ℝ) : c t * exp (L t * z) = deriv L t * barnesKernelLog a b z (L t) := by
    simp only [c, barnesKernelLog, mul_zero, exp_zero, mul_one, mul_assoc]
  have hU : IsOpen U := isOpen_lt continuous_im.abs continuous_const
  have hc : Continuous L := continuous_of_locally_absolutelyContinuous hL.1
  obtain ⟨hUpper, hLower⟩ := poleAvoidance_of_barnes_separates hL.2.1
  have hInt (w : ℂ) (hw : w ∈ U) :
      Integrable (fun t => deriv L t * barnesKernelLog a b w (L t)) :=
    integrable_of_vertical_tails a b w ha L hL.1 hUpper hLower hw hL.2.2
  have hI (w : ℂ) (hw : w ∈ U) : Integrable (fun t => c t * exp (L t * w)) := by
    simpa only [he] using hInt w hw
  have hBarnesEq : EqOn (barnesHypergeometricLog a b L)
      (fun z => A * ∫ t : ℝ, c t * exp (L t * z)) U := by
    intro w hw
    have H : Tendsto (fun T : ℝ => ∫ t in -T..T, deriv L t * barnesKernelLog a b w (L t))
        atTop (𝓝 (∫ t, deriv L t * barnesKernelLog a b w (L t))) :=
      intervalIntegral_tendsto_integral (hInt w hw) tendsto_neg_atTop_atBot tendsto_id
    rw [barnesHypergeometricLog, H.limUnder_eq]
    simp only [A, he]
  apply DifferentiableOn.analyticOnNhd _ hU
  refine DifferentiableOn.congr ?_ hBarnesEq
  intro w hw
  have hdiff := (MeasureTheory.integrable_and_hasDerivAt_integral_mul_exp
    hU L c hc.aestronglyMeasurable hI hw).2
  exact (hdiff.const_mul A).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 600000 in
/-- The balanced Barnes representation agrees with the generalized hypergeometric function. -/
private theorem eq_generalizedHypergeometric_of_balanced (a b : Multiset ℂ)
    (ha : LowerParametersRegular a) (hb : LowerParametersRegular b) (L : ℝ → ℂ)
    (hL : GeneralizedVerticalBarnesContour a L) (w : ℂ)
    (h : a.card = b.card + 1)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    barnesHypergeometricLog a b L w = generalizedHypergeometric a b (-exp w) := by
  let U : Set ℂ := {z : ℂ | |z.im| < π}
  let F := barnesHypergeometricLog a b L
  let G (z : ℂ) := generalizedHypergeometric a b (-exp z)
  have hImMax : (a.card + 1 - b.card : ℝ) * π / 2 = π := by
    rw [h, Nat.cast_add, Nat.cast_one]
    ring
  have hF : AnalyticOnNhd ℂ F U := by
    simpa only [hImMax] using analyticOnNhd_barnesHypergeometricLog_vertical a b ha hL
  have hG : AnalyticOnNhd ℂ G U := by
    intro z hz
    have hCut : -exp z ∈ cutPlane := by
      apply mem_cutPlane.mpr
      simpa only [sub_neg_eq_add, ofReal_one] using
        TauCeti.ofReal_add_mem_slitPlane (exp_mem_slitPlane_of_abs_im_lt hz)
          (show (0 : ℝ) ≤ 1 by norm_num)
    have hExp : AnalyticAt ℂ (fun v : ℂ => exp v) z := analyticAt_id.cexp
    have hNeg : AnalyticAt ℂ (fun v : ℂ => -v) (exp z) := analyticAt_id.neg
    have hInner := hNeg.comp (f := fun v : ℂ => exp v) hExp
    exact (analyticOnNhd_generalizedHypergeometric_cutPlane h.le _ hCut).comp
      (f := fun v : ℂ => -exp v) hInner
  have hPoly : U = imCLM ⁻¹' Ioo (-π) π := by
    ext z
    change |z.im| < π ↔ -π < z.im ∧ z.im < π
    exact abs_lt
  have hU : IsOpen U := by rw [hPoly]; exact isOpen_Ioo.preimage imCLM.continuous
  have hConn : IsPreconnected U := by
    rw [hPoly]
    exact ((convex_Ioo (-π) π).linear_preimage imCLM.toLinearMap).isPreconnected
  let z₀ : ℂ := -1
  have hz₀ : z₀ ∈ U := by simpa [U, z₀] using Real.pi_pos
  have hz₀Re : z₀ ∈ {z : ℂ | z.re < 0} := by simp [z₀]
  have hNear : F =ᶠ[𝓝 z₀] G := by
    filter_upwards [hU.mem_nhds hz₀, (isOpen_lt continuous_re continuous_const).mem_nhds hz₀Re]
      with z hz hRe
    exact eq_generalizedHypergeometric_of_right_region a b ha hb L hL z (Or.inr ⟨h, hRe⟩)
      (by rw [hImMax]; exact hz)
  have hwU : w ∈ U := by
    change |w.im| < π
    rwa [← hImMax]
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hConn hz₀ hNear hwU



/-- An angular margin yields a kernel norm bound. -/
private theorem barnesKernelNorm_le_of_angle (a b : Multiset ℂ) {θ : ℝ} {w s : ℂ}
    (hw : |w.im| ≤ θ) :
    ‖barnesKernelLog a b w s‖ ≤ Real.exp (s.re * w.re) *
      (‖barnesKernelLog a b ((θ : ℂ) * I) s‖ + ‖barnesKernelLog a b (-(θ : ℂ) * I) s‖) := by
  let c := gammaProduct (shiftParameters a s) / gammaProduct (shiftParameters b s) * Gamma (-s)
  have he (v : ℂ) :
      ‖barnesKernelLog a b v s‖ = ‖c‖ * Real.exp (s.re * v.re - s.im * v.im) := by
    rw [barnesKernelLog, norm_mul, norm_exp, mul_re]
  simp only [he, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_self,
    mul_add, neg_re, neg_im, neg_zero, add_zero, zero_sub]
  have hw₁ := (abs_le.mp hw).1
  have hw₂ := (abs_le.mp hw).2
  by_cases hs : 0 ≤ s.im
  · have hDiff : s.re * w.re - s.im * w.im ≤ s.re * w.re - s.im * (-θ) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hw₁ hs) _
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDiff) (norm_nonneg _))
    rw [sub_eq_add_neg, Real.exp_add]
    nlinarith only [mul_nonneg (Real.exp_pos (s.re * w.re)).le
      (mul_nonneg (norm_nonneg c) (Real.exp_pos (-(s.im * θ))).le)]
  · have hs' : s.im ≤ 0 := le_of_not_ge hs
    have hDiff : s.re * w.re - s.im * w.im ≤ s.re * w.re - s.im * θ :=
      sub_le_sub_left (mul_le_mul_of_nonpos_left hw₂ hs') _
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hDiff) (norm_nonneg _))
    rw [sub_eq_add_neg, Real.exp_add]
    nlinarith only [mul_nonneg (Real.exp_pos (s.re * w.re)).le
      (mul_nonneg (norm_nonneg c) (Real.exp_pos (-(s.im * -θ))).le)]

/-- The angular bound controls the right-line integral uniformly. -/
private theorem exists_rightLineIntegral_norm_le_of_angle (a b : Multiset ℂ)
    (ha : LowerParametersRegular a) (N : ℕ)
    (hFar : ∀ x ∈ a, -x.re < (N : ℝ) + 1 / 2)
    {θ : ℝ} (hθ : 0 ≤ θ) (hgap : θ < (a.card + 1 - b.card : ℝ) * π / 2) :
    ∃ C ≥ 0, ∀ w : ℂ, |w.im| ≤ θ →
      ‖rightLineIntegral a b w ((N : ℝ) + 1 / 2)‖ ≤ C * Real.exp (((N : ℝ) + 1 / 2) * w.re) := by
  let R : ℝ := N + 1 / 2
  let f (w : ℂ) (t : ℝ) := I * barnesKernelLog a b w (point R t)
  let g (t : ℝ) := ‖f ((θ : ℂ) * I) t‖ + ‖f (-(θ : ℂ) * I) t‖
  have hIpos : Integrable (f ((θ : ℂ) * I)) :=
    integrable_rightLineKernel a b _ ha N hFar (by simpa [abs_of_nonneg hθ] using hgap)
  have hIneg : Integrable (f (-(θ : ℂ) * I)) :=
    integrable_rightLineKernel a b _ ha N hFar (by simpa [abs_of_nonneg hθ] using hgap)
  have hIg : Integrable g := hIpos.norm.add hIneg.norm
  refine ⟨∫ t, g t, integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro w hw
  have hIf := integrable_rightLineKernel a b w ha N hFar (hw.trans_lt hgap)
  change ‖∫ t, f w t‖ ≤ (∫ t, g t) * Real.exp (R * w.re)
  apply (norm_integral_le_integral_norm (f w)).trans
  rw [mul_comm, ← integral_const_mul]
  apply integral_mono hIf.norm (hIg.const_mul _)
  intro t
  simpa only [f, g, norm_mul, norm_I, one_mul, point_re] using
    barnesKernelNorm_le_of_angle a b (s := point R t) hw

end BarnesKernel

open BarnesKernel

/-- The absolutely integrable logarithmic Barnes kernel on an upward contour. -/
theorem integrable_barnesKernelLog_of_verticalContour {a b : Multiset ℂ} {w : ℂ}
    (ha : LowerParametersRegular a) {L : ℝ → ℂ}
    (hL : GeneralizedVerticalBarnesContour a L)
    (hw : |w.im| < (a.card + 1 - b.card : ℝ) * π / 2) :
    Integrable (fun t => deriv L t * barnesKernelLog a b w (L t)) := by
  obtain ⟨hUpper, hLower⟩ := BarnesKernel.poleAvoidance_of_barnes_separates hL.2.1
  exact integrable_of_vertical_tails a b w ha L hL.1 hUpper hLower hw hL.2.2

/-- An absolutely integrable Barnes contour value as an ordinary integral over the real line. -/
theorem barnesHypergeometricLog_eq_integral {a b : Multiset ℂ} {w : ℂ} {L : ℝ → ℂ}
    (hI : Integrable (fun t => deriv L t * barnesKernelLog a b w (L t))) :
    barnesHypergeometricLog a b L w =
      ∫ t, (gammaProduct b / (2 * π * I * gammaProduct a)) *
        (deriv L t * barnesKernelLog a b w (L t)) := by
  have hLim : Tendsto (fun T : ℝ => ∫ t in -T..T, deriv L t * barnesKernelLog a b w (L t))
      atTop (𝓝 (∫ t, deriv L t * barnesKernelLog a b w (L t))) :=
    intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  rw [barnesHypergeometricLog, hLim.limUnder_eq, integral_const_mul]

/-- The full vertical convergence sector; for p=q or p=q+1 it gives the principal continued
function. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_vertical (a b : Multiset ℂ) (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (L : ℝ → ℂ) (hL : GeneralizedVerticalBarnesContour a L) (w : ℂ)
    (hpq : b.card < a.card + 1)
    (harg : |w.im| < (a.card + 1 - b.card : ℝ) * Real.pi / 2) :
    HasBarnesValueLog a b L w (barnesHypergeometricLog a b L w) ∧
    (a.card ≤ b.card + 1 → barnesHypergeometricLog a b L w =
        generalizedHypergeometric a b (-Complex.exp w)) := by
  obtain ⟨hUpper, hLower⟩ := BarnesKernel.poleAvoidance_of_barnes_separates hL.2.1
  have hi := integrable_of_vertical_tails a b w ha L hL.1 hUpper hLower harg hL.2.2
  refine ⟨hasBarnesValueLog_self_of_integrable a b w ha hb L hi, fun h => ?_⟩
  by_cases h' : a.card ≤ b.card
  · have hEq : a.card = b.card := le_antisymm h' (Nat.le_of_lt_succ hpq)
    exact eq_generalizedHypergeometric_of_right_region a b ha hb L hL w (Or.inl hEq.le) harg
  · exact eq_generalizedHypergeometric_of_balanced a b ha hb L hL w (by omega) harg

set_option linter.unusedVariables false in
set_option maxHeartbeats 600000 in
/-- For p>q+1 the divergent formal series is the Barnes value asymptotic on every closed proper
logarithmic sector. -/
@[dlmf 16.5.E1]
theorem generalizedHypergeometric_barnes_formal_asymptotic (a b : Multiset ℂ)
    (ha : LowerParametersRegular a)
    (hb : LowerParametersRegular b)
    (hpq : b.card + 1 < a.card) (L : ℝ → ℂ) (hL : GeneralizedVerticalBarnesContour a L)
    (N : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδpq : δ < a.card + 1 - b.card) :
    Asymptotics.IsBigO (generalizedZeroLogSector ((a.card + 1 - b.card - δ) * Real.pi / 2))
      (fun w => barnesHypergeometricLog a b L w -
        ∑ n ∈ Finset.range N, generalizedHypergeometricCoeff a b n * (-Complex.exp w) ^ n)
      (fun w : ℂ => Real.exp (N * w.re)) := by
  let θ : ℝ := (a.card + 1 - b.card - δ) * π / 2
  have hθ : 0 ≤ θ := by
    exact (div_pos (mul_pos (sub_pos.mpr hδpq) Real.pi_pos) (by norm_num)).le
  have hgap : θ < (a.card + 1 - b.card : ℝ) * π / 2 := by
    dsimp only [θ]
    linarith [mul_pos hδ Real.pi_pos]
  obtain ⟨B, -, hB⟩ :=
    exists_abs_re_le_of_vertical_tails (continuous_of_locally_absolutelyContinuous hL.1) hL.2.2
  obtain ⟨M, ⟨hMB, hFar⟩, hNM⟩ := ((exists_eventually_rightCutoff a B).and
    (eventually_ge_atTop N)).exists
  obtain ⟨C, hC, hLine⟩ := exists_rightLineIntegral_norm_le_of_angle a b ha M hFar hθ hgap
  let c := gammaProduct b / (2 * π * I * gammaProduct a)
  let d (k : ℕ) := generalizedHypergeometricCoeff a b k
  let A : ℝ := ∑ k ∈ Finset.Ico N (M + 1), ‖d k‖
  change Asymptotics.IsBigO (generalizedZeroLogSector θ) _ _
  refine Asymptotics.IsBigO.of_bound (A + ‖c‖ * C) ?_
  have hRe : ∀ᶠ w : ℂ in generalizedZeroLogSector θ, w.re ≤ 0 := by
    apply Filter.Eventually.filter_mono inf_le_left
    exact preimage_mem_comap (eventually_le_atBot (0 : ℝ))
  have hAngle : ∀ᶠ w : ℂ in generalizedZeroLogSector θ, |w.im| ≤ θ :=
    (show ∀ᶠ w : ℂ in 𝓟 {w : ℂ | |w.im| ≤ θ}, |w.im| ≤ θ by simp).filter_mono inf_le_right
  filter_upwards [hRe, hAngle] with w hw hwθ
  have hS := eq_sum_add_rightLine a b w ha hb hL hB M hMB hFar (hwθ.trans_lt hgap)
  have hTerms : (∑ k ∈ Finset.range (M + 1), d k * (-exp w) ^ k) -
      (∑ k ∈ Finset.range N, d k * (-exp w) ^ k) =
        ∑ k ∈ Finset.Ico N (M + 1), d k * (-exp w) ^ k :=
    (Finset.sum_Ico_eq_sub _ (by omega : N ≤ M + 1)).symm
  have hPowers (k : ℕ) (hk : k ∈ Finset.Ico N (M + 1)) :
      ‖d k * (-exp w) ^ k‖ ≤ ‖d k‖ * Real.exp (N * w.re) := by
    rw [norm_mul, norm_pow, norm_neg, norm_exp, ← Real.exp_nat_mul]
    have hk' : (N : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk' hw))
      (norm_nonneg _)
  have hSumBound : ‖∑ k ∈ Finset.Ico N (M + 1), d k * (-exp w) ^ k‖ ≤
      A * Real.exp (N * w.re) :=
    (norm_sum_le _ _).trans (by
      dsimp only [A]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hPowers)
  have hR : (N : ℝ) ≤ (M : ℝ) + 1 / 2 := by
    have H : (N : ℝ) ≤ M := by exact_mod_cast hNM
    linarith
  have hError : ‖c * rightLineIntegral a b w ((M : ℝ) + 1 / 2)‖ ≤
      ‖c‖ * C * Real.exp (N * w.re) := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hLine w hwθ).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hR hw)) hC)) (norm_nonneg _)
  have he : barnesHypergeometricLog a b L w - ∑ k ∈ Finset.range N, d k * (-exp w) ^ k =
      (∑ k ∈ Finset.Ico N (M + 1), d k * (-exp w) ^ k) +
        c * rightLineIntegral a b w ((M : ℝ) + 1 / 2) := by
    change barnesHypergeometricLog a b L w = (∑ k ∈ Finset.range (M + 1), d k * (-exp w) ^ k) +
      c * rightLineIntegral a b w ((M : ℝ) + 1 / 2) at hS
    rw [hS, add_sub_right_comm, hTerms]
  change ‖barnesHypergeometricLog a b L w - ∑ k ∈ Finset.range N, d k * (-exp w) ^ k‖ ≤ _
  rw [he, Real.norm_of_nonneg (Real.exp_pos _).le, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hSumBound hError)

end DLMF.Hypergeometric
