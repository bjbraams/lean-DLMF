/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.CoalescingSaddles.Basic.CanonicalIntegrals
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContoursAndSymmetries
import DLMF.CoalescingSaddles.CanonicalIntegrals.ContourRotation
import DLMFMathlib.Analysis.Integral.OscillatoryPhase
import DLMFMathlib.Analysis.Integral.SymmetricSquares
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Integral formulas for the squared modulus of the Pearcey integral

DLMF 36.9.4 and 36.9.5 express the squared modulus of the Pearcey integral as an integral of
the fold canonical integral. For the finite symmetric cutoff, Fubini gives one cubic integral
on each section of the integration square in the half-sum and half-difference coordinates.
A uniform cubic bound controls the sections near zero, and the first-derivative estimate
bounds them by a constant times `u⁻³` at infinity. Dominated convergence then gives the formulas.
-/

public section

open Complex Filter Set MeasureTheory DLMF.Core
open scoped Real Topology Interval ComplexConjugate ENNReal

noncomputable section

namespace DLMF.CoalescingSaddles

/-- Quartic phase of the Pearcey integral. -/
private def pearceyPhase (x y t : ℝ) : ℝ := t ^ 4 + y * t ^ 2 + x * t
/-- Exponential of the imaginary Pearcey phase. -/
private def pearceyIntegrand (x y t : ℝ) : ℂ := exp ((pearceyPhase x y t : ℂ) * I)

/-- Continuity of the Pearcey integrand. -/
private theorem continuous_pearceyIntegrand (x y : ℝ) : Continuous (pearceyIntegrand x y) := by
  unfold pearceyIntegrand pearceyPhase
  fun_prop

/-- Half-length of the section in sum and difference coordinates. -/
private abbrev pearceySectionLength := Complex.symmetricSquareSectionLength

/-- One-dimensional section of the truncated conjugate product. -/
private abbrev pearceySection (swap : Bool) (x y R u : ℝ) : ℂ :=
  Complex.symmetricSquareSection swap (pearceyIntegrand x y) R u

/-- Integrating the section recovers the conjugate product with its Jacobian. -/
private theorem integral_pearceySection (x y R : ℝ) (hR : 0 ≤ R) (swap : Bool) :
    Integrable (pearceySection swap x y R) ∧
      ((‖∫ t in -R..R, pearceyIntegrand x y t‖ ^ 2 : ℝ) : ℂ) =
        2 * ∫ u : ℝ, pearceySection swap x y R u :=
  Complex.normSq_intervalIntegral_eq_integral_symmetricSquareSection
    (continuous_pearceyIntegrand x y) hR swap

/-- Constant term after reducing the phase difference to a cubic. -/
private def pearceyCubicOffset (swap : Bool) (x : ℝ) : ℝ := if swap then 0 else x

/-- Linear coefficient in the cubic phase difference. -/
private def pearceyCubicLinear (swap : Bool) (x y u : ℝ) : ℝ :=
  8 * u ^ 3 + 4 * u * y + 2 * pearceyCubicOffset swap x

/-- Cubic phase in the integration coordinate. -/
private def pearceyCubicPhase (swap : Bool) (x y u v : ℝ) : ℝ :=
  8 * u * v ^ 3 + pearceyCubicLinear swap x y u * v

/-- Constant phase factor of a cubic section. -/
private def pearceySectionFactor (swap : Bool) (x u : ℝ) : ℂ :=
  exp (((if swap then 2 * x * u else 0 : ℝ) : ℂ) * I)

/-- The constant phase factor has norm one. -/
private theorem pearceySectionFactor_norm (swap : Bool) (x u : ℝ) :
    ‖pearceySectionFactor swap x u‖ = 1 := norm_exp_ofReal_mul_I _

/-- A section is a phase factor times a cubic oscillatory integral. -/
private theorem pearceySection_eq_cubic (swap : Bool) (x y R u : ℝ) :
    pearceySection swap x y R u = pearceySectionFactor swap x u *
      ∫ v in -(pearceySectionLength R u)..pearceySectionLength R u,
        exp ((pearceyCubicPhase swap x y u v : ℂ) * I) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  cases swap <;> simp only [pearceySectionFactor, pearceyIntegrand, pearceyPhase, pearceyCubicPhase,
    pearceyCubicLinear, pearceyCubicOffset, Bool.false_eq_true, ite_false, ite_true, ← exp_conj,
    map_mul, conj_ofReal, conj_I, ← exp_add]
  all_goals
    congr 1
    push_cast
    ring

/-- Transformation of the section under reversal of the outer coordinate. -/
private theorem pearceySection_neg (swap : Bool) (x y R u : ℝ) :
    pearceySection swap x y R (-u) = pearceySection swap (-x) y R u := by
  have hL : symmetricSquareSectionLength R (-u) = symmetricSquareSectionLength R u := by
    simp only [symmetricSquareSectionLength, abs_neg]
  unfold pearceySection Complex.symmetricSquareSection
  rw [hL]
  set L := pearceySectionLength R u
  set F : ℝ → ℂ := fun v => if swap then
    pearceyIntegrand (-x) y (v + u) * conj (pearceyIntegrand (-x) y (v - u))
    else pearceyIntegrand (-x) y (u + v) * conj (pearceyIntegrand (-x) y (u - v))
  change (∫ v in -L..L, _) = ∫ v in -L..L, F v
  have hsym : (∫ v in -L..L, F (-v)) = ∫ v in -L..L, F v := by
    rw [intervalIntegral.integral_comp_neg (f := F), neg_neg]
  rw [← hsym]
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  have he (t : ℝ) : pearceyIntegrand x y (-t) = pearceyIntegrand (-x) y t := by
    have hphase : pearceyPhase x y (-t) = pearceyPhase (-x) y t := by
      unfold pearceyPhase
      ring
    simp only [pearceyIntegrand, hphase]
  cases swap
  · change pearceyIntegrand x y (-u + v) * conj (pearceyIntegrand x y (-u - v)) =
      pearceyIntegrand (-x) y (u + -v) * conj (pearceyIntegrand (-x) y (u - -v))
    rw [show -u + v = -(u + -v) by ring, show -u - v = -(u - -v) by ring, he, he]
  · change pearceyIntegrand x y (v + -u) * conj (pearceyIntegrand x y (v - -u)) =
      pearceyIntegrand (-x) y (-v + u) * conj (pearceyIntegrand (-x) y (-v - u))
    rw [show v + -u = -(-v + u) by ring, show v - -u = -(-v - u) by ring, he, he]

/-- Scale reducing the cubic section to a fold integral. -/
private def pearceySectionScale (u : ℝ) : ℝ := 2 * u ^ (1 / 3 : ℝ)

/-- The section scale is positive for positive outer coordinate. -/
private theorem pearceySectionScale_pos {u : ℝ} (hu : 0 < u) : 0 < pearceySectionScale u := by
  unfold pearceySectionScale
  positivity

/-- The cube of the scale gives the cubic coefficient. -/
private theorem pearceySectionScale_cube {u : ℝ} (hu : 0 ≤ u) :
    pearceySectionScale u ^ 3 = 8 * u := by
  rw [pearceySectionScale, mul_pow, ← Real.rpow_mul_natCast hu]
  norm_num

/-- Argument of the normalized fold integral. -/
private def pearceyFoldArgument (swap : Bool) (x y u : ℝ) : ℝ :=
  pearceyCubicLinear swap x y u / pearceySectionScale u

/-- Limiting section after removing the symmetric cutoff. -/
private def pearceySectionLimit (swap : Bool) (x y u : ℝ) : ℂ :=
  (pearceySectionFactor swap x u / (pearceySectionScale u : ℂ)) *
    cuspoidIntegral 1 ![pearceyFoldArgument swap x y u]

/-- Rescaling converts a section to a truncated fold integral. -/
private theorem pearceySection_eq_scaled (swap : Bool) (x y R : ℝ) {u : ℝ} (hu : 0 < u) :
    pearceySection swap x y R u =
      (pearceySectionFactor swap x u / (pearceySectionScale u : ℂ)) *
        ∫ v in -(pearceySectionLength R u * pearceySectionScale u)..
          (pearceySectionLength R u * pearceySectionScale u),
          exp (I * cuspoidPotential 1 (v : ℂ) ![pearceyFoldArgument swap x y u]) := by
  let s := pearceySectionScale u
  have hs : 0 < s := pearceySectionScale_pos hu
  have hs3 : s ^ 3 = 8 * u := pearceySectionScale_cube hu.le
  have hf (v : ℝ) : cuspoidPotential 1 ((v * s : ℝ) : ℂ) ![pearceyFoldArgument swap x y u] =
      (pearceyCubicPhase swap x y u v : ℂ) := by
    simp only [cuspoidPotential, Fin.sum_univ_one, Matrix.cons_val_zero, Fin.val_zero,
      Nat.zero_add, pow_one, pearceyCubicPhase]
    change (((v * s : ℝ) : ℂ) ^ 3 + ((pearceyCubicLinear swap x y u / s : ℝ) : ℂ) *
      ((v * s : ℝ) : ℂ)) = _
    push_cast
    have hs3C : (s : ℂ) ^ 3 = 8 * (u : ℂ) := by exact_mod_cast hs3
    rw [mul_pow, hs3C]
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    field_simp [hs']
  rw [pearceySection_eq_cubic]
  have he (v : ℝ) : exp ((pearceyCubicPhase swap x y u v : ℂ) * I) =
      exp (I * cuspoidPotential 1 ((v * s : ℝ) : ℂ) ![pearceyFoldArgument swap x y u]) := by
    rw [hf, mul_comm I]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_right
    (f := fun v : ℝ => exp (I * cuspoidPotential 1 (v : ℂ) ![pearceyFoldArgument swap x y u]))
    hs.ne']
  change _ = _
  rw [neg_mul, Complex.real_smul, ofReal_inv, div_eq_mul_inv, mul_assoc]

/-- Convergence of the rescaled section to the limiting fold expression. -/
private theorem tendsto_pearceySection (swap : Bool) (x y : ℝ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun R => pearceySection swap x y R u) atTop (𝓝 (pearceySectionLimit swap x y u)) := by
  let f (t : ℝ) := exp (I * cuspoidPotential 1 (t : ℂ) ![pearceyFoldArgument swap x y u])
  have h := hasIntegralWholeLine_cuspoidIntegral 1 ![pearceyFoldArgument swap x y u]
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have hf : Continuous f := by unfold f cuspoidPotential; fun_prop
  have hwhole : Tendsto (fun T => ∫ t : ℝ in -T..T, f t) atTop
      (𝓝 (cuspoidIntegral 1 ![pearceyFoldArgument swap x y u])) := by
    rw [← hab]
    refine ((ha.tendsto.comp tendsto_neg_atTop_atBot).add hb.tendsto).congr (fun T => ?_)
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-T) 0) (hf.intervalIntegrable 0 T)
  have hcut : Tendsto (fun R : ℝ => pearceySectionLength R u * pearceySectionScale u) atTop
      atTop := by
    have hstart := (tendsto_atTop_add_const_right atTop (-|u|) tendsto_id).atTop_mul_const
      (pearceySectionScale_pos hu)
    refine hstart.congr' ?_
    filter_upwards [eventually_ge_atTop |u|] with R hR
    change (R + -|u|) * pearceySectionScale u = max (R - |u|) 0 * pearceySectionScale u
    rw [max_eq_left (sub_nonneg.mpr hR), sub_eq_add_neg]
  exact ((hwhole.comp hcut).const_mul _).congr
    (fun R => (pearceySection_eq_scaled swap x y R hu).symm)


/-- Bound for a section near the origin. -/
private theorem norm_pearceySection_small (swap : Bool) (x y R : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖pearceySection swap x y R u‖ ≤ 5 / u ^ (1 / 3 : ℝ) := by
  let L := pearceySectionLength R u * pearceySectionScale u
  have hL : 0 ≤ L := mul_nonneg (le_max_right _ _) (pearceySectionScale_pos hu).le
  have hc : ‖∫ v in -L..L,
      exp (I * cuspoidPotential 1 (v : ℂ) ![pearceyFoldArgument swap x y u])‖ ≤ 10 := by
    convert norm_intervalIntegral_exp_cubic_le (pearceyFoldArgument swap x y u) hL using 3
    ext1 v
    simp [cuspoidPotential, mul_comm I]
  rw [pearceySection_eq_scaled swap x y R hu, norm_mul, norm_div, pearceySectionFactor_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pearceySectionScale_pos hu).le,
    pearceySectionScale]
  calc
    _ ≤ (1 / (2 * u ^ (1 / 3 : ℝ))) * 10 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

/-- Threshold for separating local and tail estimates. -/
private def pearceyDominationSplit (x y : ℝ) : ℝ := 1 + |x| + |y|

/-- The domination threshold is positive. -/
private theorem pearceyDominationSplit_pos (x y : ℝ) : 0 < pearceyDominationSplit x y := by
  unfold pearceyDominationSplit
  positivity

/-- Decay estimate for a section beyond the threshold. -/
private theorem norm_pearceySection_large (swap : Bool) (x y R : ℝ) {u : ℝ}
    (hu : pearceyDominationSplit x y ≤ u) : ‖pearceySection swap x y R u‖ ≤ 2 / u ^ 3 := by
  let L := pearceySectionLength R u
  have hL : 0 ≤ L := le_max_right _ _
  change 1 + |x| + |y| ≤ u at hu
  have hx : |x| ≤ u := by linarith [abs_nonneg y, hu]
  have hy : |y| ≤ u := by linarith [abs_nonneg x, hu]
  have hu₁ : 1 ≤ u := by linarith [abs_nonneg x, abs_nonneg y, hu]
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  have hlinear : 2 * u ^ 3 ≤ pearceyCubicLinear swap x y u := by
    have hc : -u ≤ pearceyCubicOffset swap x := by
      cases swap
      · exact (neg_le_neg hx).trans (neg_abs_le x)
      · exact neg_nonpos.mpr hu₀.le
    have hy' : -u ≤ y := (neg_le_neg hy).trans (neg_abs_le y)
    have hmul := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 4 * u by positivity)
    have hu₂ : u ≤ u ^ 2 := by
      nlinarith [mul_nonneg hu₀.le (sub_nonneg.mpr hu₁)]
    have hu₃ : u ^ 2 ≤ u ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu₁)]
    unfold pearceyCubicLinear
    linarith
  let p := pearceyCubicPhase swap x y u
  let d (t : ℝ) := 24 * u * t ^ 2 + pearceyCubicLinear swap x y u
  let dd (t : ℝ) := 48 * u * t
  have hp (t : ℝ) : HasDerivAt p (d t) t := by
    have h := (((hasDerivAt_id t).pow 3).const_mul (8 * u)).add
      ((hasDerivAt_id t).const_mul (pearceyCubicLinear swap x y u))
    convert h using 1
    · rfl
    · simp [d]; ring
  have hd (t : ℝ) : HasDerivAt d (dd t) t := by
    have h := (((hasDerivAt_id t).pow 2).const_mul (24 * u)).add_const
      (pearceyCubicLinear swap x y u)
    convert h using 1
    · rfl
    · simp [dd]; ring
  have hdd : Continuous dd := by unfold dd; fun_prop
  have hdpos (t : ℝ) : 0 < d t := by
    have hmul : 0 ≤ 24 * u * t ^ 2 := by positivity
    have hpow : 0 < 2 * u ^ 3 := by positivity
    dsimp [d]
    linarith
  have hhalf := norm_intervalIntegral_exp_mul_I_le_of_deriv_pos hL (fun t _ => hp t)
    (fun t _ => hd t) hdd.continuousOn (fun t _ => hdpos t)
    (fun t ht => by have := ht.1; dsimp only [dd]; positivity)
  rw [pearceySection_eq_cubic, norm_mul, pearceySectionFactor_norm, one_mul]
  let f (t : ℝ) := exp ((p t : ℂ) * I)
  have hfc : Continuous f := by unfold f p pearceyCubicPhase; fun_prop
  have hsym (t : ℝ) : f (-t) = conj (f t) := by
    simp only [f, p, pearceyCubicPhase, ← exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast
    congr 1
    ring
  have hintegral : (∫ t in -L..(0 : ℝ), f t) = conj (∫ t in 0..L, f t) := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg (f := f), neg_zero]
    simp_rw [hsym]
    exact intervalIntegral.intervalIntegral_conj
  change ‖∫ t in -L..L, f t‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (-L) 0)
    (hfc.intervalIntegrable 0 L), hintegral]
  refine (norm_add_le _ _).trans ?_
  rw [norm_conj]
  have hquot : 2 / d 0 ≤ 1 / u ^ 3 := by
    apply (div_le_div_iff₀ (hdpos 0) (pow_pos hu₀ 3)).mpr
    simpa [d] using hlinear
  change ‖∫ t in (0 : ℝ)..L, f t‖ ≤ 2 / d 0 at hhalf
  exact (add_le_add (hhalf.trans hquot) (hhalf.trans hquot)).trans_eq (by ring)

/-- Piecewise majorant combining the local and tail bounds. -/
private def pearceySectionMajorant (x y u : ℝ) : ℝ :=
  (Ioc 0 (pearceyDominationSplit x y)).indicator
      (fun u : ℝ => 5 * u ^ (-(1 / 3) : ℝ)) u +
    (Ioi (pearceyDominationSplit x y)).indicator (fun u : ℝ => 2 * u ^ (-3 : ℝ)) u

/-- The section majorant is integrable. -/
private theorem integrable_pearceySectionMajorant (x y : ℝ) :
    Integrable (pearceySectionMajorant x y) := by
  let M := pearceyDominationSplit x y
  have hM : 0 < M := pearceyDominationSplit_pos x y
  have hnear : IntegrableOn (fun u : ℝ => 5 * u ^ (-(1 / 3) : ℝ)) (Ioc 0 M) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hM.le]
    have hpow : (-1 : ℝ) < -(1 / 3) := by norm_num
    exact (intervalIntegral.intervalIntegrable_rpow' hpow).const_mul 5
  have hfar : IntegrableOn (fun u : ℝ => 2 * u ^ (-3 : ℝ)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hM).const_mul 2
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hnear).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr hfar)

/-- The majorant bounds the truncated section uniformly in the cutoff. -/
private theorem norm_pearceySection_le_majorant (swap : Bool) (x y R : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖pearceySection swap x y R u‖ ≤ pearceySectionMajorant x y u := by
  by_cases hm : u ≤ pearceyDominationSplit x y
  · rw [pearceySectionMajorant, indicator_of_mem (show u ∈ Ioc 0 _ from ⟨hu, hm⟩),
      indicator_of_notMem (show u ∉ Ioi (pearceyDominationSplit x y) from not_lt.mpr hm), add_zero,
      Real.rpow_neg hu.le, ← div_eq_mul_inv]
    exact norm_pearceySection_small swap x y R hu
  · have hm' := lt_of_not_ge hm
    have hnear : u ∉ Ioc 0 (pearceyDominationSplit x y) := fun h => hm h.2
    have hfar : u ∈ Ioi (pearceyDominationSplit x y) := hm'
    rw [pearceySectionMajorant, indicator_of_notMem hnear, indicator_of_mem hfar, zero_add,
      Real.rpow_neg hu.le, ← div_eq_mul_inv]
    simpa only [Real.rpow_ofNat] using norm_pearceySection_large swap x y R hm'.le

/-- The section majorant is even. -/
private theorem pearceySectionMajorant_neg (x y u : ℝ) :
    pearceySectionMajorant (-x) y u = pearceySectionMajorant x y u := by
  simp only [pearceySectionMajorant, pearceyDominationSplit, abs_neg]

/-- Splitting the section integral at the origin pairs opposite arguments. -/
private theorem integral_pearceySection_split (swap : Bool) (x y R : ℝ) (hR : 0 ≤ R) :
    (∫ u : ℝ, pearceySection swap x y R u) =
      ∫ u in Ioi (0 : ℝ), pearceySection swap x y R u + pearceySection swap (-x) y R u := by
  let F := pearceySection swap x y R
  let G := pearceySection swap (-x) y R
  have hF : Integrable F := (integral_pearceySection x y R hR swap).1
  have hG : Integrable G := (integral_pearceySection (-x) y R hR swap).1
  have hneg : (∫ u in Iic (0 : ℝ), F u) = ∫ u in Ioi (0 : ℝ), G u := by
    rw [show (∫ u in Iic (0 : ℝ), F u) = ∫ u in Ioi (0 : ℝ), F (-u) by
      simpa only [neg_zero] using (integral_comp_neg_Ioi 0 F).symm]
    simp only [F, G, pearceySection_neg]
  change (∫ u : ℝ, F u) = ∫ u in Ioi (0 : ℝ), F u + G u
  rw [← integral_add_compl measurableSet_Ioi hF, compl_Ioi, hneg,
    integral_add hF.integrableOn hG.integrableOn]

/-- The squared Pearcey modulus is expressed by the limiting section integral. -/
private theorem normSq_cuspoidIntegral_two_eq_sectionLimit (swap : Bool) (x y : ℝ) :
    IntegrableOn (fun u : ℝ => pearceySectionLimit swap x y u + pearceySectionLimit swap (-x) y u)
      (Ioi 0) ∧
    ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ) = 2 * ∫ u in Ioi (0 : ℝ),
      pearceySectionLimit swap x y u + pearceySectionLimit swap (-x) y u := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (R u : ℝ) := pearceySection swap x y R u + pearceySection swap (-x) y R u
  let G (u : ℝ) := pearceySectionLimit swap x y u + pearceySectionLimit swap (-x) y u
  let bound (u : ℝ) := 2 * pearceySectionMajorant x y u
  have hInt : Integrable bound μ :=
    ((integrable_pearceySectionMajorant x y).const_mul 2).integrableOn
  have hF (R : ℝ) (hR : 0 ≤ R) : Integrable (F R) μ :=
    ((integral_pearceySection x y R hR swap).1.add
      (integral_pearceySection (-x) y R hR swap).1).integrableOn
  have hnorm (R : ℝ) {u : ℝ} (hu : 0 < u) : ‖F R u‖ ≤ bound u := by
    have h := norm_pearceySection_le_majorant swap (-x) y R hu
    rw [pearceySectionMajorant_neg] at h
    exact (norm_add_le _ _).trans (by
      have := norm_pearceySection_le_majorant swap x y R hu
      dsimp [bound]
      linarith)
  have htendsto {u : ℝ} (hu : 0 < u) :
      Tendsto (fun R => F R u) atTop (𝓝 (G u)) :=
    (tendsto_pearceySection swap x y hu).add (tendsto_pearceySection swap (-x) y hu)
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun R => F R u) atTop (𝓝 (G u)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact htendsto hu
  have hlimNorm : ∀ᵐ u ∂μ, ‖G u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact le_of_tendsto' (htendsto hu).norm (fun R => hnorm R hu)
  refine ⟨hInt.mono' ?_ hlimNorm, ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun n => (hF n (Nat.cast_nonneg n)).aestronglyMeasurable)
    filter_upwards [hlim] with u hu using hu.comp tendsto_natCast_atTop_atTop
  have hDCT := tendsto_integral_filter_of_dominated_convergence bound
    (μ := μ) (F := F) (f := G)
    ((eventually_ge_atTop 0).mono fun R hR => (hF R hR).aestronglyMeasurable)
    (Eventually.of_forall fun R => by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using hnorm R hu)
    hInt hlim
  have hsquare : Tendsto (fun R => ((‖∫ t in -R..R, pearceyIntegrand x y t‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ)) := by
    have he (t : ℝ) : exp (I * cuspoidPotential 2 (t : ℂ) ![x, y]) = pearceyIntegrand x y t := by
      simp only [cuspoidPotential, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Nat.zero_add, pow_one, pearceyIntegrand, pearceyPhase]
      push_cast
      congr 1
      ring
    obtain ⟨a, b, ha, hb, hab⟩ := hasIntegralWholeLine_cuspoidIntegral 2 ![x, y]
    simp_rw [he] at ha hb
    have hf := continuous_pearceyIntegrand x y
    have hwhole : Tendsto (fun R => ∫ t in -R..R, pearceyIntegrand x y t) atTop
        (𝓝 (cuspoidIntegral 2 ![x, y])) := by
      rw [← hab]
      refine ((ha.tendsto.comp tendsto_neg_atTop_atBot).add hb.tendsto).congr (fun R => ?_)
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (-R) 0) (hf.intervalIntegrable 0 R)
    exact continuous_ofReal.continuousAt.tendsto.comp (hwhole.norm.pow 2)
  refine tendsto_nhds_unique hsquare ((hDCT.const_mul 2).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [(integral_pearceySection x y R hR swap).2, integral_pearceySection_split swap x y R hR]


/-- Explicit paired limit for the original coordinate order. -/
private theorem pearceySectionLimit_add_false (x y : ℝ) {u : ℝ} (hu : 0 < u) :
    2 * (pearceySectionLimit false x y u + pearceySectionLimit false (-x) y u) =
      (cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y + x) / u ^ (1 / 3 : ℝ)] +
        cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y - x) / u ^ (1 / 3 : ℝ)]) /
        ((u ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  have he (t : ℝ) : pearceyFoldArgument false t y u =
      (4 * u ^ 3 + 2 * u * y + t) / u ^ (1 / 3 : ℝ) := by
    change (8 * u ^ 3 + 4 * u * y + 2 * t) / (2 * u ^ (1 / 3 : ℝ)) = _
    field_simp [Real.rpow_pos_of_pos hu (1 / 3 : ℝ) |>.ne']
    ring
  simp only [pearceySectionLimit, pearceySectionFactor, pearceySectionScale,
    Bool.false_eq_true, ite_false, ofReal_zero, zero_mul, exp_zero, ofReal_mul, ofReal_ofNat, he,
    sub_eq_add_neg]
  ring

/-- Explicit paired limit for the interchanged coordinate order. -/
private theorem pearceySectionLimit_add_true (x y : ℝ) {u : ℝ} (hu : 0 < u) :
    pearceySectionLimit true x y u + pearceySectionLimit true (-x) y u =
      ((Real.cos (2 * x * u) / u ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        cuspoidIntegral 1 ![2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2)] := by
  have hu' := Real.rpow_pos_of_pos hu (1 / 3 : ℝ)
  have he (t : ℝ) : pearceyFoldArgument true t y u = 2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2) := by
    have huMul : u ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = u := by
      rw [← Real.rpow_add hu, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    change (8 * u ^ 3 + 4 * u * y + 2 * (0 : ℝ)) / (2 * u ^ (1 / 3 : ℝ)) = _
    apply (div_eq_iff (by positivity)).mpr
    calc
      _ = 4 * u * (y + 2 * u ^ 2) := by ring
      _ = 4 * (u ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ)) * (y + 2 * u ^ 2) := by rw [huMul]
      _ = _ := by ring
  have hexp : pearceySectionFactor true x u + pearceySectionFactor true (-x) u =
      2 * (Real.cos (2 * x * u) : ℂ) := by
    simp only [pearceySectionFactor, ite_true, ofReal_cos, Complex.cos]
    rw [show (2 * -x * u : ℝ) = -(2 * x * u) by ring, ofReal_neg]
    ring
  simp only [pearceySectionLimit, he, ← add_mul, ← add_div, hexp, pearceySectionScale,
    ofReal_div, ofReal_mul, ofReal_ofNat]
  field_simp [ofReal_ne_zero.mpr hu'.ne']

/-- `|Ψ₂(x, y)|² = ∫_0^∞ (Ψ₁((4u³ + 2uy + x)/u^{1/3}) + Ψ₁((4u³ + 2uy - x)/u^{1/3})) du/u^{1/3}`
(DLMF 36.9.4). -/
@[dlmf 36.9.E4]
theorem normSq_cuspoidIntegral_two_eq_integral (x y : ℝ) :
    IntegrableOn (fun u : ℝ =>
        (cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y + x) / u ^ (1 / 3 : ℝ)] +
          cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y - x) / u ^ (1 / 3 : ℝ)]) /
          ((u ^ (1 / 3 : ℝ) : ℝ) : ℂ)) (Ioi 0) ∧
      ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ) = ∫ u in Ioi (0 : ℝ),
        (cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y + x) / u ^ (1 / 3 : ℝ)] +
          cuspoidIntegral 1 ![(4 * u ^ 3 + 2 * u * y - x) / u ^ (1 / 3 : ℝ)]) /
          ((u ^ (1 / 3 : ℝ) : ℝ) : ℂ) := by
  have h := normSq_cuspoidIntegral_two_eq_sectionLimit false x y
  have hi : IntegrableOn (fun u => 2 *
      (pearceySectionLimit false x y u + pearceySectionLimit false (-x) y u)) (Ioi 0) :=
    h.1.const_mul 2
  refine ⟨hi.congr_fun (fun u hu => pearceySectionLimit_add_false x y hu) measurableSet_Ioi, ?_⟩
  rw [h.2, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => pearceySectionLimit_add_false x y hu)

/-- `|Ψ₂(x, y)|² = 2 ∫_0^∞ cos(2xu) Ψ₁(2u^{2/3}(y + 2u²)) du/u^{1/3}` (DLMF 36.9.5). -/
@[dlmf 36.9.E5]
theorem normSq_cuspoidIntegral_two_eq_integral_cos (x y : ℝ) :
    IntegrableOn (fun u : ℝ => ((Real.cos (2 * x * u) / u ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
        cuspoidIntegral 1 ![2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2)]) (Ioi 0) ∧
      ((‖cuspoidIntegral 2 ![x, y]‖ ^ 2 : ℝ) : ℂ) = 2 * ∫ u in Ioi (0 : ℝ),
        ((Real.cos (2 * x * u) / u ^ (1 / 3 : ℝ) : ℝ) : ℂ) *
          cuspoidIntegral 1 ![2 * u ^ (2 / 3 : ℝ) * (y + 2 * u ^ 2)] := by
  have h := normSq_cuspoidIntegral_two_eq_sectionLimit true x y
  refine ⟨h.1.congr_fun (fun u hu => pearceySectionLimit_add_true x y hu) measurableSet_Ioi, ?_⟩
  rw [h.2]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => pearceySectionLimit_add_true x y hu)

end DLMF.CoalescingSaddles
