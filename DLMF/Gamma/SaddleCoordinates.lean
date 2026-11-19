/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.UniformAsymptotics
public import DLMF.IncompleteGamma.Asymptotics.PartialSums
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Gamma integrals in real and Hankel saddle coordinates

Temme, *Special Functions* (1996), §3.7, (3.34)–(3.38), pp. 69–71,
synopsis TEM-03-11. The signed real coordinate is an increasing bijection from `(0,∞)`
onto `ℝ`; its selected inverse is positive and real analytic throughout `ℝ`. Its square is twice the
Gamma phase `t - log t - 1`, and its exponential form agrees with the normalized
analytic incomplete-Gamma coordinate on the real logarithmic axis. The inverse derivative
and Gaussian change of variables include their removable saddle values.

The real-branch comparison uses Mathlib's constant-sign theorem on connected sets:
the nonvanishing exponential square-root factor is real, continuous and one at zero.
-/

public noncomputable section
open Complex Filter MeasureTheory Set
open DLMF.Core DLMF.Confluent
open scoped Real Topology
namespace DLMF.Gamma

/-- The real Gamma saddle coordinate, Temme (3.34)–(3.38), TEM-03-11.
Its mathematical domain is `t>0`; it is normalized to increase through zero at `t=1`. -/
@[expose]
def Real.gammaSaddleCoordinate (t : ℝ) : ℝ :=
  (if t < 1 then -1 else 1) * Real.sqrt (2 * (t - Real.log t - 1))

/-- The real inverse Gamma saddle coordinate, Temme (3.34)–(3.38), TEM-03-11. -/
@[expose]
def Real.gammaSaddleInverse (u : ℝ) : ℝ :=
  Classical.epsilon (fun t : ℝ => 0 < t ∧ Real.gammaSaddleCoordinate t = u)

/-- The defining signed-square-root coordinate, Temme (3.34)–(3.38). -/
theorem Real.gammaSaddleCoordinate_def (t : ℝ) : Real.gammaSaddleCoordinate t =
    (if t < 1 then -1 else 1) * Real.sqrt (2 * (t - Real.log t - 1)) := rfl

/-- The inverse's defining positive-coordinate specification, Temme (3.34)–(3.38). -/
theorem Real.gammaSaddleInverse_def (u : ℝ) : Real.gammaSaddleInverse u =
    Classical.epsilon (fun t : ℝ => 0 < t ∧ Real.gammaSaddleCoordinate t = u) := rfl

/-- Exponential coordinates place the real Gamma saddle at the origin. -/
theorem Real.gammaSaddleCoordinate_exp (u : ℝ) :
    Real.gammaSaddleCoordinate (Real.exp u) =
      (if u < 0 then -1 else 1) * Real.sqrt (2 * (Real.exp u - u - 1)) := by
  rw [Real.gammaSaddleCoordinate_def, Real.log_exp]
  simp only [Real.exp_lt_one_iff]

/-- The saddle coordinate vanishes at its normalized saddle. -/
@[simp] theorem Real.gammaSaddleCoordinate_one : Real.gammaSaddleCoordinate 1 = 0 := by
  simp [Real.gammaSaddleCoordinate_def]

/-- The saddle coordinate is an increasing bijection onto the real line,
Temme (3.34)–(3.38), synopsis TEM-03-11. -/
theorem Real.gammaSaddleCoordinate_strictMonoOn_bijOn :
    StrictMonoOn Real.gammaSaddleCoordinate (Ioi 0) ∧
      BijOn Real.gammaSaddleCoordinate (Ioi 0) univ := by
  let P : ℝ → ℝ := fun u => Real.exp u - u - 1
  let S : ℝ → ℝ := fun u => (if u < 0 then -1 else 1) * Real.sqrt (2 * P u)
  have hP (u : ℝ) : 0 ≤ P u := by
    dsimp only [P]
    linarith [Real.add_one_le_exp u]
  have hPpos {u : ℝ} (hu : u ≠ 0) : 0 < P u := by
    dsimp only [P]
    linarith [Real.add_one_lt_exp hu]
  have hPc : Continuous P := by fun_prop
  have hSc : Continuous S := by
    have hsqrt : Continuous (fun u => Real.sqrt (2 * P u)) := by fun_prop
    have hboundary (u : ℝ) (hu : u ∈ frontier {v : ℝ | v < 0}) :
        -Real.sqrt (2 * P u) = Real.sqrt (2 * P u) := by
      have he : u = 0 := frontier_lt_subset_eq continuous_id continuous_const hu
      subst u
      simp [P]
    have hc := hsqrt.neg.if hboundary hsqrt
    simpa only [S, ite_mul, neg_one_mul, one_mul] using hc
  have hanti : StrictAntiOn P (Iic 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic 0) hPc.continuousOn
    intro u hu
    have hu0 : u < 0 := by simpa only [interior_Iic, mem_Iio] using hu
    have hd : HasDerivAt P (Real.exp u - 1) u := by
      simpa only [P, Pi.sub_apply, id_eq] using
        ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1
    rw [hd.deriv]
    linarith [Real.exp_lt_one_iff.mpr hu0]
  have hmono : StrictMonoOn P (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hPc.continuousOn
    intro u hu
    have hu0 : 0 < u := by simpa only [interior_Ici, mem_Ioi] using hu
    have hd : HasDerivAt P (Real.exp u - 1) u := by
      simpa only [P, Pi.sub_apply, id_eq] using
        ((Real.hasDerivAt_exp u).sub (hasDerivAt_id u)).sub_const 1
    rw [hd.deriv]
    linarith [Real.one_lt_exp_iff.mpr hu0]
  have hSm : StrictMono S := by
    intro u v huv
    by_cases hu : u < 0
    · by_cases hv : v < 0
      · have hlt := hanti hu.le hv.le huv
        have hs := Real.sqrt_lt_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP v))
          (by linarith : 2 * P v < 2 * P u)
        simpa only [S, hu, hv, ↓reduceIte, neg_one_mul, neg_lt_neg_iff] using hs
      · have hSu : S u < 0 := by
          dsimp only [S]
          rw [ite_eq_left hu, neg_one_mul]
          exact neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) (hPpos hu.ne)))
        have hSv : 0 ≤ S v := by
          dsimp only [S]
          rw [ite_eq_right hv, one_mul]
          exact Real.sqrt_nonneg _
        exact hSu.trans_le hSv
    · have hv : ¬v < 0 := by linarith
      have hlt := hmono (le_of_not_gt hu) (le_of_not_gt hv) huv
      have hs := Real.sqrt_lt_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hP u))
        (by linarith : 2 * P u < 2 * P v)
      simpa only [S, hu, hv, ↓reduceIte, one_mul] using hs
  have hSbot : Tendsto S atBot atBot := by
    have hPtop : Tendsto P atBot atTop := by
      have hb : Tendsto (fun u : ℝ => -u - 1) atBot atTop := by
        simpa only [sub_eq_add_neg] using
          tendsto_atTop_add_const_right atBot (-1 : ℝ) tendsto_neg_atBot_atTop
      exact tendsto_atTop_mono (fun u => by dsimp only [P]; linarith [Real.exp_pos u]) hb
    have hs := Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hPtop)
    refine (tendsto_neg_atTop_atBot.comp hs).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with u hu
    simp only [S, hu, ↓reduceIte, neg_one_mul, Function.comp_def]
  have hStop : Tendsto S atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with u hu
    have hp := Real.quadratic_le_exp_of_nonneg hu
    have hsq : u ^ 2 ≤ 2 * P u := by dsimp only [P]; nlinarith
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hu] at hs
    simpa only [S, not_lt_of_ge hu, ↓reduceIte, one_mul, id_eq] using hs
  have hSs : Function.Surjective S := hSc.surjective hStop hSbot
  have hcoord (u : ℝ) : Real.gammaSaddleCoordinate (Real.exp u) = S u :=
    Real.gammaSaddleCoordinate_exp u
  have hstrict : StrictMonoOn Real.gammaSaddleCoordinate (Ioi 0) := by
    intro a ha b hb hab
    have h := hSm (Real.log_lt_log ha hab)
    have hea := hcoord (Real.log a)
    have heb := hcoord (Real.log b)
    rw [Real.exp_log ha] at hea
    rw [Real.exp_log hb] at heb
    rwa [← hea, ← heb] at h
  refine ⟨hstrict, ⟨fun _ _ => mem_univ _, hstrict.injOn, ?_⟩⟩
  intro u _
  obtain ⟨v, hv⟩ := hSs u
  exact ⟨Real.exp v, Real.exp_pos v, (hcoord v).trans hv⟩

/-- On the real logarithmic plane, the normalized analytic eta branch is the signed
real square root of its exponential phase. -/
private theorem Real.gammaUniformEtaOnLog_ofReal_eq_signed_sqrt (x : ℝ) :
    gammaUniformEtaOnLog (x : ℂ) =
      (((if x < 0 then -1 else 1) * Real.sqrt (2 * (Real.exp x - x - 1)) : ℝ) : ℂ) := by
  let P : ℂ → ℂ := primitive (fun t => deriv gammaEtaFactor t / gammaEtaFactor t)
  let Q : ℂ → ℂ := fun w => Complex.exp (P w / 2)
  have hstrip (y : ℝ) : (y : ℂ) ∈ IncompleteGammaUniform.strip := by
    simp only [IncompleteGammaUniform.strip, ofReal_im, abs_zero, mem_ofPred_eq]
    positivity
  have hQsq (y : ℝ) : Q (y : ℂ) ^ 2 = gammaEtaFactor (y : ℂ) := by
    dsimp only [Q]
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (P y / 2) = P y by push_cast; ring]
    exact IncompleteGammaUniform.exp_etaPrimitive (hstrip y)
  have hfac (y : ℝ) : ∃ a : ℝ, 0 < a ∧ gammaEtaFactor (y : ℂ) = a := by
    by_cases hy : y = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      simp [hy, gammaEtaFactor]
    · refine ⟨2 * (Real.exp y - 1 - y) / y ^ 2, ?_, ?_⟩
      · apply div_pos _ (sq_pos_of_ne_zero hy)
        nlinarith [Real.add_one_lt_exp hy]
      · simp only [gammaEtaFactor, ofReal_eq_zero, hy, ↓reduceIte]
        rw [← Complex.ofReal_exp]
        push_cast
        ring
  have hQreal (y : ℝ) : (Q (y : ℂ)).im = 0 ∧ (Q (y : ℂ)).re ≠ 0 := by
    obtain ⟨a, ha, hfa⟩ := hfac y
    have hs := (hQsq y).trans hfa
    have hi := congrArg Complex.im hs
    have hr := congrArg Complex.re hs
    simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im] at hi hr
    have hm : (Q (y : ℂ)).re * (Q (y : ℂ)).im = 0 := by nlinarith
    have him : (Q (y : ℂ)).im = 0 := by
      rcases mul_eq_zero.mp hm with hre | him
      · rw [hre] at hr
        nlinarith [sq_nonneg (Q (y : ℂ)).im]
      · exact him
    refine ⟨him, ?_⟩
    intro hre
    rw [hre, him] at hr
    linarith
  have hQc : Continuous (fun y : ℝ => Q (y : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hd := ((IncompleteGammaUniform.hasDerivAt_etaPrimitive (hstrip y)).div_const 2).cexp
    exact hd.continuousAt.comp continuous_ofReal.continuousAt
  have hQzero : (Q (0 : ℂ)).re = 1 := by simp [Q, P, primitive_zero]
  have hQpos (y : ℝ) : 0 < (Q (y : ℂ)).re := by
    have hsign := isPreconnected_univ.sign_eq_of_continuousOn
      (continuous_re.comp hQc).continuousOn (fun t _ => (hQreal t).2)
      (mem_univ y) (mem_univ (0 : ℝ))
    apply _root_.sign_eq_one_iff.mp
    simpa only [Function.comp_def, ofReal_zero, hQzero, _root_.sign_one] using hsign
  have hη (y : ℝ) : gammaUniformEtaOnLog (y : ℂ) = ((y * (Q (y : ℂ)).re : ℝ) : ℂ) := by
    have he : Q (y : ℂ) = ((Q (y : ℂ)).re : ℂ) :=
      Complex.ext (by simp only [ofReal_re]) (by simpa only [ofReal_im] using (hQreal y).1)
    calc
      _ = (y : ℂ) * Q (y : ℂ) := rfl
      _ = _ := by rw [he, ← ofReal_mul, ofReal_re]
  have hs := gammaUniformEta_equation (w := (x : ℂ)) (hstrip x)
  rw [hη, ← Complex.ofReal_exp] at hs
  have hsR : (x * (Q (x : ℂ)).re) ^ 2 / 2 = Real.exp x - 1 - x := by exact_mod_cast hs
  have he : Real.sqrt (2 * (Real.exp x - x - 1)) = |x * (Q (x : ℂ)).re| := by
    rw [show 2 * (Real.exp x - x - 1) = (x * (Q (x : ℂ)).re) ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]
  rw [hη, he]
  congr 1
  by_cases hx : x < 0
  · rw [ite_eq_left hx, abs_of_neg (mul_neg_of_neg_of_pos hx (hQpos x))]
    ring
  · rw [ite_eq_right hx, abs_of_nonneg (mul_nonneg (le_of_not_gt hx) (hQpos x).le), one_mul]

/-- The real coordinate agrees with the canonical logarithmic-plane branch,
Temme (3.34)–(3.38), synopses TEM-03-11 and TEM-11-07. -/
theorem Real.gammaSaddleCoordinate_eq_gammaUniformEtaOnLog {t : ℝ} (ht : 0 < t) :
    (Real.gammaSaddleCoordinate t : ℂ) = DLMF.Confluent.gammaUniformEtaOnLog (log t) := by
  have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
  rw [hlog, Real.gammaUniformEtaOnLog_ofReal_eq_signed_sqrt]
  have hc := Real.gammaSaddleCoordinate_exp (Real.log t)
  rw [Real.exp_log ht] at hc
  simpa only [Real.exp_log ht] using congrArg (fun r : ℝ => (r : ℂ)) hc

/-- The inverse is positive, has the specified coordinate, and takes zero to one,
Temme (3.34)–(3.38), synopsis TEM-03-11. -/
theorem Real.gammaSaddleInverse_spec (u : ℝ) :
    0 < Real.gammaSaddleInverse u ∧
      Real.gammaSaddleCoordinate (Real.gammaSaddleInverse u) = u ∧
      Real.gammaSaddleInverse 0 = 1 := by
  have hb := Real.gammaSaddleCoordinate_strictMonoOn_bijOn
  have hs (v : ℝ) : 0 < Real.gammaSaddleInverse v ∧
      Real.gammaSaddleCoordinate (Real.gammaSaddleInverse v) = v := by
    rw [Real.gammaSaddleInverse_def]
    exact Classical.epsilon_spec (hb.2.2.2 (mem_univ v))
  refine ⟨(hs u).1, (hs u).2, ?_⟩
  exact hb.1.injOn (hs 0).1 zero_lt_one ((hs 0).2.trans Real.gammaSaddleCoordinate_one.symm)

/-- The canonical positive inverse is strictly increasing. -/
theorem Real.strictMono_gammaSaddleInverse : StrictMono Real.gammaSaddleInverse := by
  intro u v huv
  apply lt_of_not_ge
  intro hge
  have h := Real.gammaSaddleCoordinate_strictMonoOn_bijOn.1.monotoneOn
    (Real.gammaSaddleInverse_spec v).1 (Real.gammaSaddleInverse_spec u).1 hge
  rw [(Real.gammaSaddleInverse_spec v).2.1, (Real.gammaSaddleInverse_spec u).2.1] at h
  exact (not_le_of_gt huv) h

/-- The range of the selected saddle inverse is exactly the positive real half-line. -/
theorem Real.range_gammaSaddleInverse : Set.range Real.gammaSaddleInverse = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact (Real.gammaSaddleInverse_spec u).1
  · intro ht
    refine ⟨Real.gammaSaddleCoordinate t, ?_⟩
    exact Real.gammaSaddleCoordinate_strictMonoOn_bijOn.1.injOn
      (Real.gammaSaddleInverse_spec _).1 ht (Real.gammaSaddleInverse_spec _).2.1

/-- The real Gamma saddle inverse is continuous on the whole real line. -/
theorem Real.continuous_gammaSaddleInverse : Continuous Real.gammaSaddleInverse := by
  apply continuous_iff_continuousAt.mpr
  intro u
  refine (Real.strictMono_gammaSaddleInverse.strictMonoOn univ).continuousAt_of_image_mem_nhds
    univ_mem ?_
  rw [image_univ, Real.range_gammaSaddleInverse]
  exact isOpen_Ioi.mem_nhds (Real.gammaSaddleInverse_spec u).1

/-- The positive-domain Gamma saddle coordinate squares to the normalized phase. -/
theorem Real.gammaSaddleCoordinate_sq {t : ℝ} (ht : 0 < t) :
    Real.gammaSaddleCoordinate t ^ 2 = 2 * (t - Real.log t - 1) := by
  have hp : 0 ≤ 2 * (t - Real.log t - 1) := by
    linarith [Real.log_le_sub_one_of_pos ht]
  rw [Real.gammaSaddleCoordinate_def, mul_pow, Real.sq_sqrt hp]
  split_ifs <;> norm_num

/-- The positive-domain saddle coordinate is nonzero away from one. -/
theorem Real.gammaSaddleCoordinate_ne_zero {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    Real.gammaSaddleCoordinate t ≠ 0 := by
  intro he
  exact ht1 (Real.gammaSaddleCoordinate_strictMonoOn_bijOn.1.injOn ht zero_lt_one
    (he.trans Real.gammaSaddleCoordinate_one.symm))

/-- Away from the saddle, the derivative follows its squared phase relation. -/
theorem Real.hasDerivAt_gammaSaddleCoordinate_of_ne_one {t : ℝ} (ht : 0 < t)
    (ht1 : t ≠ 1) : HasDerivAt Real.gammaSaddleCoordinate
      ((t - 1) / (t * Real.gammaSaddleCoordinate t)) t := by
  have hphase : HasDerivAt (fun s : ℝ => 2 * (s - Real.log s - 1))
      (2 * (1 - 1 / t)) t := by
    simpa only [Pi.sub_apply, id_eq, one_div] using
      (((hasDerivAt_id t).sub (Real.hasDerivAt_log ht.ne')).sub_const 1).const_mul 2
  have hp : 0 < 2 * (t - Real.log t - 1) := by
    linarith [Real.log_lt_sub_one_of_pos ht ht1]
  have hsqrt := hphase.sqrt hp.ne'
  have hdiff : DifferentiableAt ℝ Real.gammaSaddleCoordinate t := by
    by_cases htl : t < 1
    · apply hsqrt.neg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds htl] with s hs
      simp only [Real.gammaSaddleCoordinate_def, hs, ↓reduceIte, neg_one_mul, Pi.neg_apply]
    · have hgt : 1 < t := lt_of_le_of_ne (le_of_not_gt htl) (Ne.symm ht1)
      apply hsqrt.differentiableAt.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hgt] with s hs
      simp only [Real.gammaSaddleCoordinate_def, not_lt_of_ge hs.le, ↓reduceIte,
        one_mul]
  have hd := hdiff.hasDerivAt
  have he : (fun s : ℝ => Real.gammaSaddleCoordinate s ^ 2) =ᶠ[𝓝 t]
      (fun s => 2 * (s - Real.log s - 1)) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact Real.gammaSaddleCoordinate_sq hs
  have h := ((hd.pow 2).congr_of_eventuallyEq he.symm).unique hphase
  have hval : deriv Real.gammaSaddleCoordinate t =
      (t - 1) / (t * Real.gammaSaddleCoordinate t) := by
    apply (eq_div_iff (mul_ne_zero ht.ne' (Real.gammaSaddleCoordinate_ne_zero ht ht1))).mpr
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at h
    field_simp [ht.ne'] at h
    nlinarith [h]
  rw [hval] at hd
  exact hd

/-- The inverse-coordinate derivative away from zero follows the phase equation. -/
theorem Real.hasDerivAt_gammaSaddleInverse_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt Real.gammaSaddleInverse
      (u * Real.gammaSaddleInverse u / (Real.gammaSaddleInverse u - 1)) u := by
  have ht : 0 < Real.gammaSaddleInverse u := (Real.gammaSaddleInverse_spec u).1
  have ht1 : Real.gammaSaddleInverse u ≠ 1 := by
    intro he
    have hs := (Real.gammaSaddleInverse_spec u).2.1
    rw [he, Real.gammaSaddleCoordinate_one] at hs
    exact hu hs.symm
  have hd := Real.hasDerivAt_gammaSaddleCoordinate_of_ne_one ht ht1
  have hne : (Real.gammaSaddleInverse u - 1) /
      (Real.gammaSaddleInverse u * Real.gammaSaddleCoordinate (Real.gammaSaddleInverse u)) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr ht1)
      (mul_ne_zero ht.ne' (Real.gammaSaddleCoordinate_ne_zero ht ht1))
  have hi := HasDerivAt.of_local_left_inverse Real.continuous_gammaSaddleInverse.continuousAt
    hd hne (Eventually.of_forall fun v => (Real.gammaSaddleInverse_spec v).2.1)
  have he : ((Real.gammaSaddleInverse u - 1) /
      (Real.gammaSaddleInverse u * Real.gammaSaddleCoordinate (Real.gammaSaddleInverse u)))⁻¹ =
      u * Real.gammaSaddleInverse u / (Real.gammaSaddleInverse u - 1) := by
    rw [inv_div, (Real.gammaSaddleInverse_spec u).2.1, mul_comm (Real.gammaSaddleInverse u) u]
  simpa only [he] using hi

/-- The real saddle is the canonical divided-slope signed root in translated coordinates,
including all totalized real arguments. -/
theorem Real.gammaSaddleCoordinate_one_add (u : ℝ) :
    Real.gammaSaddleCoordinate (1 + u) =
      DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi u := by
  rw [Real.gammaSaddleCoordinate_def,
    show 1 + u - Real.log (1 + u) - 1 =
      DLMF.Confluent.IncompleteGammaAsymptotics.phi u by
      simp only [DLMF.Confluent.IncompleteGammaAsymptotics.phi]; ring,
    DLMF.Confluent.IncompleteGammaAsymptotics.phi_eq]
  have he : 2 * (u ^ 2 * DLMF.Confluent.IncompleteGammaAsymptotics.phiQuotient u) =
      u ^ 2 * (2 * DLMF.Confluent.IncompleteGammaAsymptotics.phiQuotient u) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
  simp only [DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi, sub_zero]
  by_cases hu : u < 0
  · rw [ite_eq_left (by linarith : 1 + u < 1), abs_of_neg hu]
    ring
  · rw [ite_eq_right (by linarith : ¬1 + u < 1), abs_of_nonneg (le_of_not_gt hu), one_mul]

/-- The normalized real Gamma saddle coordinate is analytic at one. -/
theorem Real.analyticAt_gammaSaddleCoordinate_one : AnalyticAt ℝ Real.gammaSaddleCoordinate 1 := by
  have h := DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi_props.1
  have he : Real.gammaSaddleCoordinate =
      fun t => DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi (t - 1) := by
    funext t
    simpa only [add_sub_cancel] using Real.gammaSaddleCoordinate_one_add (t - 1)
  rw [he]
  have hc : AnalyticAt ℝ (fun t : ℝ => t - 1) 1 := by
    simpa only [id_eq] using
      (analyticAt_id.fun_sub (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) 1))
  have hf : AnalyticAt ℝ DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi (1 - 1 : ℝ) := by
    simpa only [sub_self] using h
  simpa only [Function.comp_def] using hf.fun_comp (f := fun t : ℝ => t - 1) hc

/-- The normalized saddle coordinate has derivative one at one. -/
theorem Real.hasDerivAt_gammaSaddleCoordinate_one :
    HasDerivAt Real.gammaSaddleCoordinate 1 1 := by
  have h := DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi_props.2.1
  have he : Real.gammaSaddleCoordinate =
      fun t => DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi (t - 1) := by
    funext t
    simpa only [add_sub_cancel] using Real.gammaSaddleCoordinate_one_add (t - 1)
  rw [he]
  have hc : HasDerivAt (fun t : ℝ => t - 1) 1 1 := by
    simpa only [id_eq] using (hasDerivAt_id (1 : ℝ)).sub_const 1
  have hf : HasDerivAt DLMF.Confluent.IncompleteGammaAsymptotics.sqrtPhi 1 (1 - 1 : ℝ) := by
    simpa only [sub_self] using h
  simpa only [Function.comp_def, one_mul] using hf.comp (h := fun t : ℝ => t - 1) 1 hc

/-- The real Gamma saddle coordinate is analytic throughout its positive domain. -/
theorem Real.analyticAt_gammaSaddleCoordinate {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ Real.gammaSaddleCoordinate t := by
  rcases eq_or_ne t 1 with rfl | ht1
  · exact Real.analyticAt_gammaSaddleCoordinate_one
  have hlog : AnalyticAt ℝ Real.log t := by
    simpa only [id_eq] using (analyticAt_id : AnalyticAt ℝ id t).log ht
  have ha : AnalyticAt ℝ (fun s : ℝ => 2 * (s - Real.log s - 1)) t := by
    simpa only [id_eq] using
      ((analyticAt_const (v := (2 : ℝ))).fun_mul
        ((analyticAt_id.fun_sub hlog).fun_sub (analyticAt_const (v := (1 : ℝ)))))
  have hp : 0 < 2 * (t - Real.log t - 1) := by
    linarith [Real.log_lt_sub_one_of_pos ht ht1]
  have hsqrt : AnalyticAt ℝ (fun s => Real.sqrt (2 * (s - Real.log s - 1))) t :=
    (ha.dblZero_rpow_const hp (1 / 2)).congr
      (Eventually.of_forall fun s => (Real.sqrt_eq_rpow _).symm)
  by_cases htl : t < 1
  · apply hsqrt.neg.congr
    filter_upwards [gt_mem_nhds htl] with s hs
    simp only [Real.gammaSaddleCoordinate_def, hs, ↓reduceIte, neg_one_mul, Pi.neg_apply]
  · have hgt : 1 < t := lt_of_le_of_ne (le_of_not_gt htl) (Ne.symm ht1)
    apply hsqrt.congr
    filter_upwards [lt_mem_nhds hgt] with s hs
    simp only [Real.gammaSaddleCoordinate_def, not_lt_of_ge hs.le, ↓reduceIte, one_mul]

/-- The canonical Gamma saddle inverse is real analytic at every real argument. -/
theorem Real.analyticAt_gammaSaddleInverse (u : ℝ) : AnalyticAt ℝ Real.gammaSaddleInverse u := by
  have ht : 0 < Real.gammaSaddleInverse u := (Real.gammaSaddleInverse_spec u).1
  have ha := Real.analyticAt_gammaSaddleCoordinate ht
  have hne : deriv Real.gammaSaddleCoordinate (Real.gammaSaddleInverse u) ≠ 0 := by
    rcases eq_or_ne (Real.gammaSaddleInverse u) 1 with ht1 | ht1
    · rw [ht1, Real.hasDerivAt_gammaSaddleCoordinate_one.deriv]
      exact one_ne_zero
    · rw [(Real.hasDerivAt_gammaSaddleCoordinate_of_ne_one ht ht1).deriv]
      exact div_ne_zero (sub_ne_zero.mpr ht1)
        (mul_ne_zero ht.ne' (Real.gammaSaddleCoordinate_ne_zero ht ht1))
  obtain ⟨g, hgA, _, hgv, _, hr⟩ := DoubleZeroSqrt.exists_analytic_inverse ha
    ha.differentiableAt.hasDerivAt hne
  rw [(Real.gammaSaddleInverse_spec u).2.1] at hgA hgv hr
  have hglim : Tendsto g (𝓝 u) (𝓝 (Real.gammaSaddleInverse u)) := by
    simpa only [hgv] using hgA.continuousAt.tendsto
  have he : g =ᶠ[𝓝 u] Real.gammaSaddleInverse := by
    filter_upwards [hr, hglim.eventually (lt_mem_nhds ht)] with v hv hp
    exact Real.gammaSaddleCoordinate_strictMonoOn_bijOn.1.injOn
      hp (Real.gammaSaddleInverse_spec v).1
      (hv.trans (Real.gammaSaddleInverse_spec v).2.1.symm)
  exact hgA.congr he

/-- The inverse has unit derivative at its normalized zero coordinate. -/
theorem Real.hasDerivAt_gammaSaddleInverse_zero : HasDerivAt Real.gammaSaddleInverse 1 0 := by
  have hf : HasDerivAt Real.gammaSaddleCoordinate 1 (Real.gammaSaddleInverse 0) := by
    simpa only [(Real.gammaSaddleInverse_spec 0).2.2] using
      Real.hasDerivAt_gammaSaddleCoordinate_one
  have hi := HasDerivAt.of_local_left_inverse Real.continuous_gammaSaddleInverse.continuousAt
    hf one_ne_zero (Eventually.of_forall fun v => (Real.gammaSaddleInverse_spec v).2.1)
  simpa only [inv_one] using hi

/-- Analytic inversion at the Gamma saddle, Temme (3.34)–(3.38), TEM-03-11. -/
theorem Real.analyticAt_gammaSaddleInverse_zero : AnalyticAt ℝ Real.gammaSaddleInverse 0 := by
  exact Real.analyticAt_gammaSaddleInverse 0

/-- The inverse-coordinate derivative, including the removable value one,
Temme (3.34)–(3.38), synopsis TEM-03-11. -/
theorem Real.hasDerivAt_gammaSaddleInverse (u : ℝ) :
    HasDerivAt Real.gammaSaddleInverse
      (if u = 0 then 1 else u * Real.gammaSaddleInverse u / (Real.gammaSaddleInverse u - 1)) u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa only [↓reduceIte] using Real.hasDerivAt_gammaSaddleInverse_zero
  · simpa only [hu, ↓reduceIte] using Real.hasDerivAt_gammaSaddleInverse_of_ne_zero hu


/-- Away from zero, the positive saddle inverse is different from one. -/
theorem Real.gammaSaddleInverse_ne_one {u : ℝ} (hu : u ≠ 0) :
    Real.gammaSaddleInverse u ≠ 1 := by
  simpa only [(Real.gammaSaddleInverse_spec 0).2.2] using
    Real.strictMono_gammaSaddleInverse.injective.ne hu

/-- The saddle inverse satisfies its differential identity across the removable center. -/
theorem Real.deriv_gammaSaddleInverse_mul_sub_one (u : ℝ) :
    deriv Real.gammaSaddleInverse u * (Real.gammaSaddleInverse u - 1) =
      u * Real.gammaSaddleInverse u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [(Real.gammaSaddleInverse_spec 0).2.2]
    ring
  · rw [(Real.hasDerivAt_gammaSaddleInverse_of_ne_zero hu).deriv]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Real.gammaSaddleInverse_ne_one hu))

/-- The second derivative of the normalized inverse at the gamma saddle is `2/3`. -/
theorem Real.iteratedDeriv_two_gammaSaddleInverse_zero :
    iteratedDeriv 2 Real.gammaSaddleInverse 0 = 2 / 3 := by
  have ha := Real.analyticAt_gammaSaddleInverse 0
  have he : (fun u : ℝ => deriv Real.gammaSaddleInverse u *
      (Real.gammaSaddleInverse u - 1)) = (fun u => u * Real.gammaSaddleInverse u) :=
    funext Real.deriv_gammaSaddleInverse_mul_sub_one
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) he
  have ha_sub : AnalyticAt ℝ (fun u => Real.gammaSaddleInverse u - 1) 0 := by
    simpa only [Pi.sub_def] using ha.sub (analyticAt_const (v := (1 : ℝ)))
  rw [iteratedDeriv_fun_mul (f := deriv Real.gammaSaddleInverse)
      (g := fun u => Real.gammaSaddleInverse u - 1) ha.deriv.contDiffAt ha_sub.contDiffAt,
    iteratedDeriv_fun_mul (f := fun u : ℝ => u) (g := Real.gammaSaddleInverse)
      analyticAt_id.contDiffAt ha.contDiffAt] at h
  norm_num [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one,
    iteratedDeriv_succ, deriv_sub_const, (Real.gammaSaddleInverse_spec 0).2.2,
    Real.hasDerivAt_gammaSaddleInverse_zero.deriv] at h
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linear_combination (1 / 3 : ℝ) * h

/-- The Gamma integral after its Gaussian saddle substitution,
Temme (3.34)–(3.38), synopsis TEM-03-11. -/
theorem Real.Gamma_eq_gaussian_saddle_integral {x : ℝ} (hx : 0 < x) :
    Integrable (fun u : ℝ => Real.exp (-x * u ^ 2 / 2) * deriv Real.gammaSaddleInverse u) ∧
      Real.Gamma (x + 1) = x ^ (x + 1) * Real.exp (-x) *
        ∫ u : ℝ, Real.exp (-x * u ^ 2 / 2) * deriv Real.gammaSaddleInverse u := by
  let g : ℝ → ℝ := fun t => Real.exp (-x * (t - Real.log t - 1))
  have he (t : ℝ) (ht : 0 < t) :
      g t = Real.exp x * (t ^ x * Real.exp (-(x * t))) := by
    dsimp only [g]
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hbase : IntegrableOn (fun t : ℝ => t ^ x * Real.exp (-(x * t))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := x) (b := x)
        (by linarith) one_pos hx
  have hg : IntegrableOn g (Ioi 0) := IntegrableOn.congr_fun (hbase.const_mul (Real.exp x))
    (fun t ht => (he t ht).symm) measurableSet_Ioi
  have hD (u : ℝ) (_ : u ∈ univ) : HasDerivWithinAt Real.gammaSaddleInverse
      (deriv Real.gammaSaddleInverse u) univ u :=
    (Real.analyticAt_gammaSaddleInverse u).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hmono : MonotoneOn Real.gammaSaddleInverse univ :=
    fun _ _ _ _ huv => Real.strictMono_gammaSaddleInverse.monotone huv
  have himage : Real.gammaSaddleInverse '' univ = Ioi 0 := by
    rw [image_univ, Real.range_gammaSaddleInverse]
  have hInt := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hD hmono g
  rw [himage] at hInt
  have hI :
      Integrable (fun u => deriv Real.gammaSaddleInverse u * g (Real.gammaSaddleInverse u)) := by
    simpa only [smul_eq_mul, integrableOn_univ] using hInt.mp hg
  have hkernel (u : ℝ) : deriv Real.gammaSaddleInverse u * g (Real.gammaSaddleInverse u) =
      Real.exp (-x * u ^ 2 / 2) * deriv Real.gammaSaddleInverse u := by
    have hs := Real.gammaSaddleCoordinate_sq (Real.gammaSaddleInverse_spec u).1
    rw [(Real.gammaSaddleInverse_spec u).2.1] at hs
    have hp : Real.gammaSaddleInverse u - Real.log (Real.gammaSaddleInverse u) - 1 =
        u ^ 2 / 2 := by linarith
    dsimp only [g]
    rw [hp, show -x * (u ^ 2 / 2) = -x * u ^ 2 / 2 by ring, mul_comm]
  refine ⟨hI.congr (Eventually.of_forall hkernel), ?_⟩
  have hJ := integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ hD hmono g
  rw [himage] at hJ
  simp only [smul_eq_mul, setIntegral_univ] at hJ
  have hGauss : (∫ u : ℝ, Real.exp (-x * u ^ 2 / 2) * deriv Real.gammaSaddleInverse u) =
      ∫ t in Ioi (0 : ℝ), g t := by
    rw [hJ]
    exact integral_congr_ae (Eventually.of_forall fun u => (hkernel u).symm)
  have hgval : (∫ t in Ioi (0 : ℝ), g t) =
      Real.exp x * ((1 / x) ^ (x + 1) * Real.Gamma (x + 1)) := by
    calc
      _ = ∫ t in Ioi (0 : ℝ), Real.exp x * (t ^ x * Real.exp (-(x * t))) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => he t ht)
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        simpa only [add_sub_cancel_right] using
          Real.integral_rpow_mul_exp_neg_mul_Ioi (a := x + 1) (r := x) (by linarith) hx
  rw [hGauss, hgval, one_div, Real.inv_rpow hx.le, Real.exp_neg]
  have hp : x ^ (x + 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hp]

/-! The reciprocal-Gamma steepest-descent integral of Temme (3.37)–(3.38)
is already `DLMF.Gamma.recip_Gamma_binet` in
`DLMF.Gamma.IntegralRepresentations.HankelAndGaussian`, with the explicit
logarithmic contour `binetPathLog`. Its value at the single removable point
does not affect the integral. -/

end DLMF.Gamma
