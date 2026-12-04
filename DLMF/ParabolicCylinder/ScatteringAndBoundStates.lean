/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.ODE.ConfiningQuantization
public import DLMF.ParabolicCylinder.Basic.Functions
import DLMFMathlib.Analysis.ODE.PowerSeriesUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.Deriv.Star
import DLMF.ParabolicCylinder.Basic.WeberEquation
import DLMF.ParabolicCylinder.AsymptoticsZeros
import DLMF.ParabolicCylinder.Basic.Wronskians
import DLMF.ParabolicCylinder.WronskiansAndConnections

/-!
# Exact Weber scattering and two-end bound states

Olver, *Asymptotics and Special Functions*, Chapter 13, §15,
pp. 513–516. Scattering coefficients are Wronskians of
actual unit-flux solutions of the modified Weber equation; their values are not
defined to be the desired logistic formulas. Mathlib's `Complex.Gamma_mul_Gamma_one_sub`
evaluates the initial flux. Second-order uniqueness gives the connection between the two
outgoing modes and the incoming mode.
-/

public noncomputable section
open Complex Filter
open scoped Topology Real ComplexConjugate ContDiff
namespace DLMF.Confluent.WeberScattering

/-- The unit-flux outgoing-right solution of w''=(a²-x²)w.
Olver, Chapter 13, §15, pp. 513–516. Its asymptotic phase is
x²/2-(a²/2)*log(sqrt(2)*x). -/
@[expose]
def outgoingRight (a x : ℝ) : ℂ :=
  ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * exp (Real.pi * a ^ 2 / 8 - I * Real.pi / 8) *
    parabolicCylinderU (I * a ^ 2 / 2)
      ((Real.sqrt 2 : ℂ) * exp (-I * Real.pi / 4) * x)

/-- The reflected outgoing-left solution. -/
@[expose]
def outgoingLeft (a x : ℝ) : ℂ := outgoingRight a (-x)

/-- The unit incoming-left solution, by conjugation of the outgoing-left one. -/
@[expose]
def incomingLeft (a x : ℝ) : ℂ := starRingEnd ℂ (outgoingLeft a x)

/-- The actual real-variable Wronskian. -/
@[expose]
def wronskian (f g : ℝ → ℂ) (x : ℝ) : ℂ := f x * deriv g x - deriv f x * g x

/-- Incoming coefficient of the actual unit outgoing solution. -/
@[expose]
def incomingCoefficient (a : ℝ) : ℂ :=
  wronskian (outgoingRight a) (outgoingLeft a) 0 /
    wronskian (incomingLeft a) (outgoingLeft a) 0

/-- Reflected coefficient of the actual unit outgoing solution. -/
@[expose]
def reflectedCoefficient (a : ℝ) : ℂ :=
  wronskian (incomingLeft a) (outgoingRight a) 0 /
    wronskian (incomingLeft a) (outgoingLeft a) 0

/-- The transmission probability from unit incoming flux. -/
@[expose]
def transmission (a : ℝ) : ℝ := (‖incomingCoefficient a‖ ^ 2)⁻¹

/-- The reflected probability from unit incoming flux. -/
@[expose]
def reflection (a : ℝ) : ℝ :=
  ‖reflectedCoefficient a‖ ^ 2 / ‖incomingCoefficient a‖ ^ 2

/-- The defining canonical outgoing solution. -/
theorem outgoingRight_def (a x : ℝ) : outgoingRight a x =
    ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * exp (Real.pi * a ^ 2 / 8 - I * Real.pi / 8) *
      parabolicCylinderU (I * a ^ 2 / 2)
        ((Real.sqrt 2 : ℂ) * exp (-I * Real.pi / 4) * x) := rfl

/-- The defining reflected outgoing solution. -/
theorem outgoingLeft_def (a x : ℝ) : outgoingLeft a x = outgoingRight a (-x) := rfl

/-- The defining incoming conjugate. -/
theorem incomingLeft_def (a x : ℝ) :
    incomingLeft a x = starRingEnd ℂ (outgoingLeft a x) := rfl

/-- The defining real-variable Wronskian. -/
theorem wronskian_def (f g : ℝ → ℂ) (x : ℝ) :
    wronskian f g x = f x * deriv g x - deriv f x * g x := rfl

/-- The defining incoming Wronskian quotient. -/
theorem incomingCoefficient_def (a : ℝ) : incomingCoefficient a =
    wronskian (outgoingRight a) (outgoingLeft a) 0 /
      wronskian (incomingLeft a) (outgoingLeft a) 0 := rfl

/-- The defining reflected Wronskian quotient. -/
theorem reflectedCoefficient_def (a : ℝ) : reflectedCoefficient a =
    wronskian (incomingLeft a) (outgoingRight a) 0 /
      wronskian (incomingLeft a) (outgoingLeft a) 0 := rfl

/-- The defining unit-flux transmission probability. -/
theorem transmission_def (a : ℝ) : transmission a = (‖incomingCoefficient a‖ ^ 2)⁻¹ := rfl

/-- The defining reflected probability. -/
theorem reflection_def (a : ℝ) :
    reflection a = ‖reflectedCoefficient a‖ ^ 2 / ‖incomingCoefficient a‖ ^ 2 := rfl

/-- The outgoing mode solves the actual modified Weber equation.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem outgoingRight_differential_equation (a x : ℝ) :
    iteratedDeriv 2 (outgoingRight a) x = (a ^ 2 - x ^ 2 : ℝ) * outgoingRight a x := by
  let c : ℂ := (Real.sqrt 2 : ℂ) * exp (-I * Real.pi / 4)
  let d : ℂ := ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) *
    exp (Real.pi * a ^ 2 / 8 - I * Real.pi / 8)
  let p : ℂ := I * a ^ 2 / 2
  have hc (u : ℝ) : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (u : ℂ)).comp_ofReal.const_mul c)
  have hd (u : ℝ) :
      HasDerivAt (outgoingRight a) (d * (parabolicCylinderUDeriv p (c * u) * c)) u := by
    change HasDerivAt (fun t : ℝ => d * parabolicCylinderU p (c * t)) _ u
    simpa only [Function.comp_apply] using
      (((hasDerivAt_parabolicCylinderU p (c * u)).comp u (hc u)).const_mul d)
  have hD : deriv (outgoingRight a) = fun u : ℝ => d * (parabolicCylinderUDeriv p (c * u) * c) :=
    funext fun u => (hd u).deriv
  have hD' := (((hasDerivAt_parabolicCylinderUDeriv p (c * x)).comp x (hc x)).mul_const c)
    |>.const_mul d
  rw [iteratedDeriv_succ, iteratedDeriv_one, hD]
  refine hD'.deriv.trans ?_
  change d * ((((c * x)^2 / 4 + p) * parabolicCylinderU p (c * x)) * c * c) =
    (↑(a ^ 2 - x ^ 2 : ℝ) : ℂ) * (d * parabolicCylinderU p (c * x))
  have hc2 : c ^ 2 = -2 * I := by
    dsimp only [c]
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), ← Complex.exp_nat_mul]
    norm_num
    rw [show (2 : ℂ) * (-(I * Real.pi) / 4) = -(Real.pi / 2) * I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    ring
  rw [show d * ((((c * x)^2 / 4 + p) * parabolicCylinderU p (c * x)) * c * c) =
      (((c * x)^2 / 4 + p) * c^2) * (d * parabolicCylinderU p (c * x)) by ring,
    mul_pow, hc2]
  congr 1
  push_cast
  dsimp [p]
  calc
    _ = (I * I) * ((x : ℂ)^2 - (a : ℂ)^2) := by ring
    _ = (a : ℂ)^2 - (x : ℂ)^2 := by rw [Complex.I_mul_I]; ring

/-- The coordinate rotation in the outgoing Weber mode. -/
private def rotation : ℂ := (Real.sqrt 2 : ℂ) * exp (-I * π / 4)

/-- The normalization of the outgoing Weber mode. -/
private def amplitude (a : ℝ) : ℂ :=
  ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * exp (π * a ^ 2 / 8 - I * π / 8)

/-- The order of the cylinder function used in the outgoing Weber mode. -/
private def parameter (a : ℝ) : ℂ := I * a ^ 2 / 2

/-- The outgoing mode derivative in cylinder coordinates. -/
private theorem hasDerivAt_outgoingRight (a x : ℝ) :
    HasDerivAt (outgoingRight a)
      (amplitude a * (parabolicCylinderUDeriv (parameter a) (rotation * x) * rotation)) x := by
  have hc : HasDerivAt (fun t : ℝ => rotation * (t : ℂ)) rotation x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul rotation)
  change HasDerivAt (fun t : ℝ => amplitude a * parabolicCylinderU (parameter a) (rotation * t)) _ x
  simpa only [Function.comp_apply] using
    (((hasDerivAt_parabolicCylinderU _ _).comp x hc).const_mul (amplitude a))

/-- The square of the norm of the outgoing normalization. -/
private theorem norm_amplitude_sq (a : ℝ) :
    ‖amplitude a‖ ^ 2 = Real.sqrt 2 * Real.exp (π * a ^ 2 / 4) := by
  rw [amplitude, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Complex.norm_exp, ← Real.exp_nat_mul]
  congr 2
  norm_num [Complex.mul_re, Complex.div_re, ← Complex.ofReal_pow]
  ring

/-- The two initial values give the flux and its real companion. -/
private theorem initial_product (a : ℝ) :
    starRingEnd ℂ (outgoingRight a 0) * deriv (outgoingRight a) 0 =
      -(Real.exp (π * a ^ 2 / 2) : ℂ) + I := by
  let θ : ℝ := π * a ^ 2 / 4
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hπ : (Real.sqrt π : ℂ)^2 = π := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu : outgoingRight a 0 = amplitude a * parabolicCylinderU (parameter a) 0 := by
    simp [outgoingRight, parameter, amplitude]
  have hd : deriv (outgoingRight a) 0 =
      amplitude a * (parabolicCylinderUDeriv (parameter a) 0 * rotation) := by
    simpa only [ofReal_zero, mul_zero] using (hasDerivAt_outgoingRight a 0).deriv
  rw [hu, hd, map_mul, show
    starRingEnd ℂ (amplitude a) * starRingEnd ℂ (parabolicCylinderU (parameter a) 0) *
      (amplitude a * (parabolicCylinderUDeriv (parameter a) 0 * rotation)) =
      (amplitude a * starRingEnd ℂ (amplitude a)) * rotation *
        (starRingEnd ℂ (parabolicCylinderU (parameter a) 0) *
          parabolicCylinderUDeriv (parameter a) 0) by ring, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_amplitude_sq, parabolicCylinderU_zero,
    parabolicCylinderUDeriv_zero]
  have hpc : conj (parameter a) = -parameter a := by
    simp only [parameter, map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat, neg_mul, neg_div]
  have hpow {w : ℂ} : conj ((2 : ℂ) ^ w) = (2 : ℂ) ^ (conj w) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero (by norm_num),
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num),
      Complex.conj_ofReal]
  have hG : Gamma (3 / 4 - parameter a / 2) * Gamma (1 / 4 + parameter a / 2) =
      π / sin (π * (1 / 4 + parameter a / 2)) := by
    rw [mul_comm, show 3 / 4 - parameter a / 2 = 1 - (1 / 4 + parameter a / 2) by ring]
    exact Complex.Gamma_mul_Gamma_one_sub _
  have hT : (2 : ℂ) ^ (-(parameter a) / 2 + 1 / 4) *
      (2 : ℂ) ^ (parameter a / 2 - 1 / 4) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num)]
    ring_nf
    simp
  simp only [map_div₀, map_mul, Complex.conj_ofReal, hpow, ← Complex.Gamma_conj,
    map_add, map_ofNat, map_one, hpc]
  rw [show 3 / 4 + -parameter a / 2 = 3 / 4 - parameter a / 2 by ring]
  have hfrac :
      ((Real.sqrt π : ℂ) /
          ((2 : ℂ) ^ (-parameter a / 2 + 1 / 4) * Gamma (3 / 4 - parameter a / 2))) *
        (-(Real.sqrt π : ℂ) /
          ((2 : ℂ) ^ (parameter a / 2 - 1 / 4) * Gamma (1 / 4 + parameter a / 2))) =
      -sin (π * (1 / 4 + parameter a / 2)) := by
    rw [div_mul_div_comm, show ((2 : ℂ) ^ (-parameter a / 2 + 1 / 4) *
            Gamma (3 / 4 - parameter a / 2)) *
          ((2 : ℂ) ^ (parameter a / 2 - 1 / 4) * Gamma (1 / 4 + parameter a / 2)) =
          ((2 : ℂ) ^ (-parameter a / 2 + 1 / 4) *
            (2 : ℂ) ^ (parameter a / 2 - 1 / 4)) *
            (Gamma (3 / 4 - parameter a / 2) * Gamma (1 / 4 + parameter a / 2)) by ring,
      hT, one_mul, hG, mul_neg, ← pow_two, hπ, div_div_eq_mul_div]
    field_simp [hp]
  rw [hfrac, rotation]
  have hsarg : (π : ℂ) * (1 / 4 + parameter a / 2) = π / 4 + θ * I := by
    dsimp [parameter, θ]; push_cast; ring
  have hrot : exp (-I * π / 4) = (Real.sqrt 2 : ℂ) / 2 * (1 - I) := by
    rw [show -I * (π : ℂ) / 4 = -(π / 4) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    rw [show ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have hs : sin ((π : ℂ) / 4 + θ * I) =
      (Real.sqrt 2 : ℂ) / 2 * ((Real.cosh θ : ℂ) + I * (Real.sinh θ : ℂ)) := by
    rw [Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      show ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    push_cast
    ring
  rw [hsarg, hrot, hs]
  have htheta : Real.exp (π * a ^ 2 / 2) = Real.exp θ * Real.exp θ := by
    rw [← Real.exp_add]
    congr 1
    dsimp [θ]; ring
  rw [htheta]
  change _ = -((Real.exp θ * Real.exp θ : ℝ) : ℂ) + I
  have hplus : (Real.cosh θ : ℂ) + Real.sinh θ = Real.exp θ := by
    rw [← Complex.ofReal_add, Real.cosh_add_sinh]
  have hminus : (Real.cosh θ : ℂ) - Real.sinh θ = Real.exp (-θ) := by
    rw [← Complex.ofReal_sub, Real.cosh_sub_sinh]
  have hinv : (Real.exp θ : ℂ) * Real.exp (-θ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  calc
    _ = -(Real.exp θ : ℂ) * ((Real.cosh θ : ℂ) + Real.sinh θ) +
        (Real.exp θ : ℂ) * ((Real.cosh θ : ℂ) - Real.sinh θ) * I := by
      have he : (Real.sqrt 2 : ℂ)^4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hr]
        norm_num
      rw [show ((Real.exp (π * a ^ 2 / 4) : ℝ) : ℂ) = Real.exp θ from rfl]
      linear_combination
        -(Real.exp θ : ℂ) / 4 * (1 - I) *
          ((Real.cosh θ : ℂ) + I * Real.sinh θ) * he +
        (Real.exp θ : ℂ) * (Real.sinh θ : ℂ) * Complex.I_sq
    _ = _ := by rw [hplus, hminus, mul_assoc (Real.exp θ : ℂ) _ I, ← mul_assoc, hinv, one_mul]; ring

/-- The derivative jet of the outgoing mode in the real Weber equation. -/
private theorem outgoingRight_jet (a x : ℝ) :
    HasDerivAt (outgoingRight a) (deriv (outgoingRight a) x) x ∧
      HasDerivAt (deriv (outgoingRight a))
        ((a ^ 2 - x ^ 2 : ℝ) * outgoingRight a x) x := by
  refine ⟨(hasDerivAt_outgoingRight a x).differentiableAt.hasDerivAt, ?_⟩
  have hh : DifferentiableAt ℝ (deriv (outgoingRight a)) x := by
    rw [show deriv (outgoingRight a) = fun u : ℝ => amplitude a *
        (parabolicCylinderUDeriv (parameter a) (rotation * u) * rotation) from
      funext fun u => (hasDerivAt_outgoingRight a u).deriv]
    have hc : HasDerivAt (fun t : ℝ => rotation * (t : ℂ)) rotation x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul rotation)
    exact ((((hasDerivAt_parabolicCylinderUDeriv _ _).comp x hc).mul_const rotation).const_mul
      (amplitude a)).differentiableAt
  refine hh.hasDerivAt.congr_deriv ?_
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using outgoingRight_differential_equation a x

/-- The derivative jet of the reflected outgoing mode. -/
private theorem outgoingLeft_jet (a x : ℝ) :
    HasDerivAt (outgoingLeft a) (deriv (outgoingLeft a) x) x ∧
      HasDerivAt (deriv (outgoingLeft a))
        ((a ^ 2 - x ^ 2 : ℝ) * outgoingLeft a x) x := by
  have hleft : outgoingLeft a = fun t => outgoingRight a (-t) :=
    funext (outgoingLeft_def a)
  have h (t : ℝ) : HasDerivAt (outgoingLeft a) (-deriv (outgoingRight a) (-t)) t := by
    rw [hleft]
    simpa only [neg_smul, one_smul, Function.comp_def] using
      ((outgoingRight_jet a (-t)).1.scomp t (hasDerivAt_neg' (x := t)))
  have he : deriv (outgoingLeft a) = fun t => -deriv (outgoingRight a) (-t) :=
    funext fun t => (h t).deriv
  refine ⟨(h x).differentiableAt.hasDerivAt, ?_⟩
  rw [he, hleft]
  have h' := (((outgoingRight_jet a (-x)).2.scomp x (hasDerivAt_neg' (x := x))).neg)
  change HasDerivAt (fun t => -deriv (outgoingRight a) (-t)) _ x at h'
  simpa only [neg_smul, one_smul, neg_neg, even_two.neg_pow] using h'

/-- The derivative jet of the incoming-left mode. -/
private theorem incomingLeft_jet (a x : ℝ) :
    HasDerivAt (incomingLeft a) (deriv (incomingLeft a) x) x ∧
      HasDerivAt (deriv (incomingLeft a))
        ((a ^ 2 - x ^ 2 : ℝ) * incomingLeft a x) x := by
  have h (t : ℝ) : HasDerivAt (incomingLeft a) (conj (deriv (outgoingLeft a) t)) t :=
    (outgoingLeft_jet a t).1.star
  have he : deriv (incomingLeft a) = fun t => conj (deriv (outgoingLeft a) t) :=
    funext fun t => (h t).deriv
  refine ⟨(h x).differentiableAt.hasDerivAt, ?_⟩
  rw [he]
  simpa only [Complex.star_def, map_mul, conj_ofReal, incomingLeft] using
    (outgoingLeft_jet a x).2.star

/-- The outgoing mode has exactly one unit of rightward flux.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem outgoingRight_flux (a x : ℝ) :
    (starRingEnd ℂ (outgoingRight a x) * deriv (outgoingRight a) x).im = 1 := by
  let F := fun t => (conj (outgoingRight a t) * deriv (outgoingRight a) t).im
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have h := (outgoingRight_jet a t).1.star.mul (outgoingRight_jet a t).2
    have hid := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
    refine hid.congr_deriv ?_
    dsimp [Complex.star_def]
    simp only [← mul_assoc]
    rw [show conj (outgoingRight a t) * ↑(a ^ 2 - t ^ 2 : ℝ) * outgoingRight a t =
      ↑(a ^ 2 - t ^ 2 : ℝ) * (outgoingRight a t * conj (outgoingRight a t)) by ring,
      mul_comm (conj (deriv (outgoingRight a) t)), mul_conj, mul_conj, ← ofReal_mul]
    simp only [ofReal_im, add_zero]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0
  change F x = 1
  rw [h]
  dsimp only [F]
  rw [initial_product]
  simp only [add_im, neg_im, ofReal_im, neg_zero, I_im, zero_add]

/-- The reflected mode has the opposite initial slope. -/
private theorem outgoingLeft_deriv_zero (a : ℝ) :
    deriv (outgoingLeft a) 0 = -deriv (outgoingRight a) 0 := by
  have h := (((outgoingRight_jet a (- (0 : ℝ))).1.scomp 0
    (hasDerivAt_neg' (x := (0 : ℝ))))).deriv
  rw [show outgoingLeft a = fun t => outgoingRight a (-t) from funext (outgoingLeft_def a)]
  simpa only [Function.comp_def, neg_zero, neg_smul, one_smul] using h

/-- The incoming-left slope is the conjugate of the outgoing-left slope. -/
private theorem incomingLeft_deriv_zero (a : ℝ) :
    deriv (incomingLeft a) 0 = conj (deriv (outgoingLeft a) 0) :=
  ((outgoingLeft_jet a 0).1.star : HasDerivAt (incomingLeft a) _ 0).deriv

/-- Wronskian of the unit-flux left modes. -/
private theorem wronskian_incomingLeft_outgoingLeft_zero (a : ℝ) :
    wronskian (incomingLeft a) (outgoingLeft a) 0 = -2 * I := by
  have h := congrArg (starRingEnd ℂ) (initial_product a)
  simp only [map_mul, Complex.conj_conj, map_add, map_neg, Complex.conj_ofReal, conj_I] at h
  unfold wronskian
  rw [incomingLeft_deriv_zero, outgoingLeft_deriv_zero]
  simp only [incomingLeft, outgoingLeft, neg_zero, map_neg]
  linear_combination -(initial_product a) + h

/-- Wronskian of the two outgoing modes. -/
private theorem wronskian_outgoingRight_outgoingLeft_zero (a : ℝ) :
    wronskian (outgoingRight a) (outgoingLeft a) 0 =
      -2 * (outgoingRight a 0 * deriv (outgoingRight a) 0) := by
  rw [wronskian, outgoingLeft_deriv_zero]
  simp only [outgoingLeft, neg_zero]
  ring

/-- Wronskian of the incoming-left mode with the outgoing-right mode. -/
private theorem wronskian_incomingLeft_outgoingRight_zero (a : ℝ) :
    wronskian (incomingLeft a) (outgoingRight a) 0 = -2 * (Real.exp (π * a ^ 2 / 2) : ℂ) := by
  have h := congrArg (starRingEnd ℂ) (initial_product a)
  simp only [map_mul, Complex.conj_conj, map_add, map_neg, Complex.conj_ofReal, conj_I] at h
  unfold wronskian
  rw [incomingLeft_deriv_zero, outgoingLeft_deriv_zero]
  simp only [incomingLeft, outgoingLeft, neg_zero, map_neg]
  linear_combination (initial_product a) + h

/-- The norm squares of the actual Wronskian quotients. -/
private theorem norm_coefficients_sq (a : ℝ) :
    ‖incomingCoefficient a‖ ^ 2 = 1 + Real.exp (π * a ^ 2) ∧
      ‖reflectedCoefficient a‖ ^ 2 = Real.exp (π * a ^ 2) := by
  have he : Real.exp (π * a ^ 2 / 2) ^ 2 = Real.exp (π * a ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hW : ‖(-2 : ℂ) * I‖ = 2 := by norm_num [norm_mul]
  have hp : ‖outgoingRight a 0 * deriv (outgoingRight a) 0‖ =
      ‖conj (outgoingRight a 0) * deriv (outgoingRight a) 0‖ := by simp
  have hp' : ‖-(Real.exp (π * a ^ 2 / 2) : ℂ) + I‖ ^ 2 =
      1 + Real.exp (π * a ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, add_zero,
      neg_zero, zero_add, ← pow_two, even_two.neg_pow, one_pow, he]
    exact add_comm _ _
  constructor
  · rw [incomingCoefficient, wronskian_incomingLeft_outgoingLeft_zero,
      wronskian_outgoingRight_outgoingLeft_zero, norm_div, hW, norm_mul, hp, initial_product]
    rw [norm_neg, Complex.norm_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), hp']
  · rw [reflectedCoefficient, wronskian_incomingLeft_outgoingLeft_zero,
      wronskian_incomingLeft_outgoingRight_zero, norm_div, hW, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_neg, Complex.norm_ofNat, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), he]

/-- The left basis and incoming coefficient have nonzero physical denominators.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem denominators_ne_zero (a : ℝ) :
    wronskian (incomingLeft a) (outgoingLeft a) 0 ≠ 0 ∧ incomingCoefficient a ≠ 0 := by
  rw [wronskian_incomingLeft_outgoingLeft_zero]
  refine ⟨mul_ne_zero (by norm_num) I_ne_zero, ?_⟩
  have h := (norm_coefficients_sq a).1
  intro hz
  rw [hz, norm_zero, zero_pow two_ne_zero] at h
  linarith [Real.exp_pos (π * a ^ 2)]

/-- The Wronskian coefficients give the exact global solution identity.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem outgoingRight_eq_incoming_add_reflected (a x : ℝ) :
    outgoingRight a x = incomingCoefficient a * incomingLeft a x +
      reflectedCoefficient a * outgoingLeft a x := by
  let A := incomingCoefficient a
  let B := reflectedCoefficient a
  let W := wronskian (incomingLeft a) (outgoingLeft a) 0
  have hw : W ≠ 0 := (denominators_ne_zero a).1
  have hj (t : ℝ) := incomingLeft_jet a t
  have hk (t : ℝ) := outgoingLeft_jet a t
  have h := ODE.eq_of_linear_ode (p := fun _ => (0 : ℂ))
      (q := fun t : ℝ => ((a ^ 2 - t ^ 2 : ℝ) : ℂ)) (t₀ := 0)
      (f := outgoingRight a) (f' := deriv (outgoingRight a))
      (g := fun t : ℝ => A * incomingLeft a t + B * outgoingLeft a t)
      (g' := fun t : ℝ => A * deriv (incomingLeft a) t + B * deriv (outgoingLeft a) t)
      continuous_const (by fun_prop)
      (fun t => by simpa only [smul_eq_mul, zero_mul, zero_add] using outgoingRight_jet a t)
      (fun t => ⟨((hj t).1.const_mul A).add ((hk t).1.const_mul B),
        (((hj t).2.const_mul A).add ((hk t).2.const_mul B)).congr_deriv (by simp; ring)⟩)
      (by
        have hn : wronskian (incomingLeft a) (outgoingLeft a) 0 ≠ 0 := hw
        dsimp only [A, B, incomingCoefficient, reflectedCoefficient]
        field_simp [hn]
        simp only [wronskian]
        ring)
      (by
        have hn : wronskian (incomingLeft a) (outgoingLeft a) 0 ≠ 0 := hw
        dsimp only [A, B, incomingCoefficient, reflectedCoefficient]
        field_simp [hn]
        simp only [wronskian]
        ring)
  exact congrFun h.1 x

/-- The modified Weber probabilities have the exact logistic values.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem transmission_and_reflection {a : ℝ} (ha : 0 < a) :
    transmission a = 1 / (1 + Real.exp (Real.pi * a ^ 2)) ∧
      reflection a = 1 / (1 + Real.exp (-Real.pi * a ^ 2)) ∧
        transmission a + reflection a = 1 := by
  rw [transmission, reflection, (norm_coefficients_sq a).1, (norm_coefficients_sq a).2]
  have hr : Real.exp (-π * a ^ 2) = (Real.exp (π * a ^ 2))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [hr]
  have he : 0 < Real.exp (π * a ^ 2) := zero_lt_one.trans_le
    (Real.one_le_exp_iff.mpr (mul_nonneg Real.pi_pos.le (pow_nonneg ha.le _)))
  refine ⟨by rw [one_div], ?_, ?_⟩
  · field_simp [he.ne']
    ring
  · field_simp

/-- The recessive real Weber mode, in the coordinates of the bound-state equation. -/
private def boundMode (a x : ℝ) : ℝ :=
  (parabolicCylinderU (↑(-(a ^ 2) / 2 : ℝ)) (↑(Real.sqrt 2 * x : ℝ))).re

/-- The first derivative of the recessive real Weber mode. -/
private def boundModeDeriv (a x : ℝ) : ℝ :=
  Real.sqrt 2 * (parabolicCylinderUDeriv (↑(-(a ^ 2) / 2 : ℝ)) (↑(Real.sqrt 2 * x : ℝ))).re

/-- Derivatives of the recessive mode in the bound-state coordinates. -/
private theorem boundMode_jet (a x : ℝ) :
    HasDerivAt (boundMode a) (boundModeDeriv a x) x ∧
      HasDerivAt (boundModeDeriv a) ((x ^ 2 - a ^ 2) * boundMode a x) x := by
  let c : ℝ := Real.sqrt 2
  let p : ℝ := -(a ^ 2) / 2
  have hc : HasDerivAt (fun t : ℝ => c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  constructor
  · have h := (CylinderRealZeros.hasDerivAt_re p (c * x)).comp x hc
    exact h.congr_deriv (mul_comm _ _)
  · have h := ((CylinderRealZeros.hasDerivAt_deriv_re p (c * x)).comp x hc).const_mul c
    refine h.congr_deriv ?_
    have hs : c ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    change c * (((c * x) ^ 2 / 4 + p) * boundMode a x * c) = _
    rw [show c * (((c * x) ^ 2 / 4 + p) * boundMode a x * c) =
      (c ^ 2 * (c ^ 2 * x ^ 2 / 4 + p)) * boundMode a x by ring, hs]
    dsimp [p]
    ring

/-- The recessive Weber mode is twice continuously differentiable. -/
private theorem boundMode_contDiff (a : ℝ) : ContDiff ℝ 2 (boundMode a) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (boundMode_jet a x).1.differentiableAt, by simp, ?_⟩
  have hd : deriv (boundMode a) = boundModeDeriv a := funext fun x => (boundMode_jet a x).1.deriv
  rw [hd, contDiff_one_iff_deriv]
  refine ⟨fun x => (boundMode_jet a x).2.differentiableAt, ?_⟩
  have hd' : deriv (boundModeDeriv a) = fun x => (x ^ 2 - a ^ 2) * boundMode a x :=
    funext fun x => (boundMode_jet a x).2.deriv
  rw [hd']
  exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 - a ^ 2)).mul
    (continuous_iff_continuousAt.mpr fun x => (boundMode_jet a x).1.continuousAt)

/-- Decay of the recessive real Weber mode at positive infinity. -/
private theorem boundMode_tendsto_atTop (a : ℝ) : Tendsto (boundMode a) atTop (𝓝 0) := by
  have h := (CylinderRealZeros.tendsto_parabolicCylinderU (-(a ^ 2) / 2)).comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  change Tendsto (fun x : ℝ => (parabolicCylinderU (↑(-(a ^ 2) / 2 : ℝ))
    (↑(Real.sqrt 2 * x : ℝ))).re) atTop (𝓝 0)
  simpa only [Function.comp_def, id_eq, zero_re] using (Complex.continuous_re.tendsto 0).comp h

/-- A real Weber solution whose initial value and slope vanish is the zero solution. -/
private theorem weber_eq_zero_of_initial {a x : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' ((t ^ 2 - a ^ 2) * f t) t)
    (h₀ : f x = 0) (h₁ : f' x = 0) : f = 0 ∧ f' = 0 := by
  exact ODE.eq_of_linear_ode (p := fun _ => (0 : ℝ)) (q := fun t => t ^ 2 - a ^ 2)
    (g := 0) (g' := 0) continuous_const (by fun_prop)
    (fun t => by simpa only [smul_eq_mul, zero_mul, zero_add] using hf t)
    (fun t => by simp)
    h₀ h₁

/-- Two decaying real Weber solutions have zero Wronskian, by nonoscillation past the
turning point. -/
private theorem weber_wronskian_zero_of_decay {a : ℝ} (ha : 0 ≤ a)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' ((t ^ 2 - a ^ 2) * f t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' ((t ^ 2 - a ^ 2) * g t) t)
    (hfl : Tendsto f atTop (𝓝 0)) (hgl : Tendsto g atTop (𝓝 0)) :
    f 0 * g' 0 - f' 0 * g 0 = 0 := by
  let W := fun x => f x * g' x - f' x * g x
  have hW (x : ℝ) : HasDerivAt W 0 x := by
    refine (((hf x).1.mul (hg x).2).sub ((hf x).2.mul (hg x).1)).congr_deriv ?_
    ring
  change W 0 = 0
  rw [is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt) (fun x => (hW x).deriv) 0 a]
  by_contra hW₀
  let y := fun x => f a * g x - g a * f x
  let y' := fun x => f a * g' x - g a * f' x
  have hy (x : ℝ) : HasDerivAt y (y' x) x ∧ HasDerivAt y' ((x ^ 2 - a ^ 2) * y x) x := by
    refine ⟨((hg x).1.const_mul (f a)).sub ((hf x).1.const_mul (g a)), ?_⟩
    refine (((hg x).2.const_mul (f a)).sub ((hf x).2.const_mul (g a))).congr_deriv ?_
    dsimp [y]
    ring
  have hlim : Tendsto y atTop (𝓝 0) := by
    simpa [y] using (hgl.const_mul (f a)).sub (hfl.const_mul (g a))
  have hs : ∀ x, a ≤ x → y x = 0 → y' x ≠ 0 := by
    intro x _ h₀ h₁
    apply hW₀
    have h := congrFun (weber_eq_zero_of_initial hy h₀ h₁).2 a
    change f a * g' a - g a * f' a = 0 at h
    simpa only [W, mul_comm (g a) (f' a)] using h
  have hq : ∀ x, a ≤ x → 0 ≤ x ^ 2 - a ^ 2 := fun x hx =>
    sub_nonneg.mpr (pow_le_pow_left₀ ha hx 2)
  exact (CylinderRealZeros.no_zero_of_decay (fun x _ => (hy x).1) (fun x _ => (hy x).2)
    hq hlim hs a le_rfl) (by dsimp [y]; ring)

/-- The initial value and slope of the recessive mode give the Gamma Wronskian. -/
private theorem boundMode_initial_product_eq_zero {a : ℝ}
    (h : boundMode a 0 * boundModeDeriv a 0 = 0) :
    Gamma (1 / 2 + ↑(-(a ^ 2) / 2 : ℝ)) = 0 := by
  let p : ℝ := -(a ^ 2) / 2
  have hreal : (parabolicCylinderU p 0).re * (parabolicCylinderUDeriv p 0).re = 0 := by
    apply mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
    simpa only [boundMode, boundModeDeriv, mul_zero, ofReal_zero, p, mul_left_comm] using h
  have hc : parabolicCylinderU p 0 * parabolicCylinderUDeriv p 0 = 0 := by
    have hu := CylinderRealZeros.eq_re p 0
    have hd := CylinderRealZeros.deriv_eq_re p 0
    simp only [ofReal_zero] at hu hd
    calc
      _ = (↑((parabolicCylinderU p 0).re * (parabolicCylinderUDeriv p 0).re) : ℂ) := by
        rw [Complex.ofReal_mul, ← hu, ← hd]
      _ = 0 := by rw [hreal, ofReal_zero]
  have hw := parabolicCylinderU_wronskian_neg (p : ℂ) 0
  rw [(hasDerivAt_parabolicCylinderU_neg _ _).deriv, deriv_parabolicCylinderU, neg_zero] at hw
  have hzero : (↑(Real.sqrt (2 * π)) : ℂ) / Gamma (1 / 2 + p) = 0 := by
    rw [← hw, mul_neg, mul_comm (parabolicCylinderUDeriv _ _), hc, neg_zero, sub_self]
  exact (div_eq_zero_iff.mp hzero).resolve_left (ofReal_ne_zero.mpr (by positivity))

/-- A real Weber bound state exists precisely at an odd positive square energy.
Olver, Chapter 13, §15, pp. 513–516. -/
theorem isBoundState_iff_odd_square {a : ℝ} (ha : 0 < a) :
    ODE.ConfiningPotential.IsBoundState (fun x : ℝ => x ^ 2) a ↔
      ∃ n : ℕ, a ^ 2 = 2 * n + 1 := by
  constructor
  · rintro ⟨w, hw, hwne, hode, htop, hbot⟩
    have hj (x : ℝ) : HasDerivAt w (deriv w x) x ∧
        HasDerivAt (deriv w) ((x ^ 2 - a ^ 2) * w x) x := by
      refine ⟨(hw.differentiable (by norm_num) x).hasDerivAt, ?_⟩
      have hcd : ContDiff ℝ 1 (deriv w) := hw.deriv'
      have h := (hcd.differentiable one_ne_zero x).hasDerivAt
      rw [← hode x, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact h
    have hr (x : ℝ) : HasDerivAt (fun t => w (-t)) (-deriv w (-x)) x ∧
        HasDerivAt (fun t => -deriv w (-t)) ((x ^ 2 - a ^ 2) * w (-x)) x := by
      refine ⟨?_, ?_⟩
      · simpa [Function.comp_def] using (hj (-x)).1.comp x (hasDerivAt_neg' (x := x))
      · simpa [Function.comp_def] using
          (((hj (-x)).2.comp x (hasDerivAt_neg' (x := x))).const_mul (-1 : ℝ))
    have h₁ := weber_wronskian_zero_of_decay ha.le hj (boundMode_jet a) htop
      (boundMode_tendsto_atTop a)
    have h₂ := weber_wronskian_zero_of_decay ha.le hr (boundMode_jet a)
      (hbot.comp tendsto_neg_atTop_atBot) (boundMode_tendsto_atTop a)
    simp only [neg_zero] at h₂
    have hp : w 0 * boundModeDeriv a 0 = 0 := by linear_combination (h₁ + h₂) / 2
    have hq : deriv w 0 * boundMode a 0 = 0 := by linear_combination (h₂ - h₁) / 2
    have hg : boundMode a 0 * boundModeDeriv a 0 = 0 := by
      by_cases hw₀ : w 0 = 0
      · have hw₁ : deriv w 0 ≠ 0 := fun h => hwne (weber_eq_zero_of_initial hj hw₀ h).1
        exact mul_eq_zero_of_left ((mul_eq_zero.mp hq).resolve_left hw₁) _
      · exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hp).resolve_left hw₀)
    obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).1 (boundMode_initial_product_eq_zero hg)
    refine ⟨n, ?_⟩
    have he := congrArg Complex.re hn
    norm_num [Complex.add_re, Complex.div_re, ← Complex.ofReal_pow] at he
    linarith
  · rintro ⟨n, hn⟩
    have hparam : (↑(-(a ^ 2) / 2 : ℝ) : ℂ) = -(n : ℂ) - 1 / 2 := by
      rw [hn]
      push_cast
      ring
    have hparity (x : ℝ) : boundMode a (-x) = (-1 : ℝ) ^ n * boundMode a x := by
      unfold boundMode
      rw [mul_neg, ofReal_neg, hparam, parabolicCylinderU_neg_nat_sub_half_neg]
      have hcast : (↑((-1 : ℝ) ^ n) : ℂ) = (-1 : ℂ) ^ n := by push_cast; rfl
      rw [← hcast, Complex.re_ofReal_mul]
    have hnz : boundMode a ≠ 0 := by
      intro hzero
      have h₀ : (parabolicCylinderU (↑(-(a ^ 2) / 2 : ℝ)) 0).re = 0 := by
        simpa [boundMode] using congrFun hzero 0
      have h₁ := (boundMode_jet a 0).1.deriv
      rw [hzero, show deriv (0 : ℝ → ℝ) 0 = 0 from deriv_const _ _] at h₁
      apply CylinderRealZeros.zero_simple (-(a ^ 2) / 2) 0 h₀
      apply mul_left_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
      simpa only [boundModeDeriv, mul_zero, ofReal_zero, mul_zero] using h₁.symm
    refine ⟨boundMode a, boundMode_contDiff a, hnz, fun x => ?_, boundMode_tendsto_atTop a, ?_⟩
    · have hD : deriv (boundMode a) = boundModeDeriv a :=
        funext fun t => (boundMode_jet a t).1.deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hD]
      exact (boundMode_jet a x).2.deriv
    · have h := ((boundMode_tendsto_atTop a).comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)
      refine (by simpa only [mul_zero, Function.comp_apply] using h : Tendsto
        (fun x => (-1 : ℝ) ^ n * boundMode a (-x)) atBot (𝓝 0)).congr fun x => ?_
      exact (hparity (-x)).symm.trans (by rw [neg_neg])

end DLMF.Confluent.WeberScattering
