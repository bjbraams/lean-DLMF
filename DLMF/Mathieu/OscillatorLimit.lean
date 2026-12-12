/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Functions
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import all DLMF.Mathieu.Hill.IncePolynomials
import DLMF.Mathieu.SturmBridge
import DLMFMathlib.Analysis.ODE.ParameterDependence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

import DLMF.OrthogonalPolynomials.HermiteZeroBounds
import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Analysis.Calculus.Deriv.Shift
import all DLMFMathlib.Analysis.ODE.SturmLiouville
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import DLMFMathlib.Analysis.ODE.SturmDeformation
import DLMFMathlib.Analysis.ODE.SturmComparison
import DLMFMathlib.Analysis.Calculus.ApproximateZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact

/-!
# The harmonic-oscillator limit of the angular Mathieu equation

For `q = h²`, the coordinate `x = 2√h (π/2 - z)` makes the Mathieu potential
`h sin²(x / (2√h))` on `[0, π√h]`. The rescaled energies are bounded, and any limiting
initial-value solution has the same number of positive zeros as the Mathieu mode. In the
classically forbidden interval the square of the solution is nonincreasing because of the
separated boundary condition. The limiting Wronskian with the Hermite function therefore
vanishes at infinity, so strict Sturm comparison identifies the energy as `m + 1/2`.
The resulting convergence of the normalized solutions gives the large-`q` zeros in DLMF §28.9.
-/

noncomputable section

open Complex Set Filter ODE Polynomial Asymptotics
open scoped Real Topology

namespace DLMF.Mathieu.OscillatorLimit

/-- The scaled Mathieu potential in sinc form, including zero inverse radius. -/
private def potential (r x : ℝ) : ℝ := x ^ 2 / 4 * (Real.sinc (r * x / 2)) ^ 2

/-- Length of the scaled quarter period at parameter h. -/
private def length (h : ℝ) : ℝ := π * Real.sqrt h

/-- Reflection and contraction from oscillator position to Mathieu angle. -/
private def angle (h x : ℝ) : ℝ := π / 2 - x / (2 * Real.sqrt h)

/-- Cosine mode of index m or sine mode of index m+1. -/
private def mode (sine : Bool) (m : ℕ) (q : ℝ) (x : ℂ) : ℂ :=
  if sine then mathieuSe (m + 1) x q else mathieuCe m x q

/-- Characteristic value corresponding to the chosen cosine or sine mode. -/
private def characteristicValue (sine : Bool) (m : ℕ) (q : ℝ) : ℝ :=
  if sine then mathieuB (m + 1) q else mathieuA m q

/-- Energy after subtracting the potential minimum and rescaling by 4h. -/
private def energy (sine : Bool) (m : ℕ) (h : ℝ) : ℝ :=
  (characteristicValue sine m (h ^ 2) + 2 * h ^ 2) / (4 * h)

/-- Inverse square root of the positive scaling parameter. -/
private def inverseRadius (h : ℝ) : ℝ := (Real.sqrt h)⁻¹

/-- Odd indices impose the Dirichlet condition at the oscillator origin. -/
private def leftDirichlet (m : ℕ) : Bool := if Even m then false else true

/-- The parity-normalized solution with specified inverse radius and energy. -/
private def basic (odd : Bool) (p : ℝ × ℝ) : ℝ → ℝ := ODE.basicSolution (potential p.1) odd p.2

/-- Inverse radius and rescaled energy of a Mathieu mode. -/
private def parameter (sine : Bool) (m : ℕ) (h : ℝ) : ℝ × ℝ :=
  (inverseRadius h, energy sine m h)

/-- The sinc potential is jointly continuous in inverse radius and position. -/
private theorem continuous_potential : Continuous (Function.uncurry potential) := by
  change Continuous (fun p : ℝ × ℝ =>
    p.2 ^ 2 / 4 * (Real.sinc (p.1 * p.2 / 2)) ^ 2)
  exact (continuous_snd.pow 2 |>.div_const _).mul
    ((Real.continuous_sinc.comp ((continuous_fst.mul continuous_snd).div_const _)).pow 2)

/-- Zero inverse radius gives the harmonic oscillator potential x²/4. -/
private theorem potential_zero (x : ℝ) : potential 0 x = x ^ 2 / 4 := by
  simp [potential, Real.sinc_zero]

/-- The sinc potential is everywhere nonnegative. -/
private theorem potential_nonneg (r x : ℝ) : 0 ≤ potential r x := by unfold potential; positivity

/-- The oscillator potential bounds the sinc potential from above. -/
private theorem potential_le_quadratic (r x : ℝ) : potential r x ≤ x ^ 2 / 4 := by
  have hs := Real.abs_sinc_le_one (r * x / 2)
  have hs' : Real.sinc (r * x / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sinc (r * x / 2))]
  exact (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ x ^ 2 / 4)).trans_eq (mul_one _)

/-- At positive scale the sinc potential equals h times a squared sine. -/
private theorem scaled_potential {h : ℝ} (hh : 0 < h) (x : ℝ) :
    potential (inverseRadius h) x = h * Real.sin (x / (2 * Real.sqrt h)) ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [potential, inverseRadius, Real.sinc_zero]
  rw [potential, inverseRadius, show (Real.sqrt h)⁻¹ * x / 2 = x / (2 * Real.sqrt h) by ring,
    Real.sinc_of_ne_zero (div_ne_zero hx (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hh).ne')),
    div_pow]
  field_simp [hx, (Real.sqrt_pos.mpr hh).ne']
  rw [Real.sq_sqrt hh.le]
  ring

/-- The oscillator origin corresponds to angle π/2. -/
private theorem angle_zero (h : ℝ) : angle h 0 = π / 2 := by simp [angle]

/-- The right endpoint of the scaled interval corresponds to angle zero. -/
private theorem angle_length {h : ℝ} (hh : 0 < h) : angle h (length h) = 0 := by
  rw [angle, length]
  field_simp [(Real.sqrt_pos.mpr hh).ne']
  ring

/-- The angle map has constant slope given by the negative inverse double square root. -/
private theorem hasDerivAt_angle (h x : ℝ) : HasDerivAt (angle h) (-(2 * Real.sqrt h)⁻¹) x := by
  change HasDerivAt (fun y : ℝ => π / 2 - y / (2 * Real.sqrt h)) _ x
  simpa only [id_eq, ← one_div] using!
    ((hasDerivAt_id x).div_const (2 * Real.sqrt h)).const_sub (π / 2)

/-- The angle substitution converts the Mathieu equation into the scaled oscillator equation. -/
private theorem isSturmLiouvilleSolution_comp_angle {a h : ℝ} {w : ℝ → ℝ}
    (hh : 0 < h)
    (hw : ODE.IsSturmLiouvilleSolution (fun x => 2 * h ^ 2 * Real.cos (2 * x)) a w) :
    ODE.IsSturmLiouvilleSolution (potential (inverseRadius h)) ((a + 2 * h ^ 2) / (4 * h))
      (w ∘ angle h) := by
  have hd (x : ℝ) : HasDerivAt (w ∘ angle h) (deriv w (angle h x) * -(2 * Real.sqrt h)⁻¹) x :=
    (hw.hasDerivAt (angle h x)).comp x (hasDerivAt_angle h x)
  refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
  have hD : deriv (w ∘ angle h) = fun x => deriv w (angle h x) * -(2 * Real.sqrt h)⁻¹ :=
    funext fun x => (hd x).deriv
  rw [hD]
  have H := (((hw.2 (angle h x)).comp x (hasDerivAt_angle h x)).mul_const (-(2 * Real.sqrt h)⁻¹))
  change HasDerivAt (fun y => deriv w (angle h y) * -(2 * Real.sqrt h)⁻¹) _ x at H
  refine H.congr_deriv ?_
  change (2 * h ^ 2 * Real.cos (2 * angle h x) - a) * w (angle h x) * -(2 * Real.sqrt h)⁻¹ *
    -(2 * Real.sqrt h)⁻¹ =
      (potential (inverseRadius h) x - (a + 2 * h ^ 2) / (4 * h)) * w (angle h x)
  have hcos : Real.cos (2 * angle h x) = 2 * Real.sin (x / (2 * Real.sqrt h)) ^ 2 - 1 := by
    rw [angle, show 2 * (π / 2 - x / (2 * Real.sqrt h)) =
      π - 2 * (x / (2 * Real.sqrt h)) by ring, Real.cos_pi_sub, Real.cos_two_mul_eq_one_sub]
    ring
  rw [scaled_potential hh, mul_assoc ((2 * h ^ 2 * Real.cos (2 * angle h x) - a) * w (angle h x)),
    hcos]
  have hsq : (2 * Real.sqrt h) ^ 2 = 4 * h := by
    rw [mul_pow, Real.sq_sqrt hh.le]; norm_num
  rw [show -(2 * Real.sqrt h)⁻¹ * -(2 * Real.sqrt h)⁻¹ = (4 * h)⁻¹ by
    rw [neg_mul_neg, ← sq, inv_pow, hsq]]
  field_simp [hh.ne']
  ring

/-- The sine mode index shift gives the prescribed left boundary condition. -/
private theorem left_odd_sine (m : ℕ) :
    (if Even (m + 1) then true else false) = leftDirichlet m := by
  have he : Even (m + 1) ↔ ¬Even m := by simp only [Nat.even_iff]; omega
  by_cases hm : Even m <;> simp [he, hm, leftDirichlet]

/-- The selected mode satisfies the separated boundary data and has ⌊m/2⌋ interior zeros. -/
private theorem mode_data (sine : Bool) (m : ℕ) (q : ℝ) :
    let w : ℝ → ℝ := fun x => (mode sine m q x).re
    (∀ x : ℝ, ((w x : ℝ) : ℂ) = mode sine m q x) ∧
      ODE.IsSturmLiouvilleSolution (fun x => 2 * q * Real.cos (2 * x))
        (characteristicValue sine m q) w ∧
      w ≠ 0 ∧ ODE.SatisfiesSeparatedBC (π / 2) sine (leftDirichlet m) w ∧
      {x | x ∈ Ioo 0 (π / 2) ∧ w x = 0}.ncard = m / 2 := by
  have hpot : InceLimit.potential (2 * q) 0 = fun x => 2 * q * Real.cos (2 * x) := by
    funext x; simp [InceLimit.potential]
  cases sine with
  | false =>
    have H := InceLimit.mathieuCe_mode m q
    have Hne := InceLimit.Mode.ne_zero H
    exact ⟨H.real, by simpa [mode, characteristicValue, InceLimit.gauge, hpot]
      using H.equation, by simpa [mode, InceLimit.gauge] using Hne,
      by simpa [mode, leftDirichlet, InceLimit.gauge] using H.boundary,
      by simpa [mode, InceLimit.gauge] using H.zeros⟩
  | true =>
    have H := InceLimit.mathieuSe_mode (m := m + 1) (by omega) q
    have Hne := InceLimit.Mode.ne_zero H
    exact ⟨H.real, by simpa [mode, characteristicValue, InceLimit.gauge, hpot]
      using H.equation, by simpa [mode, InceLimit.gauge] using Hne,
      by
        have he : decide (Even (m + 1)) = leftDirichlet m := by
          rw [← left_odd_sine]
          split_ifs with h <;> simp [h]
        simpa [mode, InceLimit.gauge, he] using H.boundary,
      by simpa [mode, InceLimit.gauge] using H.zeros⟩

/-- The angle map identifies the open oscillator interval with the open quarter period. -/
private theorem angle_mem_Ioo {h : ℝ} (hh : 0 < h) (x : ℝ) :
    x ∈ Ioo 0 (length h) ↔ angle h x ∈ Ioo 0 (π / 2) := by
  have hs : 0 < 2 * Real.sqrt h := by positivity
  simp only [mem_Ioo, angle, length]
  constructor
  · rintro ⟨hx0, hxL⟩
    constructor
    · have : x / (2 * Real.sqrt h) < π / 2 := (div_lt_iff₀ hs).mpr (by linarith)
      linarith
    · have : 0 < x / (2 * Real.sqrt h) := div_pos hx0 hs
      linarith
  · rintro ⟨hx0, hxL⟩
    constructor
    · have : 0 < x / (2 * Real.sqrt h) := by linarith
      exact (div_pos_iff_of_pos_right hs).mp this
    · have : x / (2 * Real.sqrt h) < π / 2 := by linarith
      have := (div_lt_iff₀ hs).mp this
      linarith

/-- Rescaling preserves the boundary conditions and the interior zero count. -/
private theorem rescaled_mode (sine : Bool) (m : ℕ) {h : ℝ} (hh : 0 < h) :
    let U := basic (leftDirichlet m) (parameter sine m h)
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ, mode sine m (h ^ 2) (angle h x) = (c * U x : ℝ)) ∧
      ODE.SatisfiesSeparatedBC (length h) (leftDirichlet m) sine U ∧
      {x | x ∈ Ioo 0 (length h) ∧ U x = 0}.ncard = m / 2 := by
  let w : ℝ → ℝ := fun x => (mode sine m (h ^ 2) x).re
  let V := potential (inverseRadius h)
  let U := basic (leftDirichlet m) (parameter sine m h)
  let P := w ∘ angle h
  have hV : Continuous V := continuous_potential.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hreal, hw, hne, hbc, hcard⟩ := mode_data sine m (h ^ 2)
  have hP : ODE.IsSturmLiouvilleSolution V (energy sine m h) P :=
    isSturmLiouvilleSolution_comp_angle hh hw
  have hsurj : Function.Surjective (angle h) := by
    intro x
    refine ⟨(2 * Real.sqrt h) * (π / 2 - x), ?_⟩
    rw [angle, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hh).ne')]
    ring
  have hPinj : Function.Injective (angle h) := by
    intro x y he
    simp only [angle, sub_right_inj] at he
    exact (div_left_inj₀ (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hh).ne')).mp he
  have hPne : P ≠ 0 := by
    intro hz
    apply hne
    funext x
    obtain ⟨y, rfl⟩ := hsurj x
    exact congrFun hz y
  have hPd (x : ℝ) : deriv P x = deriv w (angle h x) * -(2 * Real.sqrt h)⁻¹ :=
    ((hw.hasDerivAt (angle h x)).comp x (hasDerivAt_angle h x)).deriv
  have hbcP : ODE.SatisfiesSeparatedBC (length h) (leftDirichlet m) sine P := by
    refine ⟨?_, ?_⟩
    · have h0 := hbc.2
      cases hd : leftDirichlet m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      · rw [hPd, angle_zero, h0, zero_mul]
      · exact show w (angle h 0) = 0 by rw [angle_zero]; exact h0
    · have h0 := hbc.1
      cases sine <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
      · rw [hPd, angle_length hh, h0, zero_mul]
      · exact show w (angle h (length h)) = 0 by rw [angle_length hh]; exact h0
  let c := if leftDirichlet m then deriv P 0 else P 0
  have hc : P = fun x => c * U x :=
    ODE.isSturmLiouvilleSolution_eq_mul_basicSolution hV hP hbcP.1
  have hc' (x : ℝ) : P x = c * U x := congrFun hc x
  have hc0 : c ≠ 0 := by
    intro hcz
    apply hPne
    funext x
    rw [hc', hcz, zero_mul, Pi.zero_apply]
  have hcd (x : ℝ) : deriv P x = c * deriv U x := by
    have hUsol := (ODE.basicSolution_initial_and_isSol hV (leftDirichlet m) (energy sine m h)).2.2
    rw [funext hc']
    exact deriv_const_mul c (show DifferentiableAt ℝ U x from hUsol.1 x)
  have hbcU : ODE.SatisfiesSeparatedBC (length h) (leftDirichlet m) sine U := by
    refine ⟨?_, ?_⟩
    · have hbase := ODE.basicSolution_initial_and_isSol hV (leftDirichlet m) (energy sine m h)
      cases hd : leftDirichlet m
      · exact hbase.2.1.trans (by simp [basicInitSlope, hd])
      · exact hbase.1.trans (by simp [basicInitValue, hd])
    · have h0 := hbcP.2
      cases sine
      · exact (mul_eq_zero.mp ((hcd _).symm.trans h0)).resolve_left hc0
      · exact (mul_eq_zero.mp ((hc' _).symm.trans h0)).resolve_left hc0
  refine ⟨⟨c, hc0, fun x => ?_⟩, hbcU, ?_⟩
  · rw [← hreal (angle h x)]
    exact_mod_cast hc' x
  · rw [← hcard]
    refine Set.ncard_congr (fun x _ => angle h x) (fun x hx => ?_)
      (fun x y _ _ hxy => hPinj hxy) (fun y hy => ?_)
    · have hUx : U x = 0 := hx.2
      exact ⟨(angle_mem_Ioo hh x).mp hx.1, by change P x = 0; rw [hc', hUx, mul_zero]⟩
    · obtain ⟨x, rfl⟩ := hsurj y
      have hx := (mul_eq_zero.mp ((hc' x).symm.trans hy.2)).resolve_left hc0
      exact ⟨x, ⟨(angle_mem_Ioo hh x).mpr hy.1, hx⟩, rfl⟩

/-- The reciprocal square root of two used to rescale Hermite functions. -/
private def hermiteScale : ℝ := (Real.sqrt 2)⁻¹

/-- The Hermite mode evaluated at the scaled oscillator coordinate. -/
private def hermiteMode (m : ℕ) (x : ℝ) : ℝ := TauCeti.hermiteFunction m (hermiteScale * x)

/-- The Hermite coordinate scale is positive. -/
private theorem hermiteScale_pos : 0 < hermiteScale := by unfold hermiteScale; positivity

/-- The Hermite coordinate scale has square one half. -/
private theorem hermiteScale_sq : hermiteScale ^ 2 = 1 / 2 := by
  rw [hermiteScale, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Multiplication by √2 undoes the Hermite scaling. -/
private theorem hermiteScale_mul_sqrt_two (x : ℝ) : (hermiteScale * x) * Real.sqrt 2 = x := by
  rw [hermiteScale, mul_comm _ x, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

/-- The scaled mode vanishes precisely at roots of the Hermite polynomial. -/
private theorem hermiteMode_zero_iff (m : ℕ) (x : ℝ) :
    hermiteMode m x = 0 ↔ Polynomial.aeval x (Polynomial.hermite m) = (0 : ℝ) := by
  rw [hermiteMode, TauCeti.hermiteFunction_def, hermiteScale_mul_sqrt_two, div_eq_zero_iff,
    mul_eq_zero]
  simp only [Real.exp_ne_zero, TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero, or_false]

/-- The two Hermite function normalizations have identical zeros. -/
private theorem hermiteFunction_zero_iff (m : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction m x = 0 ↔
      DLMF.OrthogonalPolynomials.HermiteFixedX.hermiteFunction m x = 0 := by
  rw [TauCeti.hermiteFunction_def, DLMF.OrthogonalPolynomials.HermiteFixedX.hermiteFunction,
    div_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    show (DLMF.OrthogonalPolynomials.hermiteRealPolynomial m).eval x =
      (Polynomial.aeval x (DLMF.OrthogonalPolynomials.hermitePolynomialH m) : ℝ) by
        rw [Polynomial.aeval_def, DLMF.OrthogonalPolynomials.hermiteRealPolynomial,
          Polynomial.eval_map, algebraMap_int_eq],
    DLMF.OrthogonalPolynomials.aeval_hermitePolynomialH_eq_hermite, mul_eq_zero,
    mul_comm (Real.sqrt 2) x]
  have hp : (2 : ℝ) ^ ((m : ℝ) / 2) ≠ 0 := by positivity
  simp only [Real.exp_ne_zero, TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero,
    hp, or_false, false_or]

/-- Differentiation of the Hermite mode introduces the scale factor. -/
private theorem hasDerivAt_hermiteMode (m : ℕ) (x : ℝ) :
    HasDerivAt (hermiteMode m) (hermiteScale * deriv (TauCeti.hermiteFunction m) (hermiteScale * x))
      x := by
  have hd := (TauCeti.hasDerivAt_hermiteFunction m (hermiteScale * x)).differentiableAt.hasDerivAt
  have h := hd.comp x ((hasDerivAt_id x).const_mul hermiteScale)
  exact h.congr_deriv (by rw [mul_one, mul_comm])

/-- The scaled Hermite mode solves the oscillator equation with energy m+1/2. -/
private theorem hermiteMode_equation (m : ℕ) :
    ODE.IsSturmLiouvilleSolution (fun x : ℝ => x ^ 2 / 4) ((m : ℝ) + 1 / 2) (hermiteMode m) := by
  refine ⟨fun x => (hasDerivAt_hermiteMode m x).differentiableAt, fun x => ?_⟩
  rw [funext fun y => (hasDerivAt_hermiteMode m y).deriv]
  have h := (((TauCeti.hasDerivAt_deriv_hermiteFunction m (hermiteScale * x)).comp x
    ((hasDerivAt_id x).const_mul hermiteScale)).const_mul hermiteScale)
  apply h.congr_deriv
  have he (c y n f : ℝ) : c * (((c * y) ^ 2 - (2 * n + 1)) * f * (c * 1)) =
      (c ^ 2 * c ^ 2 * y ^ 2 - c ^ 2 * (2 * n + 1)) * f := by ring
  rw [he, hermiteScale_sq]
  dsimp only [id_eq, hermiteMode]
  ring

/-- Parity selects a vanishing value or derivative at the origin. -/
private theorem hermiteMode_left (m : ℕ) :
    if Even m then deriv (hermiteMode m) 0 = 0 else hermiteMode m 0 = 0 := by
  have hpar (x : ℝ) : hermiteMode m (-x) = (-1 : ℝ) ^ m * hermiteMode m x := by
    rw [hermiteMode, hermiteMode, mul_neg, TauCeti.hermiteFunction_neg]
  rcases Nat.even_or_odd m with hm | hm
  · rw [ite_eq_left hm]
    have he (x : ℝ) : hermiteMode m (-x) = hermiteMode m x := by rw [hpar, hm.neg_one_pow, one_mul]
    have h := deriv_comp_neg (f := hermiteMode m) (x := (0 : ℝ))
    rw [funext he, neg_zero] at h
    linarith
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm)]
    have h := hpar 0
    rw [neg_zero, hm.neg_one_pow, neg_one_mul] at h
    linarith

/-- The scaled Hermite mode decays at positive infinity. -/
private theorem hermiteMode_tendsto_zero (m : ℕ) :
    Tendsto (hermiteMode m) atTop (𝓝 0) := by
  have ht := ((TauCeti.hermiteSchwartzMap m).tendsto_cocompact.mono_left atTop_le_cocompact).comp
    (tendsto_id.const_mul_atTop hermiteScale_pos)
  refine ht.congr (fun x => ?_)
  simp only [Function.comp_apply, id_eq, TauCeti.hermiteSchwartzMap_apply, hermiteMode]

/-- The derivative of the scaled Hermite mode decays at positive infinity. -/
private theorem hermiteMode_deriv_tendsto_zero (m : ℕ) :
    Tendsto (deriv (hermiteMode m)) atTop (𝓝 0) := by
  let G := SchwartzMap.derivCLM ℝ ℝ (TauCeti.hermiteSchwartzMap m)
  have ht := (G.tendsto_cocompact.mono_left atTop_le_cocompact).comp
    (tendsto_id.const_mul_atTop hermiteScale_pos)
  have h (x : ℝ) : G x = deriv (TauCeti.hermiteFunction m) x := by
    dsimp only [G]
    rw [SchwartzMap.derivCLM_apply, TauCeti.coe_hermiteSchwartzMap]
  simpa only [mul_zero] using ((ht.const_mul hermiteScale).congr (fun x => by
    rw [Function.comp_apply, id_eq, h, (hasDerivAt_hermiteMode m x).deriv]))

/-- The Hermite mode has exactly ⌊m/2⌋ positive zeros. -/
private theorem hermiteMode_roots (m : ℕ) :
    {x : ℝ | 0 < x ∧ hermiteMode m x = 0}.Finite ∧
      {x : ℝ | 0 < x ∧ hermiteMode m x = 0}.ncard = m / 2 := by
  open DLMF.OrthogonalPolynomials in
  have hroots : ∃ t : Fin (m / 2) → ℝ, StrictMono t ∧ (∀ i, 0 < t i) ∧
      ∀ x : ℝ, 0 < x →
        (HermiteFixedX.hermiteFunction m x = 0 ↔ ∃ i, x = t i) := by
    rcases Nat.even_or_odd m with hm | hm
    · have h : m = 2 * (m / 2) := by have := hm.two_dvd; omega
      obtain ⟨t, h₁, h₂, h₃⟩ := HermiteZeroBounds.positive_roots_even (m / 2)
      exact ⟨t, h₁, h₂, fun x hx => by simpa only [← h] using h₃ x hx⟩
    · have h : m = 2 * (m / 2) + 1 := by obtain ⟨k, hk⟩ := hm; omega
      obtain ⟨t, h₁, h₂, h₃⟩ := HermiteZeroBounds.positive_roots_odd (m / 2)
      exact ⟨t, h₁, h₂, fun x hx => by simpa only [← h] using h₃ x hx⟩
  obtain ⟨t, ht, htpos, htroot⟩ := hroots
  let f := fun i : Fin (m / 2) => t i / hermiteScale
  have hf : Function.Injective f := fun i j h =>
    ht.injective ((div_left_inj₀ hermiteScale_pos.ne').mp h)
  have he : {x : ℝ | 0 < x ∧ hermiteMode m x = 0} = range f := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (htroot (hermiteScale * x) (mul_pos hermiteScale_pos hx.1)).mp
        ((hermiteFunction_zero_iff m _).mp hx.2)
      exact ⟨i, (div_eq_iff hermiteScale_pos.ne').mpr (by rw [← hi]; ring)⟩
    · rintro ⟨i, rfl⟩
      have hi : hermiteScale * f i = t i := mul_div_cancel₀ _ hermiteScale_pos.ne'
      exact ⟨div_pos (htpos i) hermiteScale_pos, by
        rw [hermiteMode, hi, hermiteFunction_zero_iff]
        exact (htroot _ (htpos i)).mpr ⟨i, rfl⟩⟩
  rw [he]
  exact ⟨finite_range f, by rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card,
    Fintype.card_fin]⟩

/-- The scaled Hermite mode is nontrivial. -/
private theorem hermiteMode_ne_zero (m : ℕ) : hermiteMode m ≠ 0 := by
  intro h
  have := (hermiteMode_roots m).1
  rw [h] at this
  have he : {x : ℝ | 0 < x ∧ (0 : ℝ → ℝ) x = 0} = Ioi 0 := by ext x; simp
  rw [he] at this
  exact (Set.Ioi_infinite (0 : ℝ)).not_finite this

/-- At fixed inverse radius the potential is continuous in position. -/
private theorem continuous_potential' (r : ℝ) : Continuous (potential r) :=
  continuous_potential.comp (continuous_const.prodMk continuous_id)

/-- The basic solution satisfies the initial conditions and the oscillator equation. -/
private theorem basic_data (odd : Bool) (p : ℝ × ℝ) :
    basic odd p 0 = basicInitValue odd ∧ deriv (basic odd p) 0 = basicInitSlope odd ∧
      ODE.IsSturmLiouvilleSolution (potential p.1) p.2 (basic odd p) :=
  basicSolution_initial_and_isSol (continuous_potential' p.1) odd p.2

/-- Normalized initial data exclude the zero solution. -/
private theorem basic_ne_zero (odd : Bool) (p : ℝ × ℝ) : basic odd p ≠ 0 :=
  basicSolution_ne_zero (continuous_potential' p.1) odd p.2

/-- Every zero of the basic solution is simple. -/
private theorem basic_simple (odd : Bool) (p : ℝ × ℝ) {x : ℝ} (hx : basic odd p x = 0) :
    deriv (basic odd p) x ≠ 0 := fun hy => basic_ne_zero odd p
  (isSturmLiouvilleSolution_eq_zero_of_eq_zero_of_deriv_eq_zero (continuous_potential' p.1)
    (basic_data odd p).2.2 hx hy)

/-- The basic solution and derivative vary continuously with parameters and position. -/
private theorem continuous_basic (odd : Bool) :
    Continuous (Function.uncurry (basic odd)) ∧
      Continuous (Function.uncurry (fun p => deriv (basic odd p))) :=
  continuous_uncurry_parametric_basicSolution (A := ℝ × ℝ) (V := fun p => potential p.1)
    (e := Prod.snd)
    (continuous_potential.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd odd

/-- The scaled interval length tends to infinity. -/
private theorem tendsto_length : Tendsto length atTop atTop :=
  Real.tendsto_sqrt_atTop.const_mul_atTop Real.pi_pos

/-- The inverse radius tends to zero at large scale. -/
private theorem tendsto_inverseRadius : Tendsto inverseRadius atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

/-- The rescaled energies of a fixed mode stay bounded at large scale. -/
private theorem energy_bounded (sine : Bool) (m : ℕ) :
    ∀ᶠ h in atTop, energy sine m h ∈ Icc 0 (1 + (((m / 2 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_length.eventually_gt_atTop 1] with h hh hL
  let E := energy sine m h
  let V := potential (inverseRadius h)
  let U := basic (leftDirichlet m) (parameter sine m h)
  have hU : ODE.IsSturmLiouvilleSolution V E U := (basic_data _ _).2.2
  have hV : Continuous V := continuous_potential' _
  have hUne : U ≠ 0 := basic_ne_zero _ _
  obtain ⟨-, hbc, hz⟩ := rescaled_mode sine m hh
  refine ⟨le_of_mem_separatedSpectrum hV (potential_nonneg _) (by linarith)
    ⟨U, hU, hbc, hUne⟩, ?_⟩
  by_contra! hlt
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, V x ≤ 1 := by
    intro x hx
    exact (potential_le_quadratic _ _).trans (by nlinarith [hx.1, hx.2])
  obtain ⟨z, hmono, hzI, hz0⟩ := isSturmLiouvilleSolution_exists_strictMono_zeros_of_le_on
    hv zero_lt_one (m / 2) hU (by
      convert hlt using 1
      rw [sub_zero, div_one, mul_pow])
  have hfin : {x | x ∈ Ioo 0 (length h) ∧ U x = 0}.Finite :=
    (isSturmLiouvilleSolution_zeros_Icc_finite hV hU hUne 0 (length h)).subset
      (fun x hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  have hm := le_ncard_of_strictMono hmono
    (P := fun x => x ∈ Ioo 0 (length h) ∧ U x = 0)
    (fun j => ⟨⟨(hzI j).1, (hzI j).2.trans hL⟩, hz0 j⟩) hfin
  change {x | x ∈ Ioo 0 (length h) ∧ U x = 0}.ncard = m / 2 at hz
  rw [hz] at hm
  omega

/-- The scaled potential increases weakly on the oscillator interval. -/
private theorem potential_monoOn {h : ℝ} (hh : 0 < h) :
    MonotoneOn (potential (inverseRadius h)) (Icc 0 (length h)) := by
  intro x hx y hy hxy
  rw [scaled_potential hh, scaled_potential hh]
  have hs : 0 < 2 * Real.sqrt h := by positivity
  have hb (t : ℝ) (ht : t ∈ Icc 0 (length h)) : t / (2 * Real.sqrt h) ∈ Icc 0 (π / 2) := by
    refine ⟨div_nonneg ht.1 hs.le, (div_le_iff₀ hs).mpr ?_⟩
    rw [show π / 2 * (2 * Real.sqrt h) = length h by unfold length; ring]
    exact ht.2
  have hx' := hb x hx
  have hy' := hb y hy
  have hsin := Real.strictMonoOn_sin.monotoneOn
    (show x / (2 * Real.sqrt h) ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [hx'.1, Real.pi_pos], hx'.2⟩)
    (show y / (2 * Real.sqrt h) ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [hy'.1, Real.pi_pos], hy'.2⟩)
    (div_le_div_of_nonneg_right hxy hs.le)
  have hxsin := Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 (by linarith [hx'.2, Real.pi_pos])
  gcongr

/-- A nonpositive product with the derivative makes the squared solution nonincreasing. -/
private theorem basic_sq_antitoneOn (odd : Bool) (p : ℝ × ℝ) {S : Set ℝ} (hS : Convex ℝ S)
    (hprod : ∀ x ∈ S, basic odd p x * deriv (basic odd p) x ≤ 0) :
    AntitoneOn (fun x => basic odd p x ^ 2) S := by
  let U := basic odd p
  have hD (x : ℝ) : HasDerivAt (fun x => U x ^ 2) (2 * (U x * deriv U x)) x := by
    have H := (((basic_data odd p).2.2.hasDerivAt x).pow 2)
    exact H.congr_deriv (by ring)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS (f' := fun x => 2 * (U x * deriv U x))
    (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt) ?_
  intro x hx
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hprod x (interior_subset hx))

/-- A nontrivial solution cannot vanish at the start of an interval of decreasing squared
amplitude. -/
private theorem basic_ne_zero_of_sq_antitoneOn (odd : Bool) (p : ℝ × ℝ) {S : Set ℝ}
    (hmono : AntitoneOn (fun x => basic odd p x ^ 2) S) {a b : ℝ} (ha : a ∈ S) (hab : a < b)
    (hsub : Ioo a b ⊆ S) : basic odd p a ≠ 0 := by
  intro h0
  let U := basic odd p
  have hz (x : ℝ) (hx : x ∈ Ioo a b) : U x = 0 := by
    have hs := hmono ha (hsub hx) hx.1.le
    simp only [h0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
    nlinarith
  let t := (a + b) / 2
  have ht : t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have he : U =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using hz x hx
  exact basic_simple odd p (show U t = 0 from hz _ ht) (he.deriv_eq.trans (deriv_const _ _))

/-- On the forbidden tail the basic solution times its derivative is nonpositive. -/
private theorem tail_product {sine : Bool} {m : ℕ} {R B : ℝ} (hR : 0 < R)
    (hPot : B < potential 0 R) (hE : ∀ᶠ h in atTop, energy sine m h ≤ B) :
    ∀ᶠ h in atTop, R < length h ∧
      ∀ x ∈ Icc R (length h),
        basic (leftDirichlet m) (parameter sine m h) x *
          deriv (basic (leftDirichlet m) (parameter sine m h)) x ≤ 0 := by
  have ht : Tendsto (fun h => potential (inverseRadius h) R) atTop (𝓝 (potential 0 R)) :=
    ((continuous_potential.comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
      tendsto_inverseRadius
  filter_upwards [eventually_gt_atTop (0 : ℝ), hE, tendsto_length.eventually_gt_atTop R,
    ht.eventually (eventually_gt_nhds hPot)] with h hh hEh hL hPh
  let p := parameter sine m h
  let U := basic (leftDirichlet m) p
  have hU := (basic_data (leftDirichlet m) p).2.2
  obtain ⟨-, hbc, -⟩ := rescaled_mode sine m hh
  have hb : U (length h) = 0 ∨ deriv U (length h) = 0 := by
    cases sine
    · exact Or.inr hbc.2
    · exact Or.inl hbc.2
  refine ⟨hL, mul_deriv_nonpos_of_nonneg_coefficient
    (fun x _ => hU.hasDerivAt x) (fun x _ => hU.2 x) (fun x hx => ?_) hb⟩
  have hm := (potential_monoOn hh) ⟨hR.le, hL.le⟩ ⟨hR.le.trans hx.1.le, hx.2.le⟩ hx.1.le
  change 0 ≤ potential (inverseRadius h) x - energy sine m h
  exact sub_nonneg.mpr (hEh.trans (hPh.le.trans hm))

/-- Reflection preserves the zero set of the basic solution. -/
private theorem basic_neg_eq_zero_iff (odd : Bool) (p : ℝ × ℝ) (x : ℝ) :
    basic odd p (-x) = 0 ↔ basic odd p x = 0 := by
  have hev (y : ℝ) : potential p.1 (-y) = potential p.1 y := by
    simp only [potential, neg_sq, mul_neg, neg_div, Real.sinc_neg]
  dsimp only [basic]
  rw [(basicSolution_neg_of_even (continuous_potential' p.1) hev odd p.2 x).1, mul_eq_zero]
  cases odd <;> simp [paritySign]

/-- The symmetric zero count doubles the positive count and includes the origin for odd parity. -/
private theorem ncard_basic_symmetric (odd : Bool) (p : ℝ × ℝ) {R : ℝ} (hR : 0 < R) :
    {x | x ∈ Icc (-R) R ∧ basic odd p x = 0}.ncard =
      2 * {x | x ∈ Ioc 0 R ∧ basic odd p x = 0}.ncard + if odd then 1 else 0 := by
  let Z := {x | x ∈ Ioc 0 R ∧ basic odd p x = 0}
  let W := (fun x : ℝ => -x) '' Z
  let C := if odd then ({0} : Set ℝ) else ∅
  have hfin : Z.Finite :=
    (isSturmLiouvilleSolution_zeros_Icc_finite (continuous_potential' p.1)
      (basic_data odd p).2.2 (basic_ne_zero odd p) 0 R).subset fun x hx =>
        ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
  have hfinW : W.Finite := hfin.image _
  have hZpos (x : ℝ) (hx : x ∈ Z) : 0 < x := hx.1.1
  have hWneg (x : ℝ) (hx : x ∈ W) : x < 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact neg_neg_of_pos (hZpos y hy)
  have hCzero (x : ℝ) : x ∈ C ↔ x = 0 ∧ basic odd p 0 = 0 := by
    cases odd <;> simp [C, (basic_data _ p).1, basicInitValue]
  have hCfin : C.Finite := by cases odd <;> simp [C]
  have he : {x | x ∈ Icc (-R) R ∧ basic odd p x = 0} = Z ∪ W ∪ C := by
    ext x; constructor
    · rintro ⟨hx, h0⟩
      rcases lt_trichotomy 0 x with hp | rfl | hn
      · exact Or.inl (Or.inl ⟨⟨hp, hx.2⟩, h0⟩)
      · exact Or.inr ((hCzero 0).mpr ⟨rfl, h0⟩)
      · exact Or.inl (Or.inr ⟨-x, ⟨⟨by linarith, by linarith [hx.1]⟩,
          (basic_neg_eq_zero_iff odd p x).mpr h0⟩, neg_neg x⟩)
    · rintro ((hZ | hW) | hC)
      · exact ⟨⟨by linarith [hZ.1.1], hZ.1.2⟩, hZ.2⟩
      · obtain ⟨y, hy, rfl⟩ := hW
        exact ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩,
          (basic_neg_eq_zero_iff odd p y).mpr hy.2⟩
      · obtain ⟨rfl, h0⟩ := (hCzero x).mp hC
        exact ⟨⟨by linarith, hR.le⟩, h0⟩
  have hdis : Disjoint Z W := Set.disjoint_left.mpr fun x hx hx' =>
    (not_lt_of_ge (hZpos x hx).le) (hWneg x hx')
  have hdis' : Disjoint (Z ∪ W) C := Set.disjoint_left.mpr fun x hx hx' => by
    have h := (hCzero x).mp hx'
    rcases hx with hz | hw
    · exact (hZpos x hz).ne' h.1
    · exact (hWneg x hw).ne h.1
  rw [he, Set.ncard_union_eq hdis' (hfin.union hfinW) hCfin, Set.ncard_union_eq hdis hfin hfinW]
  have hWcard : W.ncard = Z.ncard := Set.ncard_image_of_injective Z neg_injective
  rw [hWcard, two_mul]
  cases odd <;> simp [C, Z]

/-- Simple zeros with nonvanishing endpoints give a locally stable zero count. -/
private theorem stable_basic_ncard (odd : Bool) (p : ℝ × ℝ) {R : ℝ}
    (hU : basic odd p R ≠ 0) :
    ∀ᶠ q in 𝓝 p, {x | x ∈ Icc (-R) R ∧ basic odd q x = 0}.ncard =
      {x | x ∈ Icc (-R) R ∧ basic odd p x = 0}.ncard := by
  have hleft := (basic_neg_eq_zero_iff odd p R).not.mpr hU
  obtain ⟨hY, hY'⟩ := continuous_basic odd
  exact ODE.SturmDeformation.eventually_ncard_eq (Λ := univ) (U := univ)
    isOpen_univ isOpen_univ (subset_univ _) hY.continuousOn hY'.continuousOn
    (fun q _ x _ => (basic_data odd q).2.2.hasDerivAt x)
    (fun q _ x _ => basic_simple odd q) (mem_univ p) hleft hU

/-- The retained zero count identifies the limiting oscillator energy as m+1/2. -/
private theorem energy_eq_hermite_of_count {m : ℕ} {e : ℝ}
    {U : ℝ → ℝ} (hU : ODE.IsSturmLiouvilleSolution (fun x : ℝ => x ^ 2 / 4) e U)
    (hbc : if Even m then deriv U 0 = 0 else U 0 = 0)
    (hFin : {x | 0 < x ∧ U x = 0}.Finite) (hcount : {x | 0 < x ∧ U x = 0}.ncard = m / 2)
    (hlim : Tendsto
      (sturmWronskian (fun _ => 1) U (deriv U) (hermiteMode m) (deriv (hermiteMode m)))
      atTop (𝓝 0)) : e = (m : ℝ) + 1 / 2 := by
  have hcomparison {u v : ℝ → ℝ} {a b : ℝ} (ha : a < b)
      (hu : ODE.IsSturmLiouvilleSolution (fun x : ℝ => x ^ 2 / 4) a u)
      (hv : ODE.IsSturmLiouvilleSolution (fun x : ℝ => x ^ 2 / 4) b v)
      (h0 : u 0 = 0 ∨ (deriv u 0 = 0 ∧ deriv v 0 = 0))
      (hFu : {x | 0 < x ∧ u x = 0}.Finite) (hFv : {x | 0 < x ∧ v x = 0}.Finite)
      (hw : Tendsto (sturmWronskian (fun _ => 1) u (deriv u) v (deriv v)) atTop (𝓝 0)) :
      {x | 0 < x ∧ u x = 0}.ncard < {x | 0 < x ∧ v x = 0}.ncard := by
    let Z := {x | 0 < x ∧ u x = 0}
    let T := {x | 0 < x ∧ v x = 0}
    obtain ⟨B, hB⟩ := (hFu.union hFv).bddAbove
    let L := max B 0 + 1
    have hL : 0 < L := by dsimp [L]; linarith [le_max_right B 0]
    have hbound (x : ℝ) (hx : x ∈ Z ∪ T) : x < L := by
      have := hB hx
      dsimp [L]
      linarith [le_max_left B 0]
    have hz : Z ⊆ Ioo 0 L := fun x hx => ⟨hx.1, hbound x (Or.inl hx)⟩
    refine Nat.lt_of_succ_le (ncard_succ_le_of_interlace hL hz hFu hFv ?_)
    intro s t hs ht hst hNo
    have hs0 : 0 ≤ s := by rcases hs with rfl | hs; exacts [le_rfl, hs.1.le]
    have hEndS : u s = 0 ∨ (deriv u s = 0 ∧ deriv v s = 0) := by
      rcases hs with rfl | hs
      · exact h0
      · exact Or.inl hs.2
    have hu₂ (x : ℝ) : HasDerivAt (fun z => 1 * deriv u z) (-((a - x ^ 2 / 4) * u x)) x := by
      simpa only [one_mul, ← neg_mul, neg_sub] using hu.2 x
    have hv₂ (x : ℝ) : HasDerivAt (fun z => 1 * deriv v z) (-((b - x ^ 2 / 4) * v x)) x := by
      simpa only [one_mul, ← neg_mul, neg_sub] using hv.2 x
    rcases ht with rfl | ht
    · have htail (x : ℝ) (hx : x ∈ Ioi s) : u x ≠ 0 := by
        intro hϕ
        have hxZ : x ∈ Z := ⟨hs0.trans_lt hx, hϕ⟩
        exact hNo x ⟨hx, hbound x (Or.inl hxZ)⟩ hxZ
      obtain ⟨x, hx, hv0⟩ := sturm_comparison_strict_Ioi_of_tendsto_zero
        (p := fun _ => 1) (q₁ := fun x => a - x ^ 2 / 4) (q₂ := fun x => b - x ^ 2 / 4)
        (fun x _ => hu.hasDerivAt x) (fun x _ => hu₂ x) (fun x _ => hv.hasDerivAt x)
        (fun x _ => hv₂ x) zero_le_one (fun _ _ => sub_lt_sub_right ha _) hEndS htail hw
      have hxT : x ∈ T := ⟨hs0.trans_lt hx, hv0⟩
      exact ⟨x, ⟨hx, hbound x (Or.inr hxT)⟩, hxT⟩
    · obtain ⟨x, hx, hv0⟩ := sturm_comparison_strict_of_zero_or_neumann
        (p := fun _ => 1) (q₁ := fun x => a - x ^ 2 / 4) (q₂ := fun x => b - x ^ 2 / 4)
        hst (fun x _ => hu.hasDerivAt x) (fun x _ => hu₂ x) (fun x _ => hv.hasDerivAt x)
        (fun x _ => hv₂ x) zero_le_one zero_le_one (fun _ _ => sub_lt_sub_right ha _)
        hEndS (Or.inl ht.2) (fun x hx hu0 => hNo x hx ⟨hs0.trans_lt hx.1, hu0⟩)
      exact ⟨x, hx, hs0.trans_lt hx.1, hv0⟩
  have hHe := hermiteMode_equation m
  obtain ⟨hHeF, hHeC⟩ := hermiteMode_roots m
  have h0 : U 0 = 0 ∨ (deriv U 0 = 0 ∧ deriv (hermiteMode m) 0 = 0) := by
    by_cases hm : Even m
    · exact Or.inr ⟨by simpa [hm] using hbc, by simpa [hm] using hermiteMode_left m⟩
    · exact Or.inl (by simpa [hm] using hbc)
  have h0' : hermiteMode m 0 = 0 ∨ (deriv (hermiteMode m) 0 = 0 ∧ deriv U 0 = 0) := by
    by_cases hm : Even m
    · exact Or.inr ⟨by simpa [hm] using hermiteMode_left m, by simpa [hm] using hbc⟩
    · exact Or.inl (by simpa [hm] using hermiteMode_left m)
  have hswap : Tendsto (sturmWronskian (fun _ => 1) (hermiteMode m) (deriv (hermiteMode m)) U
      (deriv U)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hlim.neg.congr (fun x => by simp [sturmWronskian]; ring)
  rcases lt_trichotomy e ((m : ℝ) + 1 / 2) with h | h | h
  · have := hcomparison h hU hHe h0 hFin hHeF hlim
    omega
  · exact h
  · have := hcomparison h hHe hU h0' hHeF hFin hswap
    omega

set_option maxHeartbeats 600000 in
/-- The rescaled Mathieu energy converges to the corresponding oscillator level. -/
private theorem tendsto_energy (sine : Bool) (m : ℕ) :
    Tendsto (energy sine m) atTop (𝓝 ((m : ℝ) + 1 / 2)) := by
  let B : ℝ := 1 + (((m / 2 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2
  apply (isCompact_Icc : IsCompact (Icc 0 B)).tendsto_nhds_of_unique_mapClusterPt
    (energy_bounded sine m)
  intro e he hecl
  let E := energy sine m
  let l := atTop ⊓ comap E (𝓝 e)
  have hl : l.NeBot := by
    rw [← Filter.map_neBot_iff E, show map E l = map E atTop ⊓ 𝓝 e from
      Filter.push_pull E _ _, inf_comm]
    exact hecl
  have htE : Tendsto E l (𝓝 e) :=
    (show Tendsto E (comap E (𝓝 e)) (𝓝 e) from Filter.map_comap_le).mono_left inf_le_right
  have hp : Tendsto (parameter sine m) l (𝓝 (0, e)) :=
    (tendsto_inverseRadius.mono_left inf_le_left).prodMk_nhds htE
  let odd := leftDirichlet m
  let U := basic odd (0, e)
  have hUsol := (basic_data odd (0, e)).2.2
  have hUode : ODE.IsSturmLiouvilleSolution (fun x : ℝ => x ^ 2 / 4) e U := by
    have hpot : potential 0 = fun x : ℝ => x ^ 2 / 4 := funext potential_zero
    simpa only [Prod.fst, Prod.snd, hpot, U] using hUsol
  let R : ℝ := 2 * (|B| + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hP : B < potential 0 R := by rw [potential_zero]; dsimp [R]; nlinarith [le_abs_self B]
  have hTail : ∀ᶠ h in l, R < length h ∧ ∀ x ∈ Icc R (length h),
      basic odd (parameter sine m h) x * deriv (basic odd (parameter sine m h)) x ≤ 0 :=
    (tail_product hR hP ((energy_bounded sine m).mono fun _ h => h.2)).filter_mono inf_le_left
  have hUtail (x : ℝ) (hx : R ≤ x) : U x * deriv U x ≤ 0 := by
    have hpt := hp.prodMk_nhds (tendsto_const_nhds (x := x))
    obtain ⟨hY, hY'⟩ := continuous_basic odd
    have ht : Tendsto (fun h => basic odd (parameter sine m h) x *
        deriv (basic odd (parameter sine m h)) x) l (𝓝 (U x * deriv U x)) := by
      simpa only [Function.comp_def, Function.uncurry_def, Pi.mul_def, U] using
        ((hY.mul hY').tendsto ((0, e), x)).comp hpt
    refine le_of_tendsto ht ?_
    filter_upwards [hTail, (tendsto_length.eventually_ge_atTop x).filter_mono
      (show l ≤ atTop from inf_le_left)] with h hh hlen
    exact hh.2 x ⟨hx, hlen⟩
  have hUant : AntitoneOn (fun x => U x ^ 2) (Ici R) :=
    basic_sq_antitoneOn odd (0, e) (convex_Ici R) (fun x hx => hUtail x hx)
  have hUne : ∀ x ∈ Ici R, U x ≠ 0 := fun x hx =>
    basic_ne_zero_of_sq_antitoneOn odd (0, e) hUant hx (b := x + 1) (by linarith)
      (fun z hz => (mem_Ici.mpr (hx.trans hz.1.le)))
  have hStable := hp.eventually (stable_basic_ncard odd (0, e) (hUne R le_rfl))
  have hLocalCount : {x | x ∈ Ioc 0 R ∧ U x = 0}.ncard = m / 2 := by
    have hevent : ∀ᶠ _h in l, {x | x ∈ Ioc 0 R ∧ U x = 0}.ncard = m / 2 := by
      filter_upwards [hStable, hTail, (eventually_gt_atTop (0 : ℝ)).filter_mono
        (show l ≤ atTop from inf_le_left)] with _h hst htail hh
      let p := parameter sine m _h
      let W := basic odd p
      have hwant : AntitoneOn (fun x => W x ^ 2) (Icc R (length _h)) :=
        basic_sq_antitoneOn odd p (convex_Icc R (length _h)) htail.2
      have hwne (x : ℝ) (hx : x ∈ Ico R (length _h)) : W x ≠ 0 :=
        basic_ne_zero_of_sq_antitoneOn odd p hwant ⟨hx.1, hx.2.le⟩ hx.2
          (fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩)
      obtain ⟨-, -, hcard⟩ := rescaled_mode sine m hh
      have hset : {x | x ∈ Ioc 0 R ∧ W x = 0} = {x | x ∈ Ioo 0 (length _h) ∧ W x = 0} := by
        ext x; constructor
        · rintro ⟨hx, h0⟩; exact ⟨⟨hx.1, hx.2.trans_lt htail.1⟩, h0⟩
        · rintro ⟨hx, h0⟩
          exact ⟨⟨hx.1, le_of_not_gt fun h => hwne x ⟨h.le, hx.2⟩ h0⟩, h0⟩
      change {x | x ∈ Icc (-R) R ∧ W x = 0}.ncard = {x | x ∈ Icc (-R) R ∧ U x = 0}.ncard at hst
      rw [ncard_basic_symmetric odd p hR, ncard_basic_symmetric odd (0, e) hR, hset, hcard] at hst
      change _ = 2 * {x | x ∈ Ioc 0 R ∧ U x = 0}.ncard + (if odd then 1 else 0) at hst
      omega
    obtain ⟨-, h⟩ := hevent.exists
    exact h
  have hZset : {x | 0 < x ∧ U x = 0} = {x | x ∈ Ioc 0 R ∧ U x = 0} := by
    ext x; constructor
    · rintro ⟨hx, h0⟩
      exact ⟨⟨hx, le_of_not_gt fun h => hUne x h.le h0⟩, h0⟩
    · rintro ⟨hx, h0⟩; exact ⟨hx.1, h0⟩
  have hFin : {x | 0 < x ∧ U x = 0}.Finite := by
    rw [hZset]
    exact (isSturmLiouvilleSolution_zeros_Icc_finite (continuous_potential' 0) hUsol
      (basic_ne_zero odd (0, e)) 0 R).subset (fun x hx => ⟨Ioc_subset_Icc_self hx.1, hx.2⟩)
  have hUd (x : ℝ) : HasDerivAt (fun x => deriv U x ^ 2)
      (2 * (potential 0 x - e) * (U x * deriv U x)) x := by
    exact ((hUsol.2 x).pow 2).congr_deriv (by ring)
  have hU'ant : AntitoneOn (fun x => deriv U x ^ 2) (Ici R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici R)
      (f' := fun x => 2 * (potential 0 x - e) * (U x * deriv U x))
      (fun x _ => (hUd x).continuousAt.continuousWithinAt) (fun x _ => (hUd x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hP' : 0 ≤ potential 0 x - e := by
      rw [potential_zero] at hP ⊢
      linarith [he.2, (sq_le_sq₀ hR.le (hR.le.trans hx.le)).mpr hx.le]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hP') (hUtail x hx.le)
  have hOb {f : ℝ → ℝ} (hf : AntitoneOn (fun x => f x ^ 2) (Ici R)) :
      f =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    apply IsBigO.of_bound ‖f R‖
    filter_upwards [eventually_ge_atTop R] with x hx
    have hs := hf (mem_Ici.mpr le_rfl) hx hx
    change f x ^ 2 ≤ f R ^ 2 at hs
    simp only [norm_one, mul_one, Real.norm_eq_abs]
    rwa [← sq_abs (f x), ← sq_abs (f R), sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)] at hs
  have hA := ((hOb hU'ant).mul (isBigO_refl (hermiteMode m) atTop)).congr_right (fun x => one_mul _)
  have hB := ((hOb hUant).mul (isBigO_refl (deriv (hermiteMode m)) atTop)).congr_right
    (fun x => one_mul _)
  have hW : Tendsto
      (sturmWronskian (fun _ => 1) U (deriv U) (hermiteMode m) (deriv (hermiteMode m)))
      atTop (𝓝 0) := by
    change Tendsto (fun x => 1 * (deriv U x * hermiteMode m x - U x * deriv (hermiteMode m) x))
      atTop (𝓝 0)
    simpa only [one_mul, sub_zero] using
      ((hA.trans_tendsto (hermiteMode_tendsto_zero m)).sub
        (hB.trans_tendsto (hermiteMode_deriv_tendsto_zero m)))
  have hbc : if Even m then deriv U 0 = 0 else U 0 = 0 := by
    by_cases hm : Even m
    · simp [hm, U, odd, leftDirichlet, (basic_data false (0, e)).2.1, basicInitSlope]
    · simp [hm, U, odd, leftDirichlet, (basic_data true (0, e)).1, basicInitValue]
  exact energy_eq_hermite_of_count hUode hbc hFin (by rw [hZset]; exact hLocalCount) hW

/-- A Hermite zero is a zero of the limiting normalized basic solution. -/
private theorem basic_hermite_zero {m : ℕ} {t : ℝ}
    (hHe : Polynomial.aeval t (Polynomial.hermite m) = (0 : ℝ)) :
    basic (leftDirichlet m) (0, (m : ℝ) + 1 / 2) t = 0 := by
  let odd := leftDirichlet m
  let p : ℝ × ℝ := (0, (m : ℝ) + 1 / 2)
  have hE : ODE.IsSturmLiouvilleSolution (potential (0 : ℝ)) ((m : ℝ) + 1 / 2) (hermiteMode m) := by
    rw [funext potential_zero]
    exact hermiteMode_equation m
  have hbc : if odd then hermiteMode m 0 = 0 else deriv (hermiteMode m) 0 = 0 := by
    by_cases hm : Even m <;> simpa [odd, leftDirichlet, hm] using hermiteMode_left m
  let c : ℝ := if odd then deriv (hermiteMode m) 0 else hermiteMode m 0
  have hUeq : hermiteMode m = fun x => c * basic odd p x :=
    isSturmLiouvilleSolution_eq_mul_basicSolution (continuous_potential' 0) hE hbc
  have hc : c ≠ 0 := by
    intro hcz
    exact hermiteMode_ne_zero m (by rw [hUeq, hcz]; funext x; simp)
  have H := (hermiteMode_zero_iff m t).mpr hHe
  rw [hUeq] at H
  exact (mul_eq_zero.mp H).resolve_left hc

/-- Each limiting positive zero is approached by zeros in the scaled coordinate. -/
private theorem exists_scaled_large_q_zero (sine : Bool) (m : ℕ) {t : ℝ} (ht : 0 < t)
    (hHe : Polynomial.aeval t (Polynomial.hermite m) = (0 : ℝ)) :
    ∃ z : ℝ → ℝ, (∀ᶠ h in atTop, z h ∈ Ioo 0 (length h) ∧
      basic (leftDirichlet m) (parameter sine m h) (z h) = 0) ∧ Tendsto z atTop (𝓝 t) := by
  let odd := leftDirichlet m
  let p : ℝ × ℝ := (0, (m : ℝ) + 1 / 2)
  let U := basic odd p
  let F : ℝ → ℝ → ℝ := fun h => basic odd (parameter sine m h)
  have hP : Tendsto (parameter sine m) atTop (𝓝 p) :=
    tendsto_inverseRadius.prodMk_nhds (tendsto_energy sine m)
  have hF (x : ℝ) : Tendsto (fun h => F h x) atTop (𝓝 (U x)) := by
    have H := ((continuous_basic odd).1.tendsto (p, x)).comp
      (hP.prodMk_nhds (tendsto_const_nhds (x := x)))
    simpa only [Function.comp_def, Function.uncurry_def, F, U] using H
  have hFcont (h : ℝ) : ContinuousOn (F h) (Icc (t - 1) (t + 1)) :=
    (basic_data odd (parameter sine m h)).2.2.continuous.continuousOn
  have htU : U t = 0 := basic_hermite_zero hHe
  have hDeriv : HasDerivAt U (deriv U t) t := (basic_data odd p).2.2.hasDerivAt t
  obtain ⟨z, hz, hzlim⟩ := Filter.exists_tendsto_zero_of_hasDerivAt
    (f := F) (R := 1) (by norm_num) hFcont (fun x _ => hF x) hDeriv htU (basic_simple odd p htU)
  refine ⟨z, ?_, hzlim⟩
  filter_upwards [hz, hzlim.eventually (eventually_gt_nhds ht),
    tendsto_length.eventually_gt_atTop (t + 1)] with h hh hpos hlarge
  exact ⟨⟨hpos, hh.1.2.trans_lt hlarge⟩, hh.2⟩

/-- Rescaled Mathieu angular zeros approach the prescribed Hermite zero at large positive q. -/
private theorem exists_large_q_zero (sine : Bool) (m : ℕ) {t : ℝ} (ht : 0 < t)
    (hHe : Polynomial.aeval t (Polynomial.hermite m) = (0 : ℝ)) :
    ∃ Z : ℝ → ℝ, (∀ᶠ q in atTop, Z q ∈ Ioo 0 (π / 2) ∧ mode sine m q (Z q) = 0) ∧
      Tendsto (fun q => q ^ (1 / 4 : ℝ) * (π - 2 * Z q)) atTop (𝓝 t) := by
  obtain ⟨z, hzI, hzlim⟩ := exists_scaled_large_q_zero sine m ht hHe
  let Z := fun q : ℝ => angle (Real.sqrt q) (z (Real.sqrt q))
  refine ⟨Z, ?_, ?_⟩
  · filter_upwards [Real.tendsto_sqrt_atTop.eventually hzI, eventually_gt_atTop (0 : ℝ)]
      with q hq hq0
    have hpos := Real.sqrt_pos.mpr hq0
    obtain ⟨⟨c, -, hmode⟩, -, -⟩ := rescaled_mode sine m hpos
    refine ⟨(angle_mem_Ioo hpos _).mp hq.1, ?_⟩
    change mode sine m q (angle (Real.sqrt q) (z (Real.sqrt q))) = 0
    have hm := hmode (z (Real.sqrt q))
    rw [Real.sq_sqrt hq0.le] at hm
    rw [hm, hq.2, mul_zero, Complex.ofReal_zero]
  · refine (hzlim.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have hQ : Real.sqrt (Real.sqrt q) = q ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le]
      norm_num
    change z (Real.sqrt q) = q ^ (1 / 4 : ℝ) * (π - 2 * angle (Real.sqrt q) (z (Real.sqrt q)))
    rw [angle, ← hQ]
    have hs : Real.sqrt (Real.sqrt q) ≠ 0 := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)).ne'
    field_simp [hs]
    ring

/-- The positive Hermite zeros are limits of the rescaled zeros of the paired cosine and sine
Mathieu modes (DLMF §28.9). -/
public theorem zeros_large_q_of_hermite (m : ℕ) {t : ℝ} (ht : 0 < t)
    (hHe : Polynomial.aeval t (Polynomial.hermite m) = 0) :
    (∃ Z : ℝ → ℝ, (∀ᶠ q in atTop, Z q ∈ Ioo 0 (π / 2) ∧ mathieuCe m (Z q) q = 0) ∧
      Tendsto (fun q => q ^ (1 / 4 : ℝ) * (π - 2 * Z q)) atTop (𝓝 t)) ∧
    (∃ Z : ℝ → ℝ, (∀ᶠ q in atTop, Z q ∈ Ioo 0 (π / 2) ∧ mathieuSe (m + 1) (Z q) q = 0) ∧
      Tendsto (fun q => q ^ (1 / 4 : ℝ) * (π - 2 * Z q)) atTop (𝓝 t)) := by
  refine ⟨?_, ?_⟩
  · simpa only [mode, Bool.false_eq_true, ite_false] using exists_large_q_zero false m ht hHe
  · simpa only [mode, ite_true] using exists_large_q_zero true m ht hHe

end DLMF.Mathieu.OscillatorLimit
