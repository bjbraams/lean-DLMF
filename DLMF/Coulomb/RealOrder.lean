/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Coulomb.Basic.RealOrder
import DLMF.Coulomb.Irregular
import DLMF.Coulomb.RhoEtaProperties
import DLMF.Coulomb.KummerRepresentation
import DLMF.Confluent.Recurrence.TricomiDerivatives
import DLMF.Confluent.Recurrence.Contiguous
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Coulomb.HankelAsymptotics
import DLMF.Hypergeometric.Basic.Pochhammer
import DLMF.Confluent.BasicProperties.Wronskians
import DLMF.Confluent.BasicProperties.Conjugation

/-!
# Real-angular-momentum Coulomb waves: equation, natural order and asymptotics

Temme, *Special Functions* (1996), Chapter 7, equation (7.19), pages 178–179, for the Coulomb
waves `DLMF.Coulomb.RealOrder.coulombF`, `coulombG` of real angular momentum `ℓ ≥ 0`. The
oscillatory asymptotics have additive errors, so the zeros of sine and cosine need no excluded
subsequences.

## Main results

* `coulombF_of_normalized_complex_wave`: for `ρ > 0` the regular wave equals the complex
  expression `C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)`, which is therefore real.
* `coulombG_eq_tricomi_combination`: `G_ℓ = i F_ℓ + coulombIncoming ℓ η ρ` for `ρ > 0`.
* `coulombIncoming_natCast`, `coulombG_natCast`: at natural `ℓ` and `ρ > 0` the incoming
  solution is `H^-_ℓ(η, ρ)` and `G_ℓ` is the irregular Coulomb function of DLMF 33.2.11.
* `analyticOnNhd_coulombF_coulombG`, `coulombF_coulombG_ode`: analyticity on `ρ > 0` and the
  Coulomb equation `w'' + (1 - 2η/ρ - ℓ(ℓ+1)/ρ²) w = 0`.
* `isBigO_coulombF_sub_sin`, `isBigO_coulombG_sub_cos`: `F_ℓ = sin θ_ℓ + O(1/ρ)` and
  `G_ℓ = cos θ_ℓ + O(1/ρ)` as `ρ → ∞`.
-/

public noncomputable section

open Complex Filter Set Asymptotics
open scoped Real Topology ComplexConjugate

namespace DLMF.Coulomb.RealOrder

/-- The second derivative of the real part of a holomorphic function along the real axis. -/
theorem iteratedDeriv_two_re_ofReal {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : DifferentiableOn ℂ g S) {ρ : ℝ} (hρ : (ρ : ℂ) ∈ S) :
    iteratedDeriv 2 (fun x : ℝ => (g x).re) ρ = (deriv (deriv g) ρ).re := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hS' : ∀ᶠ x : ℝ in 𝓝 ρ, (x : ℂ) ∈ S :=
    continuous_ofReal.continuousAt.preimage_mem_nhds (hS.mem_nhds hρ)
  have h1 : deriv (fun x : ℝ => (g x).re) =ᶠ[𝓝 ρ] fun x => (deriv g x).re := by
    filter_upwards [hS'] with x hx
    exact (DLMF.Confluent.hasDerivAt_re_comp
      ((hg.differentiableAt (hS.mem_nhds hx)).hasDerivAt.comp_ofReal)).deriv
  rw [h1.deriv_eq]
  have hd : DifferentiableOn ℂ (deriv g) S := hg.deriv hS
  exact (DLMF.Confluent.hasDerivAt_re_comp
    ((hd.differentiableAt (hS.mem_nhds hρ)).hasDerivAt.comp_ofReal)).deriv

/-- The real part of a holomorphic function is real analytic along the real axis. -/
theorem analyticAt_re_ofReal {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : DifferentiableOn ℂ g S) {ρ : ℝ} (hρ : (ρ : ℂ) ∈ S) :
    AnalyticAt ℝ (fun x : ℝ => (g x).re) ρ := by
  have hA : AnalyticAt ℂ g ρ := hg.analyticAt (hS.mem_nhds hρ)
  have h := (hA.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt ρ)
  exact (reCLM.analyticAt _).comp h


/-- For `0 < re z`, the points `2z` and `2iz` lie in the slit plane. -/
theorem two_mul_mem_slitPlane_and {z : ℂ} (hz : 0 < z.re) :
    2 * z ∈ slitPlane ∧ 2 * I * z ∈ slitPlane := by
  constructor
  · exact mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
  · refine mem_slitPlane_iff.2 (Or.inr ?_)
    simp; linarith

/-- The incoming-type Coulomb wave `K e^{-iz} (2z)^{ℓ+1} U(ℓ+1-iη, 2ℓ+2, 2iz)` solves the Coulomb
equation on the right half-plane, for all complex `K`, `ℓ`, `η`. -/
theorem incomingWave_ode (K ℓ η : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (deriv (fun w : ℂ => K * exp (-I * w) * (2 * w) ^ (ℓ + 1) *
        DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * w))) z +
      (1 - 2 * η / z - ℓ * (ℓ + 1) / z ^ 2) * (K * exp (-I * z) * (2 * z) ^ (ℓ + 1) *
        DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * z)) = 0 := by
  set a : ℂ := ℓ + 1 - I * η with ha
  set b : ℂ := 2 * ℓ + 2 with hb
  set s : ℂ := ℓ + 1 with hs
  have hE : ∀ w : ℂ, HasDerivAt (fun w : ℂ => exp (-I * w)) (-I * exp (-I * w)) w := fun w => by
    have := ((hasDerivAt_id w).const_mul (-I)).cexp
    exact this.congr_deriv (by simp only [mul_one, id]; ring)
  have hP : ∀ {w : ℂ} (c : ℂ), 0 < w.re →
      HasDerivAt (fun w : ℂ => (2 * w) ^ c) (c * (2 * w) ^ (c - 1) * 2) w := fun c hw => by
    have := ((hasDerivAt_id _).const_mul 2).cpow_const (c := c) (two_mul_mem_slitPlane_and hw).1
    exact this.congr_deriv (by simp)
  have hU : ∀ {w : ℂ} (a b : ℂ), 0 < w.re → HasDerivAt
      (fun w : ℂ => DLMF.Confluent.kummerU a b (2 * I * w))
      (-a * DLMF.Confluent.kummerU (a + 1) (b + 1) (2 * I * w) * (2 * I)) w := fun a b hw => by
    have := (DLMF.Confluent.hasDerivAt_kummerU a b (two_mul_mem_slitPlane_and hw).2).comp _
      ((hasDerivAt_id _).const_mul (2 * I))
    exact this.congr_deriv (by simp)
  have hev : deriv (fun w : ℂ => K * exp (-I * w) * (2 * w) ^ s *
      DLMF.Confluent.kummerU a b (2 * I * w)) =ᶠ[𝓝 z] fun w =>
      K * (-I * exp (-I * w)) * (2 * w) ^ s * DLMF.Confluent.kummerU a b (2 * I * w) +
        K * exp (-I * w) * (s * (2 * w) ^ (s - 1) * 2) * DLMF.Confluent.kummerU a b (2 * I * w) +
        K * exp (-I * w) * (2 * w) ^ s *
          (-a * DLMF.Confluent.kummerU (a + 1) (b + 1) (2 * I * w) * (2 * I)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show z ∈ {w : ℂ | 0 < w.re} from hz)] with w hw
    exact (((((hE w).const_mul K).mul (hP s hw)).mul (hU a b hw)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)).deriv
  rw [hev.deriv_eq]
  have h1 := ((((hE z).const_mul (-I)).const_mul K).mul (hP s hz)).mul (hU a b hz)
  have h2 := (((hE z).const_mul K).mul (((hP (s - 1) hz).const_mul s).mul_const 2)).mul
    (hU a b hz)
  have h3 := (((hE z).const_mul K).mul (hP s hz)).mul
    (((hU (a + 1) (b + 1) hz).const_mul (-a)).mul_const (2 * I))
  have h' : HasDerivAt (fun w : ℂ =>
      K * (-I * exp (-I * w)) * (2 * w) ^ s * DLMF.Confluent.kummerU a b (2 * I * w) +
        K * exp (-I * w) * (s * (2 * w) ^ (s - 1) * 2) * DLMF.Confluent.kummerU a b (2 * I * w) +
        K * exp (-I * w) * (2 * w) ^ s *
          (-a * DLMF.Confluent.kummerU (a + 1) (b + 1) (2 * I * w) * (2 * I))) _ z :=
    (h1.add h2).add h3
  rw [h'.deriv]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h2z0 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
  have hc := DLMF.Confluent.kummerU_ode_contiguous a b (2 * I * z)
    (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hz0)
  simp only [Pi.mul_apply, cpow_sub _ _ h2z0, cpow_one]
  rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]
  generalize DLMF.Confluent.kummerU a b (2 * I * z) = U0 at hc ⊢
  generalize DLMF.Confluent.kummerU (a + 1) (b + 1) (2 * I * z) = U1 at hc ⊢
  generalize DLMF.Confluent.kummerU (a + 2) (b + 2) (2 * I * z) = U2 at hc ⊢
  generalize exp (-I * z) = E
  generalize (2 * z) ^ s = P
  linear_combination (norm := skip) (K * 2 * I * a * E * P / z) * hc
  rw [ha, hb, hs]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf


/-- The incoming-type Coulomb wave is holomorphic on the right half-plane. -/
theorem differentiableOn_incomingWave (K ℓ η : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => K * exp (-I * w) * (2 * w) ^ (ℓ + 1) *
      DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * w)) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hm := two_mul_mem_slitPlane_and hw
  have hU := ((DLMF.Confluent.hasDerivAt_kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) hm.2).comp w
    ((hasDerivAt_id w).const_mul (2 * I))).differentiableAt
  have hP := ((hasDerivAt_id w).const_mul (2 : ℂ)).differentiableAt.cpow_const
    (c := ℓ + 1) (by simpa using hm.1)
  exact ((((differentiableAt_const K).mul ((differentiableAt_id.const_mul (-I)).cexp)).mul
    hP).mul hU).differentiableWithinAt

/-- Away from the poles `2ℓ + 2 ∈ -ℕ`, the complex-order regular wave is holomorphic on the slit
plane. -/
theorem differentiableOn_coulombWaveComplex (ℓ η : ℂ) (hℓ : ∀ k : ℕ, 2 * ℓ + 2 ≠ -k) :
    DifferentiableOn ℂ (DLMF.Coulomb.coulombWaveComplex ℓ η) slitPlane := by
  intro w hw
  have hM :=
    (DLMF.Confluent.hasDerivAt_kummerM_two_I_mul (α := ℓ + 1 - I * η) hℓ w).differentiableAt
  have hP := differentiableAt_id.cpow_const (c := ℓ + 1) hw
  exact ((hP.mul ((differentiableAt_id.const_mul (-I)).cexp)).mul hM).differentiableWithinAt


/-- For `ℓ ≥ 0`, `2ℓ + 2` is not a nonpositive integer. -/
theorem two_mul_add_two_ne_neg_nat {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∀ k : ℕ, 2 * (ℓ : ℂ) + 2 ≠ -k :=
  fun k h => by
    have := congrArg re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The real-order irregular wave is the real part of the incoming-type wave. -/
theorem coulombG_eq_re_incomingWave (ℓ η : ℝ) :
    coulombG ℓ η = fun x : ℝ =>
      ((I * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η)) * exp (-I * x) *
        (2 * (x : ℂ)) ^ ((ℓ : ℂ) + 1) *
        DLMF.Confluent.kummerU (ℓ + 1 - I * η) (2 * ℓ + 2) (2 * I * x)).re := by
  funext x
  rw [coulombG_def, coulombIncoming_def, show (π : ℂ) * η / 2 + I * ℓ * π - I * coulombSigma ℓ η -
    I * x = (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η) + -I * x by ring, exp_add]
  ring_nf

/-- For `ℓ ≥ 0`, `ρ > 0` and real `η` the complex-order regular wave is real. -/
theorem conj_coulombWaveComplex {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) (hρ : 0 < ρ) :
    conj (DLMF.Coulomb.coulombWaveComplex ℓ η ρ) = DLMF.Coulomb.coulombWaveComplex ℓ η ρ := by
  have hP : (ρ : ℂ) ^ ((ℓ : ℂ) + 1) = ((ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow hρ.le]; push_cast; ring_nf
  have hK := DLMF.Confluent.kummerM_kummer_transform (a := (ℓ : ℂ) + 1 - I * η)
    (z := 2 * I * ρ) (two_mul_add_two_ne_neg_nat hℓ)
  rw [show 2 * (ℓ : ℂ) + 2 - (ℓ + 1 - I * η) = ℓ + 1 + I * η by ring] at hK
  conv_rhs => rw [DLMF.Coulomb.coulombWaveComplex_def, hK]
  rw [DLMF.Coulomb.coulombWaveComplex_def, hP, map_mul, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, DLMF.Confluent.conj_kummerM]
  simp only [map_mul, map_neg, map_add, map_sub, map_one, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]
  have he : exp (-I * ρ) * exp (2 * I * ρ) = exp (- -I * ρ) := by
    rw [← Complex.exp_add]; ring_nf
  rw [show (ℓ : ℂ) + 1 - -I * η = ℓ + 1 + I * η by ring,
    show 2 * -I * (ρ : ℂ) = -(2 * I * ρ) by ring, ← he]
  ring

/-- For `ℓ ≥ 0` and `ρ > 0` the regular wave `F_ℓ(η, ρ)` equals the complex expression
`C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ)` of Temme (7.19), p. 179; in particular that
expression is real. -/
theorem coulombF_of_normalized_complex_wave {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (η : ℝ) (hρ : 0 < ρ) :
    (coulombF ℓ η ρ : ℂ) =
      coulombNormalization ℓ η * DLMF.Coulomb.coulombWaveComplex ℓ η ρ := by
  have h := conj_coulombWaveComplex hℓ η hρ
  rw [coulombF]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    have him : (DLMF.Coulomb.coulombWaveComplex ℓ η ρ).im = 0 := by
      have := congrArg Complex.im h
      rw [Complex.conj_im] at this
      linarith
    rw [him, mul_zero]

/-- For real `x`, `conj (e^{ix}) = (e^{ix})⁻¹`. -/
theorem conj_exp_ofReal_mul_I (x : ℝ) : conj (exp (x * I)) = (exp (x * I))⁻¹ := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_neg]; ring_nf

/-- The connection formula behind Temme (7.19): for `ℓ ≥ 0` and `ρ > 0`,
`C_ℓ(η) ρ^{ℓ+1} e^{-iρ} M(ℓ+1-iη, 2ℓ+2, 2iρ) = (conj H - H)/(2i)` with `H` the incoming wave
`coulombIncoming ℓ η ρ` (DLMF 13.2.41 at `z = 2iρ`). -/
theorem coulombNormalization_mul_coulombWaveComplex {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) (hρ : 0 < ρ) :
    (coulombNormalization ℓ η : ℂ) * DLMF.Coulomb.coulombWaveComplex ℓ η ρ =
      (conj (coulombIncoming ℓ η ρ) - coulombIncoming ℓ η ρ) / (2 * I) := by
  set a : ℂ := (ℓ : ℂ) + 1 - I * η with ha
  have hb : ∀ k : ℕ, 2 * (ℓ : ℂ) + 2 ≠ -k := fun k h => by
    have := congrArg re h
    simp at this
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hs := DLMF.Confluent.two_I_mul_mem_slitPlane hρ
  have hconn := DLMF.Confluent.kummerM_eq_kummerU_connection a (2 * ℓ + 2) hs
    false (by simp [DLMF.Confluent.arg_two_I_mul hρ, Real.pi_pos]) hb
  simp only [Bool.false_eq_true, ↓reduceIte] at hconn
  rw [show 2 * (ℓ : ℂ) + 2 - a = ℓ + 1 + I * η by rw [ha]; ring,
    show exp ((-1 : ℂ) * π * I) * (2 * I * ρ) = -2 * I * ρ by
      rw [show (-1 : ℂ) * π * I = -(π * I) by ring, exp_neg, exp_pi_mul_I]; ring] at hconn
  set r : ℂ := (Real.exp (π * η / 2) : ℂ) with hr
  set ε : ℂ := exp (I * ℓ * π) with hε
  have hεne : ε ≠ 0 := exp_ne_zero _
  have hrne : r ≠ 0 := by rw [hr]; exact_mod_cast (Real.exp_pos _).ne'
  have hr2 : r ^ 2 = exp ((π * η : ℝ) : ℂ) := by
    rw [hr, ← ofReal_pow, ← Real.exp_nat_mul, ofReal_exp]; push_cast; ring_nf
  have he1 : exp (-(-1) * a * π * I) = -ε * r ^ 2 := by
    rw [hr2, hε, show -exp (I * ℓ * π) = exp (I * ℓ * π) * exp (π * I) by
      rw [exp_pi_mul_I]; ring, ← exp_add, ← exp_add]
    congr 1
    rw [ha]; push_cast; linear_combination (-(π * η) : ℂ) * I_sq
  have he2 : exp ((-1) * ((ℓ : ℂ) + 1 + I * η) * π * I) = -ε⁻¹ * r ^ 2 := by
    rw [hr2, hε, ← exp_neg, show -exp (-(I * ℓ * π)) = exp (-(I * ℓ * π)) * exp (-(π * I)) by
      rw [exp_neg (π * I), exp_pi_mul_I]; ring, ← exp_add, ← exp_add]
    congr 1
    push_cast; linear_combination (-(π * η) : ℂ) * I_sq
  set g := Gamma ((ℓ : ℂ) + 1 + I * η) with hg
  have hgc : Gamma a = conj g := by
    rw [hg, ← Gamma_conj]; congr 1; simp [ha]; ring
  have hgb : Gamma (2 * (ℓ : ℂ) + 2) = (Real.Gamma (2 * ℓ + 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; ring_nf
  rw [hgc, hgb] at hconn
  set E : ℂ := exp (coulombSigma ℓ η * I) with hE
  set u : ℂ := exp (ρ * I) with hu
  have hgN : g = (‖g‖ : ℂ) * E := (norm_mul_exp_arg_mul_I g).symm
  have hgne : g ≠ 0 := Gamma_ne_zero fun k h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hN : (‖g‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hgne
  have hgcN : conj g = (‖g‖ : ℂ) * E⁻¹ := by
    conv_lhs => rw [hgN]
    rw [map_mul, conj_ofReal, hE, conj_exp_ofReal_mul_I]
  have hP1 : (2 * (ρ : ℂ)) ^ ((ℓ : ℂ) + 1) =
      2 * (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * ((ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
    rw [show 2 * (ρ : ℂ) = ((2 * ρ : ℝ) : ℂ) by push_cast; ring,
      show (ℓ : ℂ) + 1 = ((ℓ + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
      Real.mul_rpow (by norm_num) hρ.le, Real.rpow_add_one two_ne_zero]
    push_cast; ring
  have hP2 : (ρ : ℂ) ^ ((ℓ : ℂ) + 1) = ((ρ ^ (ℓ + 1) : ℝ) : ℂ) := by
    rw [show (ℓ : ℂ) + 1 = ((ℓ + 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hρ.le]
  have hexp : exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η - I * ρ) =
      r * ε * E⁻¹ * u⁻¹ := by
    rw [hr, hε, hE, hu, ← exp_neg, ← exp_neg, ofReal_exp, ← exp_add, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  have hInc : coulombIncoming ℓ η ρ = I * (r * ε * E⁻¹ * u⁻¹) *
      (2 * (((2 : ℝ) ^ ℓ : ℝ) : ℂ) * ((ρ ^ (ℓ + 1) : ℝ) : ℂ)) *
        DLMF.Confluent.kummerU a (2 * ℓ + 2) (2 * I * ρ) := by
    rw [coulombIncoming_def, hexp, hP1]
  have hεc : conj ε = ε⁻¹ := by
    rw [hε, show I * (ℓ : ℂ) * π = ((ℓ * π : ℝ) : ℂ) * I by push_cast; ring,
      conj_exp_ofReal_mul_I]
  have huc : conj u = u⁻¹ := conj_exp_ofReal_mul_I ρ
  have hEc : conj E = E⁻¹ := conj_exp_ofReal_mul_I _
  have hUc : conj (DLMF.Confluent.kummerU a (2 * ℓ + 2) (2 * I * ρ)) =
      DLMF.Confluent.kummerU ((ℓ : ℂ) + 1 + I * η) (2 * ℓ + 2) (-2 * I * ρ) := by
    rw [DLMF.Confluent.conj_kummerU _ _ hs]
    congr 1 <;> simp [ha, map_ofNat]
  have hΓ : (Real.Gamma (2 * ℓ + 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_eq_iff hΓ] at hconn
  rw [hInc, DLMF.Coulomb.coulombWaveComplex_def, hP2, hconn, he1, he2, hgcN,
    coulombNormalization_def]
  have hrc : conj r = r := by rw [hr, conj_ofReal]
  simp only [map_mul, map_inv₀, conj_I, conj_ofReal, hεc, huc, hEc, hUc, map_ofNat, hrc]
  have h1 : (Real.exp (-π * η / 2) : ℂ) = r⁻¹ := by
    rw [hr, ← ofReal_inv, ← Real.exp_neg]; ring_nf
  have hu1 : exp (-I * ρ) = u⁻¹ := by rw [hu, ← exp_neg]; ring_nf
  have hu2 : exp (2 * I * ρ) = u ^ 2 := by rw [hu, ← exp_nat_mul]; ring_nf
  simp only [ofReal_mul, ofReal_div]
  rw [h1, hu1, hu2, ← hg]
  generalize (‖g‖ : ℂ) = N at hgN hN ⊢
  rw [hgN]
  generalize (Real.Gamma (2 * ℓ + 2) : ℂ) = Γ at hΓ ⊢
  have hEne : E ≠ 0 := exp_ne_zero _
  have hune : u ≠ 0 := exp_ne_zero _
  field_simp
  ring

/-- For `ρ > 0`, `log(2iρ) = ln(2ρ) + iπ/2`. -/
theorem log_ofReal_mul_two_I {ρ : ℝ} (hρ : 0 < ρ) :
    log ((ρ : ℂ) * (2 * I)) = Real.log (2 * ρ) + π / 2 * I := by
  have he : (ρ : ℂ) * (2 * I) = ((2 * ρ : ℝ) : ℂ) * I := by push_cast; ring
  apply Complex.ext
  · rw [log_re, he, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    simp
  · rw [log_im, he, arg_real_mul _ (by positivity), arg_I]
    simp

/-- The phase-normalized incoming wave is the normalized Tricomi function:
`e^{iθ_ℓ} coulombIncoming ℓ η ρ = (2iρ)^{ℓ+1-iη} U(ℓ+1-iη, 2ℓ+2, 2iρ)` for `ρ > 0`. -/
theorem exp_mul_coulombIncoming (ℓ η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    exp (I * coulombTheta ℓ η ρ) * coulombIncoming ℓ η ρ =
      ((ρ : ℂ) * (2 * I)) ^ ((ℓ : ℂ) + 1 - I * η) *
        DLMF.Confluent.kummerU ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2) ((ρ : ℂ) * (2 * I)) := by
  have h0 : (ρ : ℂ) * (2 * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hρ.ne') DLMF.Confluent.two_I_ne_zero
  have h2 : (2 * (ρ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hρ.ne')
  have hl : log (2 * (ρ : ℂ)) = Real.log (2 * ρ) := by
    rw [show (2 * (ρ : ℂ)) = ((2 * ρ : ℝ) : ℂ) by push_cast; ring, ofReal_log (by positivity)]
  rw [coulombIncoming_def, cpow_def_of_ne_zero h0, cpow_def_of_ne_zero h2,
    log_ofReal_mul_two_I hρ, hl, show (2 * I * (ρ : ℂ)) = (ρ : ℂ) * (2 * I) by ring,
    coulombTheta_def]
  have he : exp (I * ((ρ - η * Real.log (2 * ρ) - ℓ * π / 2 + coulombSigma ℓ η : ℝ) : ℂ)) *
      (exp (π / 2 * I) * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η - I * ρ) *
        exp (Real.log (2 * ρ) * ((ℓ : ℂ) + 1))) =
      exp ((Real.log (2 * ρ) + π / 2 * I) * ((ℓ : ℂ) + 1 - I * η)) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    linear_combination (π * η / 2 : ℂ) * I_sq
  rw [exp_pi_div_two_mul_I] at he
  rw [← he]
  ring

/-- The incoming wave is `e^{-iθ_ℓ(η, ρ)} + O(1/ρ)` as `ρ → ∞` (DLMF 33.11.1 at real order). -/
theorem isBigO_coulombIncoming_sub_exp (ℓ η : ℝ) :
    (fun ρ : ℝ => coulombIncoming ℓ η ρ - exp (-I * coulombTheta ℓ η ρ)) =O[atTop]
      (fun ρ : ℝ => ρ⁻¹) := by
  have h := DLMF.Confluent.hasAsymptoticExpansion_ray_cpow_mul_kummerU
    ((ℓ : ℂ) + 1 - I * η) (2 * ℓ + 2)
    (c := 2 * I) DLMF.Confluent.two_I_ne_zero (δ := 1 / 2) (α := -(π / 4)) (by norm_num)
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos]) ?_
  · have h1 := h.isBigO 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, inv_one, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, one_smul, pow_one, DLMF.Hypergeometric.pochhammer_zero]
      at h1
    have hE : (fun ρ : ℝ => exp (-I * coulombTheta ℓ η ρ)) =O[atTop] (fun _ : ℝ => (1 : ℂ)) :=
      isBigO_of_le _ fun ρ => by
        rw [norm_one, show -I * (coulombTheta ℓ η ρ : ℂ) = ((-coulombTheta ℓ η ρ : ℝ) : ℂ) * I by
          push_cast; ring, norm_exp_ofReal_mul_I]
    have h2 := hE.mul h1
    simp only [one_mul] at h2
    refine isBigO_ofReal_right.1 ((h2.congr' ?_ (Eventually.of_forall fun ρ => ?_)))
    · filter_upwards [eventually_gt_atTop 0] with ρ hρ
      rw [mul_sub, ← exp_mul_coulombIncoming ℓ η hρ, ← mul_assoc, ← exp_add,
        show -I * (coulombTheta ℓ η ρ : ℂ) + I * coulombTheta ℓ η ρ = 0 by ring, exp_zero,
        one_mul, mul_one]
    · push_cast
      rfl
  · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hn : ‖(2 * I : ℂ)‖ = 2 := by simp
    rw [hn]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, add_re, add_im,
      re_ofNat, im_ofNat]
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt] <;> norm_num
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- For `ℓ ≥ 0` and `ρ > 0`, `F_ℓ(η, ρ) = -Im (coulombIncoming ℓ η ρ)`. -/
theorem coulombF_eq_neg_im_coulombIncoming {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) (hρ : 0 < ρ) :
    coulombF ℓ η ρ = -(coulombIncoming ℓ η ρ).im := by
  have h : (coulombF ℓ η ρ : ℂ) = -((coulombIncoming ℓ η ρ).im : ℂ) := by
    rw [coulombF_of_normalized_complex_wave hℓ η hρ,
      coulombNormalization_mul_coulombWaveComplex hℓ η hρ, ← neg_sub, Complex.sub_conj]
    field_simp
    push_cast
    ring
  exact_mod_cast h

/-- For `ℓ ≥ 0` and `ρ > 0` the irregular wave is the Tricomi combination
`G_ℓ(η, ρ) = i F_ℓ(η, ρ) + i e^{πη/2 + iℓπ - iσ_ℓ - iρ} (2ρ)^{ℓ+1} U(ℓ+1-iη, 2ℓ+2, 2iρ)`
of Temme (7.19), p. 179. -/
theorem coulombG_eq_tricomi_combination {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (η : ℝ) (hρ : 0 < ρ) :
    (coulombG ℓ η ρ : ℂ) = I * (coulombF ℓ η ρ : ℂ) + coulombIncoming ℓ η ρ := by
  rw [coulombG_def, coulombF_eq_neg_im_coulombIncoming hℓ η hρ]
  apply Complex.ext <;> simp

/-- At natural `ℓ = n` and `ρ > 0` the incoming solution is the incoming Coulomb function
`H^-_n(η, ρ)` of DLMF 33.2.8. -/
theorem coulombIncoming_natCast (n : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombIncoming n η ρ = DLMF.Confluent.coulombHMinus n η ρ := by
  rw [DLMF.Confluent.coulombHMinus_eq n η hρ, coulombIncoming, coulombSigma_natCast,
    DLMF.Confluent.coulombAPlus, ofReal_natCast,
    show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, cpow_natCast]
  have he : exp (π * η / 2 + I * n * π - I * DLMF.Confluent.coulombSigma n η - I * ρ) =
      exp (-(DLMF.Confluent.coulombSigma n η * I)) * exp ((π * η / 2 : ℝ) : ℂ) *
        exp (I * π) ^ n * exp (-I * ρ) := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, ← exp_conj, conj_ofReal, conj_I,
    ← ofReal_exp]
  rw [show I * π = π * I by ring, exp_pi_mul_I, mul_pow,
    show ((DLMF.Confluent.coulombSigma n η : ℝ) : ℂ) * -I =
      -((DLMF.Confluent.coulombSigma n η : ℝ) * I) from mul_neg _ _]
  ring

/-- At natural `ℓ = n` and `ρ > 0` the real-order irregular wave is the irregular Coulomb
function `G_n(η, ρ)` of DLMF 33.2.11: `Re H^-_n = Re H^+_n` since `H^-_n = conj H^+_n`. -/
theorem coulombG_natCast (n : ℕ) (η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    coulombG n η ρ = DLMF.Confluent.coulombG n η ρ := by
  rw [coulombG, coulombIncoming_natCast n η hρ, DLMF.Confluent.coulombHMinus_eq_conj n η hρ,
    DLMF.Confluent.coulombG, conj_re]

/-- For `ℓ ≥ 0` both real-order waves are real analytic in `ρ` on `ρ > 0`
(Temme (7.19), p. 179). -/
theorem analyticOnNhd_coulombF_coulombG {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    AnalyticOnNhd ℝ (coulombF ℓ η) (Ioi 0) ∧
      AnalyticOnNhd ℝ (coulombG ℓ η) (Ioi 0) := by
  constructor
  · intro ρ hρ
    exact analyticAt_re_ofReal (g := fun z => (coulombNormalization ℓ η : ℂ) *
      DLMF.Coulomb.coulombWaveComplex ℓ η z) isOpen_slitPlane
      ((differentiableOn_coulombWaveComplex _ _ (two_mul_add_two_ne_neg_nat hℓ)).const_mul _)
      (ofReal_mem_slitPlane.2 hρ)
  · intro ρ hρ
    rw [coulombG_eq_re_incomingWave]
    exact analyticAt_re_ofReal (isOpen_lt continuous_const continuous_re)
      (differentiableOn_incomingWave _ _ _) (by simpa using hρ)

/-- For `ℓ ≥ 0` and `ρ > 0` both real-order waves solve the Coulomb equation
`w'' + (1 - 2η/ρ - ℓ(ℓ+1)/ρ²) w = 0` (Temme (7.19), p. 178). -/
theorem coulombF_coulombG_ode {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) (hρ : 0 < ρ) :
    (iteratedDeriv 2 (coulombF ℓ η) ρ +
      (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) * coulombF ℓ η ρ = 0) ∧
    (iteratedDeriv 2 (coulombG ℓ η) ρ +
      (1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2) * coulombG ℓ η ρ = 0) := by
  set q : ℝ := 1 - 2 * η / ρ - ℓ * (ℓ + 1) / ρ ^ 2 with hq
  have hqc : ((q : ℝ) : ℂ) = 1 - 2 * η / ρ - ℓ * (ℓ + 1) / (ρ : ℂ) ^ 2 := by
    rw [hq]; push_cast; ring
  constructor
  · have h := iteratedDeriv_two_re_ofReal (g := fun z => (coulombNormalization ℓ η : ℂ) *
      DLMF.Coulomb.coulombWaveComplex ℓ η z) isOpen_slitPlane
      ((differentiableOn_coulombWaveComplex _ _ (two_mul_add_two_ne_neg_nat hℓ)).const_mul _)
      (ofReal_mem_slitPlane.2 hρ)
    have hode := DLMF.Coulomb.coulombWaveComplex_ode ℓ η (two_mul_add_two_ne_neg_nat hℓ)
      (ofReal_mem_slitPlane.2 hρ)
    have hF : coulombF ℓ η = fun x : ℝ => ((coulombNormalization ℓ η : ℂ) *
        DLMF.Coulomb.coulombWaveComplex ℓ η x).re := rfl
    rw [hF, h, deriv_const_mul_field', deriv_const_mul_field']
    rw [← hqc] at hode
    rw [← re_ofReal_mul, ← add_re]
    rw [show (coulombNormalization ℓ η : ℂ) * deriv (deriv (coulombWaveComplex ℓ η)) ρ +
      q * ((coulombNormalization ℓ η : ℂ) * coulombWaveComplex ℓ η ρ) =
      (coulombNormalization ℓ η : ℂ) * (deriv (deriv (coulombWaveComplex ℓ η)) ρ +
        q * coulombWaveComplex ℓ η ρ) by ring, hode, mul_zero, zero_re]
  · have hz : 0 < (ρ : ℂ).re := by simpa using hρ
    have h := iteratedDeriv_two_re_ofReal (isOpen_lt continuous_const continuous_re)
      (differentiableOn_incomingWave (I * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η))
        ℓ η) (ρ := ρ) hz
    have hode := incomingWave_ode (I * exp (π * η / 2 + I * ℓ * π - I * coulombSigma ℓ η))
      ℓ η hz
    rw [coulombG_eq_re_incomingWave, h, ← re_ofReal_mul, ← add_re, hqc, hode, zero_re]

/-- For `ℓ ≥ 0`, `F_ℓ(η, ρ) = sin θ_ℓ(η, ρ) + O(1/ρ)` as `ρ → ∞` (Temme (7.19), p. 179). -/
theorem isBigO_coulombF_sub_sin {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (η : ℝ) :
    (fun ρ : ℝ => coulombF ℓ η ρ - _root_.Real.sin (coulombTheta ℓ η ρ)) =O[atTop]
      (fun ρ : ℝ => ρ⁻¹) := by
  refine IsBigO.trans ?_ (isBigO_coulombIncoming_sub_exp ℓ η)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [coulombF_eq_neg_im_coulombIncoming hℓ η hρ, one_mul, Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (abs_im_le_norm (coulombIncoming ℓ η ρ -
    exp (-I * coulombTheta ℓ η ρ)))
  rw [sub_im, show -I * (coulombTheta ℓ η ρ : ℂ) = ((-coulombTheta ℓ η ρ : ℝ) : ℂ) * I by
    push_cast; ring, exp_ofReal_mul_I_im, Real.sin_neg, ← abs_neg]
  ring_nf

/-- For real `ℓ`, `G_ℓ(η, ρ) = cos θ_ℓ(η, ρ) + O(1/ρ)` as `ρ → ∞` (Temme (7.19), p. 179, where
the Coulomb functions are considered for `λ > 0`; the proof does not use the sign of `ℓ`). -/
theorem isBigO_coulombG_sub_cos (ℓ η : ℝ) :
    (fun ρ : ℝ => coulombG ℓ η ρ - _root_.Real.cos (coulombTheta ℓ η ρ)) =O[atTop]
      (fun ρ : ℝ => ρ⁻¹) := by
  refine IsBigO.trans ?_ (isBigO_coulombIncoming_sub_exp ℓ η)
  refine IsBigO.of_bound 1 ?_
  refine Eventually.of_forall fun ρ => ?_
  rw [coulombG_def, one_mul, Real.norm_eq_abs]
  refine le_trans (le_of_eq ?_) (abs_re_le_norm (coulombIncoming ℓ η ρ -
    exp (-I * coulombTheta ℓ η ρ)))
  rw [sub_re, show -I * (coulombTheta ℓ η ρ : ℂ) = ((-coulombTheta ℓ η ρ : ℝ) : ℂ) * I by
    push_cast; ring, exp_ofReal_mul_I_re, Real.cos_neg]

end DLMF.Coulomb.RealOrder
