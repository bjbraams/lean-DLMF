/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMFMathlib.Analysis.Asymptotics.BinomialPowerSeries
public import Mathlib.Analysis.InnerProductSpace.Basic
import DLMFMathlib.Analysis.Asymptotics.LaplaceCoefficients
import DLMFMathlib.Analysis.Asymptotics.RamifiedDensityWeights
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Asymptotic reversion of ramified phase densities

The coordinate `h=w g^(1/μ)` is invertible as an asymptotic power series when the
constant coefficient of `g` is positive. Reverting a weighted density in this coordinate
and applying the formal Bürmann identity gives its coefficients as finite binomial
convolutions, without convergence assumptions on the original power series.
-/

public noncomputable section

open Filter Finset PowerSeries
open scoped Topology

namespace Asymptotics

/-- A positive asymptotic power series admits principal complex powers. -/
private theorem HasAsymptoticPowerSeries.cpow_of_positive {α : Type*} {l : Filter α}
    {w g : α → ℝ} {P : ℝ⟦X⟧} (hw : Tendsto w l (𝓝 0)) (hP : 0 < constantCoeff P)
    (hg : HasAsymptoticPowerSeries l w P g) (β : ℂ) :
    HasAsymptoticPowerSeries l (fun x => (w x : ℂ))
      (logarithmicPower (PowerSeries.map Complex.ofRealHom P)
        (Real.log (constantCoeff P)) β) (fun x => (g x : ℂ) ^ β) := by
  let Pc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom P
  let p₀ := constantCoeff P
  let U : ℂ⟦X⟧ := C (constantCoeff Pc)⁻¹ * Pc - 1
  let u (x : α) : ℂ := (constantCoeff Pc)⁻¹ * (g x : ℂ) - 1
  have hp₀ : (constantCoeff Pc) = (p₀ : ℂ) := by
    dsimp only [Pc, p₀]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rfl
  have hp₀n : (p₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  have hU₀ : constantCoeff U = 0 :=
    constantCoeff_normalized_sub_one (hp₀ ▸ hp₀n)
  have hwC : Tendsto (fun x => (w x : ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hw
  have hu : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) U u := by
    have H := (hg.ofReal.const_mul hwC ((constantCoeff Pc)⁻¹)).sub
      (hasAsymptoticPowerSeries_const hwC 1)
    simpa only [U, u, map_one] using H
  have H := (hu.one_add_cpow hwC hU₀ β).const_mul hwC
    (Complex.exp (β * (Real.log p₀ : ℂ)))
  refine H.congr' ?_
  filter_upwards [(hg.tendsto hw).eventually (eventually_gt_nhds hP)] with x hx
  have hlog : Complex.log (p₀ : ℂ) = Real.log p₀ := Complex.ofReal_log hP.le |>.symm
  have hnorm : (1 + u x : ℂ) = (((p₀)⁻¹ * g x : ℝ) : ℂ) := by
    simp only [u, hp₀, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  change Complex.exp (β * (Real.log p₀ : ℂ)) * (1 + u x) ^ β = (g x : ℂ) ^ β
  rw [← hlog, mul_comm β, ← Complex.cpow_def_of_ne_zero hp₀n, hnorm,
    ← Complex.mul_cpow_ofReal_nonneg hP.le (mul_nonneg (inv_nonneg.mpr hP.le) hx.le),
    ← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]


/-- Reverting a ramified phase in a weighted asymptotic density with complex exponents. -/
theorem hasAsymptoticExpansion_ramified_density_cpow {α : Type*} {l : Filter α}
    {w g : α → ℝ} {q d : α → ℂ} {P : ℝ⟦X⟧} {Q : ℂ⟦X⟧} {lam : ℂ} {mu : ℝ}
    (hw : Tendsto w l (𝓝 0)) (hwpos : ∀ᶠ x in l, 0 < w x)
    (hp0 : 0 < constantCoeff P) (hmu : mu ≠ 0)
    (hg : HasAsymptoticPowerSeries l w P g)
    (hq : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) Q q)
    (hd : HasAsymptoticPowerSeries l (fun x => (w x : ℂ))
      (C (mu : ℂ) * PowerSeries.map Complex.ofRealHom P +
        X * derivative (PowerSeries.map Complex.ofRealHom P)) d) :
    HasAsymptoticExpansion l
      (fun n x => ((w x * g x ^ mu⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) + lam - mu))
      (fun n => (mu : ℂ)⁻¹ * Complex.exp
        (-((lam + n) / mu) * (Real.log (constantCoeff P) : ℂ)) *
        coeff n (Q * binomialSubstitution
          (C (constantCoeff (PowerSeries.map Complex.ofRealHom P))⁻¹ *
            PowerSeries.map Complex.ofRealHom P - 1) (-((lam + n) / mu))))
      (fun x => ((w x * g x ^ mu⁻¹ : ℝ) : ℂ) ^ (lam - mu) •
        (q x / d x * ((g x : ℂ) ^ (1 - lam / mu)))) := by
  let Pc : ℂ⟦X⟧ := PowerSeries.map Complex.ofRealHom P
  let L : ℂ := (Real.log (constantCoeff P) : ℂ)
  let Phi : ℂ⟦X⟧ := logarithmicPower Pc L (-(mu : ℂ)⁻¹)
  let H : ℂ⟦X⟧ := X * Phi⁻¹
  let G : ℂ⟦X⟧ := Q * (C (mu : ℂ) * Pc + X * derivative Pc)⁻¹ *
    logarithmicPower Pc L (1 - lam / mu)
  let phase : α → ℝ := fun x => w x * g x ^ mu⁻¹
  have hcoeff : constantCoeff Pc = ((constantCoeff P : ℝ) : ℂ) := by
    dsimp only [Pc]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rfl
  have hPc : constantCoeff Pc ≠ 0 := by rw [hcoeff]; exact Complex.ofReal_ne_zero.mpr hp0.ne'
  have hL : Complex.exp L = constantCoeff Pc := by
    rw [hcoeff]
    dsimp only [L]
    rw [← Complex.ofReal_exp, Real.exp_log hp0]
  have huc : Tendsto (fun x => (w x : ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hw
  have hPhi : Phi⁻¹ = logarithmicPower Pc L (mu : ℂ)⁻¹ := by
    dsimp only [Phi]
    rw [← logarithmicPower_neg hPc, neg_neg]
  have hroot : HasAsymptoticPowerSeries l (fun x => (w x : ℂ))
      (logarithmicPower Pc L (mu : ℂ)⁻¹) (fun x => ((g x ^ mu⁻¹ : ℝ) : ℂ)) := by
    have HH := (hg.realPower hw hp0 mu⁻¹).ofReal
    rw [map_realPower_eq_logarithmicPower hp0] at HH
    simpa only [Complex.ofReal_inv] using HH
  have hphase : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) H
      (fun x => (phase x : ℂ)) := by
    have HH := hroot.mul_var huc
    rw [← hPhi] at HH
    simpa only [H, phase, Complex.ofReal_mul] using HH
  have hD0 : constantCoeff (C (mu : ℂ) * Pc + X * derivative Pc) ≠ 0 := by
    simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hmu) hPc
  have hweight : HasAsymptoticPowerSeries l (fun x => (w x : ℂ))
      (logarithmicPower Pc L (1 - lam / mu)) (fun x => (g x : ℂ) ^ (1 - lam / mu)) :=
    hg.cpow_of_positive hw hp0 _
  have hG : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) G
      (fun x => q x / d x * ((g x : ℂ) ^ (1 - lam / mu))) := by
    simpa only [G, div_eq_mul_inv] using (hq.mul huc (hd.inv huc hD0)).mul huc hweight
  have hH0 : constantCoeff H = 0 := by simp only [H, map_mul, constantCoeff_X, zero_mul]
  have hH1 : coeff 1 H ≠ 0 := by
    change coeff 1 (X * Phi⁻¹) ≠ 0
    rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]
    dsimp only [Phi]
    rw [constantCoeff_logarithmicPower hPc]
    exact inv_ne_zero (Complex.exp_ne_zero _)
  let T := H.substInvOfIsUnit hH1.isUnit
  have hT0 : constantCoeff T = 0 := constantCoeff_substInvOfIsUnit H hH1.isUnit
  have hTH : T.subst H = X := subst_substInvOfIsUnit_left H hH0 hH1.isUnit
  have hrev := hG.reparametrize huc hphase hH0 hH1
  change HasAsymptoticExpansion l (fun n x => (phase x : ℂ) ^ n)
    (fun n => coeff n (G.subst T)) (fun x => q x / d x * (g x : ℂ) ^ (1 - lam / mu)) at hrev
  have hphasepos : ∀ᶠ x in l, 0 < phase x := by
    filter_upwards [hwpos, (hg.tendsto hw).eventually (eventually_gt_nhds hp0)] with x hx hgx
    exact mul_pos hx (Real.rpow_pos_of_pos hgx _)
  have hscaled := (hrev.smul_left (fun x => (phase x : ℂ) ^ (lam - mu))).congr_scale
    (ψ := fun n x => (phase x : ℂ) ^ ((n : ℂ) + lam - mu)) (fun n => by
      filter_upwards [hphasepos] with x hx
      rw [← Complex.cpow_natCast,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
      congr 1
      ring)
  refine hscaled.congr_coeff (congrFun ?_)
  funext n
  exact coeff_weightedDensity_subst_inverse hL (Complex.ofReal_ne_zero.mpr hmu) hT0 hTH n



/-- Reverting a ramified phase in a weighted asymptotic density. -/
theorem hasAsymptoticExpansion_ramified_density {α : Type*} {l : Filter α}
    {w g : α → ℝ} {q d : α → ℂ} {P : ℝ⟦X⟧} {Q : ℂ⟦X⟧} {lam mu : ℝ}
    (hw : Tendsto w l (𝓝 0)) (hwpos : ∀ᶠ x in l, 0 < w x)
    (hp0 : 0 < constantCoeff P) (hmu : mu ≠ 0)
    (hg : HasAsymptoticPowerSeries l w P g)
    (hq : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) Q q)
    (hd : HasAsymptoticPowerSeries l (fun x => (w x : ℂ))
      (C (mu : ℂ) * PowerSeries.map Complex.ofRealHom P +
        X * derivative (PowerSeries.map Complex.ofRealHom P)) d) :
    HasAsymptoticExpansion l
      (fun n x => (w x * g x ^ mu⁻¹) ^ ((n : ℝ) + lam - mu))
      (fun n => (mu : ℂ)⁻¹ * Complex.exp
        (-(((lam : ℂ) + n) / mu) * (Real.log (constantCoeff P) : ℂ)) *
        coeff n (Q * binomialSubstitution
          (C (constantCoeff (PowerSeries.map Complex.ofRealHom P))⁻¹ *
            PowerSeries.map Complex.ofRealHom P - 1) (-(((lam : ℂ) + n) / mu))))
      (fun x => (w x * g x ^ mu⁻¹) ^ (lam - mu) •
        (q x / d x * ((g x ^ (1 - lam / mu) : ℝ) : ℂ))) := by
  let phase (x : α) := w x * g x ^ mu⁻¹
  have H := hasAsymptoticExpansion_ramified_density_cpow
    (lam := (lam : ℂ)) hw hwpos hp0 hmu hg hq hd
  have hgpos : ∀ᶠ x in l, 0 < g x := (hg.tendsto hw).eventually (eventually_gt_nhds hp0)
  have he (n : ℕ) : (fun x => (phase x : ℂ) ^ ((n : ℂ) + (lam : ℂ) - mu))
      =ᶠ[l] (fun x => ((phase x ^ ((n : ℝ) + lam - mu) : ℝ) : ℂ)) := by
    filter_upwards [hwpos, hgpos] with x hx hgx
    have hpos : 0 ≤ phase x := mul_nonneg hx.le (Real.rpow_nonneg hgx.le _)
    have he' : (n : ℂ) + (lam : ℂ) - mu = (((n : ℝ) + lam - mu : ℝ) : ℂ) := by
      push_cast
      rfl
    simp only [he', Complex.ofReal_cpow hpos]
  have H' := H.congr_scale he
  intro N
  refine Complex.isBigO_ofReal_right.mp ((H' N).congr' ?_ EventuallyEq.rfl)
  filter_upwards [hwpos, hgpos] with x hx hgx
  have hpos : 0 ≤ phase x := mul_nonneg hx.le (Real.rpow_nonneg hgx.le _)
  have hpS : ((w x * g x ^ mu⁻¹ : ℝ) : ℂ) ^ ((lam : ℂ) - mu) =
      ((phase x ^ (lam - mu) : ℝ) : ℂ) := by
    exact_mod_cast (Complex.ofReal_cpow hpos (lam - mu)).symm
  have hgS : (g x : ℂ) ^ (1 - (lam : ℂ) / mu) = ((g x ^ (1 - lam / mu) : ℝ) : ℂ) := by
    have e : (1 - (lam : ℂ) / mu) = ((1 - lam / mu : ℝ) : ℂ) := by push_cast; rfl
    rw [e, ← Complex.ofReal_cpow hgx.le]
  simp only [hpS, hgS, Complex.real_smul, smul_eq_mul, phase]

/-- The ramified quotient expansion from differentiated phase and amplitude expansions. -/
theorem hasAsymptoticExpansion_ramified_quotient {α : Type*} {l : Filter α}
    {w v d : α → ℝ} {q : α → ℂ} {P : ℝ⟦X⟧} {Q : ℂ⟦X⟧} {lam mu : ℝ}
    (hw : Tendsto w l (𝓝 0)) (hwpos : ∀ᶠ x in l, 0 < w x)
    (hp0 : 0 < constantCoeff P) (hmu : mu ≠ 0)
    (hv : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + mu))
      (fun n => coeff n P) v)
    (hd : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + mu - 1))
      (fun n => ((n : ℝ) + mu) * coeff n P) d)
    (hq : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + lam - 1))
      (fun n => coeff n Q) q) :
    HasAsymptoticExpansion l (fun n x => v x ^ (((n : ℝ) + lam - mu) / mu))
      (fun n => (mu : ℂ)⁻¹ * Complex.exp
        (-(((lam : ℂ) + n) / mu) * (Real.log (constantCoeff P) : ℂ)) *
        coeff n (Q * binomialSubstitution
          (C (constantCoeff (PowerSeries.map Complex.ofRealHom P))⁻¹ *
            PowerSeries.map Complex.ofRealHom P - 1) (-(((lam : ℂ) + n) / mu))))
      (fun x => q x / (d x : ℂ)) := by
  let g : α → ℝ := fun x => w x ^ (-mu) * v x
  let dn : α → ℝ := fun x => w x ^ (1 - mu) * d x
  let qn : α → ℂ := fun x => w x ^ (1 - lam) • q x
  let D : ℝ⟦X⟧ := PowerSeries.mk (fun n => ((n : ℝ) + mu) * coeff n P)
  have hg : HasAsymptoticPowerSeries l w P g := by
    simpa only [HasAsymptoticPowerSeries, smul_eq_mul] using hv.smul_rpow_neg hwpos
  have hd' : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + (mu - 1)))
      (fun n => ((n : ℝ) + mu) * coeff n P) d := by
    apply hd.congr_scale
    intro n
    exact Eventually.of_forall fun x => congrArg (fun r : ℝ => w x ^ r)
      (show (n : ℝ) + mu - 1 = (n : ℝ) + (mu - 1) by ring)
  have hdn : HasAsymptoticPowerSeries l w D dn := by
    have HH := hd'.smul_rpow_neg hwpos
    simpa only [HasAsymptoticPowerSeries, D, coeff_mk,
      show -(mu - 1) = 1 - mu by ring, smul_eq_mul] using HH
  have hq' : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + (lam - 1)))
      (fun n => coeff n Q) q := by
    apply hq.congr_scale
    intro n
    exact Eventually.of_forall fun x => congrArg (fun r : ℝ => w x ^ r)
      (show (n : ℝ) + lam - 1 = (n : ℝ) + (lam - 1) by ring)
  have hqn : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) Q qn := by
    have HH := hq'.complex_powerSeries_of_rpow hwpos
    have he : PowerSeries.mk (fun n => coeff n Q) = Q := by ext n; rw [coeff_mk]
    rw [he] at HH
    simpa only [show -(lam - 1) = 1 - lam by ring] using HH
  have hD : PowerSeries.map Complex.ofRealHom D =
      C (mu : ℂ) * PowerSeries.map Complex.ofRealHom P +
        X * derivative (PowerSeries.map Complex.ofRealHom P) := by
    ext n
    rw [coeff_map, show coeff n D = ((n : ℝ) + mu) * coeff n P from coeff_mk n _,
      map_add, coeff_C_mul]
    cases n with
    | zero =>
      have hz : coeff 0 (X * derivative (PowerSeries.map Complex.ofRealHom P)) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      rw [hz, add_zero, coeff_map]
      simp only [Nat.cast_zero, zero_add, map_mul]
      rfl
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_map]
      change (((((n + 1 : ℕ) : ℝ) + mu) * coeff (n + 1) P : ℝ) : ℂ) =
        (mu : ℂ) * ((coeff (n + 1) P : ℝ) : ℂ) +
          ((coeff (n + 1) P : ℝ) : ℂ) * ((n : ℂ) + 1)
      push_cast
      ring
  have hdnC := hdn.ofReal
  rw [hD] at hdnC
  have HH := hasAsymptoticExpansion_ramified_density (lam := lam) hw hwpos hp0 hmu hg hqn hdnC
  have hgpos : ∀ᶠ x in l, 0 < g x := (hg.tendsto hw).eventually (eventually_gt_nhds hp0)
  have hvEq (x : α) (hx : 0 < w x) : w x ^ mu * g x = v x := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  have Hscale := HH.congr_scale (ψ := fun n x => v x ^ (((n : ℝ) + lam - mu) / mu))
    (fun n => by
      filter_upwards [hwpos, hgpos] with x hx hgx
      rw [Real.rpow_ramified_phase (w x) (g x) mu lam n hx hgx hmu, hvEq x hx])
  apply Hscale.congr'
  filter_upwards [hwpos, hgpos] with x hx hgx
  simpa only [qn, dn, Complex.ofReal_mul, Complex.real_smul] using
    Complex.smul_ramified_density (w x) (g x) mu lam (q x) (d x) hx hgx hmu


private theorem cpow_ofReal_rpow_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (c : ℂ) :
    ((a ^ b : ℝ) : ℂ) ^ c = (a : ℂ) ^ ((b : ℂ) * c) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ha b).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (Real.rpow_nonneg ha.le b), ← Complex.ofReal_log ha.le,
    Real.log_rpow ha, Complex.ofReal_mul]
  congr 1
  ring

/-- The ramified quotient expansion with a differentiated phase and a complex amplitude exponent. -/
theorem hasAsymptoticExpansion_ramified_quotient_cpow {α : Type*} {l : Filter α}
    {w v d : α → ℝ} {q : α → ℂ} {P : ℝ⟦X⟧} {Q : ℂ⟦X⟧} {lam : ℂ} {mu : ℝ}
    (hw : Tendsto w l (𝓝 0)) (hwpos : ∀ᶠ x in l, 0 < w x)
    (hp0 : 0 < constantCoeff P) (hmu : mu ≠ 0)
    (hv : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + mu))
      (fun n => coeff n P) v)
    (hd : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + mu - 1))
      (fun n => ((n : ℝ) + mu) * coeff n P) d)
    (hq : HasAsymptoticExpansion l (fun n x => (w x : ℂ) ^ ((n : ℂ) + lam - 1))
      (fun n => coeff n Q) q) :
    HasAsymptoticExpansion l (fun n x => (v x : ℂ) ^ (((n : ℂ) + lam - mu) / mu))
      (fun n => (mu : ℂ)⁻¹ * Complex.exp
        (-((lam + n) / mu) * (Real.log (constantCoeff P) : ℂ)) *
        coeff n (Q * binomialSubstitution
          (C (constantCoeff (PowerSeries.map Complex.ofRealHom P))⁻¹ *
            PowerSeries.map Complex.ofRealHom P - 1) (-((lam + n) / mu))))
      (fun x => q x / (d x : ℂ)) := by
  let g : α → ℝ := fun x => w x ^ (-mu) * v x
  let dn : α → ℝ := fun x => w x ^ (1 - mu) * d x
  let qn : α → ℂ := fun x => (w x : ℂ) ^ (1 - lam) * q x
  let D : ℝ⟦X⟧ := PowerSeries.mk (fun n => ((n : ℝ) + mu) * coeff n P)
  have hg : HasAsymptoticPowerSeries l w P g := by
    simpa only [HasAsymptoticPowerSeries, smul_eq_mul] using hv.smul_rpow_neg hwpos
  have hd' : HasAsymptoticExpansion l (fun n x => w x ^ ((n : ℝ) + (mu - 1)))
      (fun n => ((n : ℝ) + mu) * coeff n P) d := by
    apply hd.congr_scale
    intro n
    exact Eventually.of_forall fun x => congrArg (fun r : ℝ => w x ^ r)
      (show (n : ℝ) + mu - 1 = (n : ℝ) + (mu - 1) by ring)
  have hdn : HasAsymptoticPowerSeries l w D dn := by
    have HH := hd'.smul_rpow_neg hwpos
    simpa only [HasAsymptoticPowerSeries, D, coeff_mk,
      show -(mu - 1) = 1 - mu by ring, smul_eq_mul] using HH
  have hqn : HasAsymptoticPowerSeries l (fun x => (w x : ℂ)) Q qn := by
    change HasAsymptoticExpansion l (fun n x => (w x : ℂ) ^ n) (fun n => coeff n Q) qn
    have H := hq.smul_left (fun x => (w x : ℂ) ^ (1 - lam))
    refine ((H.congr_scale fun n => ?_).congr' (Eventually.of_forall fun x => ?_))
    · filter_upwards [hwpos] with x hx
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
      rw [show (1 - lam) + ((n : ℂ) + lam - 1) = n by ring, Complex.cpow_natCast]
    · simp only [qn, smul_eq_mul]
  have hD : PowerSeries.map Complex.ofRealHom D =
      C (mu : ℂ) * PowerSeries.map Complex.ofRealHom P +
        X * derivative (PowerSeries.map Complex.ofRealHom P) := by
    ext n
    rw [coeff_map, show coeff n D = ((n : ℝ) + mu) * coeff n P from coeff_mk n _,
      map_add, coeff_C_mul]
    cases n with
    | zero =>
      have hz : coeff 0 (X * derivative (PowerSeries.map Complex.ofRealHom P)) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      rw [hz, add_zero, coeff_map]
      simp only [Nat.cast_zero, zero_add, map_mul]
      rfl
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, coeff_map]
      change (((((n + 1 : ℕ) : ℝ) + mu) * coeff (n + 1) P : ℝ) : ℂ) =
        (mu : ℂ) * ((coeff (n + 1) P : ℝ) : ℂ) +
          ((coeff (n + 1) P : ℝ) : ℂ) * ((n : ℂ) + 1)
      push_cast
      ring
  have hdnC := hdn.ofReal
  rw [hD] at hdnC
  have HH := hasAsymptoticExpansion_ramified_density_cpow (lam := lam) hw hwpos hp0 hmu hg hqn hdnC
  have hgpos : ∀ᶠ x in l, 0 < g x := (hg.tendsto hw).eventually (eventually_gt_nhds hp0)
  have hvEq (x : α) (hx : 0 < w x) : w x ^ mu * g x = v x := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
  have hvPos : ∀ᶠ x in l, 0 < v x := by
    filter_upwards [hwpos, hgpos] with x hx hxg
    rw [← hvEq x hx]
    positivity
  have hphase (x : α) (hx : 0 < w x) (hxg : 0 < g x) :
      v x ^ mu⁻¹ = w x * g x ^ mu⁻¹ := by
    rw [← hvEq x hx, Real.mul_rpow (by positivity) hxg.le, ← Real.rpow_mul hx.le,
      mul_inv_cancel₀ hmu, Real.rpow_one]
  have Hscale := HH.congr_scale (ψ := fun n x => (v x : ℂ) ^ (((n : ℂ) + lam - mu) / mu))
    (fun n => by
      filter_upwards [hwpos, hgpos, hvPos] with x hx hgx hvx
      rw [← hphase x hx hgx, cpow_ofReal_rpow_of_pos hvx, Complex.ofReal_inv, div_eq_mul_inv,
        mul_comm ((mu : ℂ)⁻¹)])
  apply Hscale.congr'
  filter_upwards [hwpos, hgpos] with x hx hgx
  have hwC : (w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hgC : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgx.ne'
  have hwNum : (w x : ℂ) ^ (lam - mu) * (w x : ℂ) ^ (1 - lam) =
      ((w x ^ (1 - mu) : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hwC,
      show (lam - mu) + (1 - lam) = ((1 - mu : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hx.le]
  have hgNum : (g x : ℂ) ^ ((mu : ℂ)⁻¹ * (lam - mu)) * (g x : ℂ) ^ (1 - lam / mu) = 1 := by
    rw [← Complex.cpow_add _ _ hgC, show (mu : ℂ)⁻¹ * (lam - mu) + (1 - lam / mu) = 0 by
      field_simp [Complex.ofReal_ne_zero.mpr hmu]; ring, Complex.cpow_zero]
  have hwPow : ((w x ^ (1 - mu) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne'
  simp only [qn, dn, smul_eq_mul, Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg hx.le (Real.rpow_nonneg hgx.le _),
    cpow_ofReal_rpow_of_pos hgx, Complex.ofReal_inv]
  calc
    _ = ((w x : ℂ) ^ (lam - mu) * (w x : ℂ) ^ (1 - lam)) *
        (((g x : ℂ) ^ ((mu : ℂ)⁻¹ * (lam - mu)) * (g x : ℂ) ^ (1 - lam / mu)) *
          (q x / (((w x ^ (1 - mu) : ℝ) : ℂ) * (d x : ℂ)))) := by ring
    _ = _ := by
      rw [hwNum, hgNum, one_mul, ← mul_div_assoc, mul_div_mul_left _ _ hwPow]

end Asymptotics
