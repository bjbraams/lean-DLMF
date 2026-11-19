/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Struve.Asymptotics.BinomialAndAnger
public import DLMF.Core.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
public import DLMF.Hypergeometric.Basic.Pochhammer
import DLMFMathlib.Analysis.Asymptotics.LaplaceAnalyticMinimum
import DLMFMathlib.Analysis.Asymptotics.AsymptoticInversion
import DLMFMathlib.RingTheory.PowerSeries.QuadraticReversionCoefficients
import Mathlib.Tactic
import DLMFMathlib.Analysis.Analytic.RealQuadraticInverse
import DLMF.Core.AsymptoticCoefficients
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The scaled Anger–Weber saddle expansion

For `0 < λ < 1`, the real phase `λ sinh t - t` has a unique nondegenerate minimum
inside the positive half-line. Analytic quadratic coordinates and Gaussian Watson
expansions give the full proper-right-sector expansion in DLMF 11.11.11. The normalized
coefficients are recovered by their defining successive limits on the positive axis.
The Taylor coefficients of the real analytic quadratic chart give an intrinsic formula
for every scaled Anger coefficient.

The phase is DLMF 11.11.12. Quadratic reversion through degree five evaluates the
initial coefficients in DLMF 11.11.13.
TauCeti's `ofReal_mul_cpow` separates the nonnegative real normalization factor while
preserving the principal complex power; the analytic-minimum theorem uses its square-root
germ through the real-coordinate adapter.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric
open DLMF.Core PowerSeries Finset
open scoped Real Topology Nat
namespace DLMF.Struve

/-- The principal-branch phase `√(1-lam²) - log ((1+√(1-lam²))/lam)` of the scaled Anger
expansion. -/
@[expose,
  dlmf 11.11.E12]
def angerMu (lam : ℂ) : ℂ :=
  (1-lam^2)^(1/2:ℂ)-log ((1+(1-lam^2)^(1/2:ℂ))/lam)

/-- Coefficients of the saddle expansion, with existence provided by the expansion theorem. -/
@[expose]
def angerScaledB (lam : ℝ) (k : ℕ) : ℂ :=
  asymptoticCoeff (fun v : ℝ => ((π*v/2:ℂ)^(1/2:ℂ))*exp (v*angerMu lam)*angerA (-v) (lam*v))
      k / pochhammer (1/2) k

/-- The even Taylor coefficients of an analytic inverse quadratic saddle coordinate
are the canonical scaled Anger coefficients. The same chart gives the full expansion
on every closed proper right-half-plane sector. -/
theorem exists_analytic_chart_angerScaledB {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ w : ℝ → ℝ, AnalyticAt ℝ w 0 ∧ w 0 = 0 ∧
      HasDerivAt w (1 / Real.sqrt (Real.sqrt (1 - lam ^ 2) / 2)) 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), Real.sqrt (1 - lam ^ 2) * (Real.cosh (w x) - 1) +
        Real.sinh (w x) - w x = x ^ 2) ∧
      (∀ n : ℕ, angerScaledB lam n =
        ((iteratedDeriv (2 * n + 1) w 0 / ((2 * n)! : ℝ) : ℝ) : ℂ) / Real.sqrt 2) ∧
      ∀ ε : ℝ, 0 < ε → HasAsymptoticExpansion (sectorAtTop ε)
        (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℂ)))
        (fun n => pochhammer (1 / 2) n * angerScaledB lam n)
        (fun z : ℂ => (π * z / 2) ^ (1 / 2 : ℂ) *
          Complex.exp (z * angerMu lam) * angerA (-z) (lam * z)) := by
  let d := Real.sqrt (1 - lam ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd2 : d ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  let b := (1 + d) / lam
  have hb : 1 < b := (one_lt_div h0).mpr (by linarith)
  have hb0 : 0 < b := zero_lt_one.trans hb
  let t := Real.log b
  have ht : 0 < t := Real.log_pos hb
  have hc : lam * Real.cosh t = 1 := by
    dsimp only [t]
    rw [Real.cosh_log hb0]
    dsimp only [b]
    field_simp [h0.ne', (by linarith : 1 + d ≠ 0)]
    nlinarith [hd2]
  have hs : lam * Real.sinh t = d := by
    dsimp only [t]
    rw [Real.sinh_log hb0]
    dsimp only [b]
    field_simp [h0.ne', (by linarith : 1 + d ≠ 0)]
    nlinarith [hd2]
  let phase : ℝ → ℝ := fun x => lam * Real.sinh x - x
  have hD (x : ℝ) : HasDerivAt phase (lam * Real.cosh x - 1) x := by
    simpa only [phase, Pi.sub_def, id_eq] using
      ((Real.hasDerivAt_sinh x).const_mul lam).sub (hasDerivAt_id x)
  have hcont : Continuous phase := by dsimp only [phase]; fun_prop
  have hanti : StrictAntiOn phase (Set.Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hD x).deriv]
    have hc' : Real.cosh x < Real.cosh t := Real.cosh_lt_cosh.mpr (by
      simpa only [abs_of_pos hx.1, abs_of_pos ht] using hx.2)
    have hm := mul_lt_mul_of_pos_left hc' h0
    linarith
  have hmono : StrictMonoOn phase (Set.Ici t) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici t) hcont.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hD x).deriv]
    have hc' : Real.cosh t < Real.cosh x := Real.cosh_lt_cosh.mpr (by
      simpa only [abs_of_pos ht, abs_of_pos (ht.trans hx), Set.mem_Ioi] using hx)
    have hm := mul_lt_mul_of_pos_left hc' h0
    linarith
  have hgap : ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Set.Ioi (0 : ℝ),
      ρ ≤ |x - t| → η ≤ phase x - phase t := by
    intro ρ hρ
    let ε := min ρ (t / 2)
    have hε : 0 < ε := lt_min hρ (by positivity)
    have hερ : ε ≤ ρ := min_le_left _ _
    have hεt : ε ≤ t / 2 := min_le_right _ _
    have hl : t - ε ∈ Set.Icc 0 t := ⟨by linarith, by linarith⟩
    have htl : phase t < phase (t - ε) := hanti hl ⟨ht.le, le_rfl⟩ (by linarith)
    have htr : phase t < phase (t + ε) := hmono (by simp) (by simp; linarith) (by linarith)
    refine ⟨min (phase (t - ε) - phase t) (phase (t + ε) - phase t),
      lt_min (sub_pos.mpr htl) (sub_pos.mpr htr), ?_⟩
    intro x hx hdist
    have he : ε ≤ |x - t| := hερ.trans hdist
    by_cases hxt : x ≤ t
    · rw [abs_of_nonpos (sub_nonpos.mpr hxt)] at he
      have hxl : x ≤ t - ε := by linarith
      have hm := hanti.antitoneOn ⟨hx.le, hxt⟩ hl hxl
      exact (min_le_left _ _).trans (by dsimp only [phase] at hm ⊢; linarith)
    · have htx : t < x := lt_of_not_ge hxt
      rw [abs_of_pos (sub_pos.mpr htx)] at he
      have hxr : t + ε ≤ x := by linarith
      have hm := hmono.monotoneOn (by simp; linarith : t + ε ∈ Set.Ici t)
        htx.le hxr
      exact (min_le_right _ _).trans (by dsimp only [phase] at hm ⊢; linarith)
  have hpan : AnalyticAt ℝ phase t := by dsimp only [phase]; fun_prop
  have hpfirst : deriv phase t = 0 := by rw [(hD t).deriv, hc, sub_self]
  have hpsecond : 0 < iteratedDeriv 2 phase t := by
    have he : deriv phase = fun x => lam * Real.cosh x - 1 := funext fun x => (hD x).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, he,
      ((Real.hasDerivAt_cosh t).const_mul lam |>.sub_const 1).deriv, hs]
    exact hd
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-1 * (phase x - phase t)) • (1 : ℂ))
      (Set.Ioi 0) := by
    have hi₀ := DLMF.Bessel.integrableOn_schlafli (-1) (z := (lam : ℂ))
      (by simpa only [Complex.ofReal_re] using h0)
    refine IntegrableOn.congr_fun (hi₀.const_mul (Complex.exp (phase t : ℂ)))
      (fun x _ => ?_) measurableSet_Ioi
    rw [Complex.real_smul, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp only [phase]
    push_cast
    ring
  have hpow : (1 - (lam : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (d : ℂ) := by
    have h := (Complex.ofReal_cpow (by nlinarith : 0 ≤ 1 - lam ^ 2) (1 / 2 : ℝ)).symm
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_ofNat, ← Real.sqrt_eq_rpow, d] using h
  have hmu : angerMu (lam : ℂ) = (phase t : ℂ) := by
    rw [angerMu, hpow]
    have hbase : (1 + (d : ℂ)) / (lam : ℂ) = (b : ℂ) := by
      dsimp only [b]
      push_cast
      rfl
    rw [hbase, ← Complex.ofReal_log hb0.le]
    have hvalue : phase t = d - t := by dsimp only [phase]; rw [hs]
    rw [hvalue]
    push_cast
    rfl
  have hpsecond_eq : iteratedDeriv 2 phase t = d := by
    have he : deriv phase = fun x => lam * Real.cosh x - 1 := funext fun x => (hD x).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, he,
      ((Real.hasDerivAt_cosh t).const_mul lam |>.sub_const 1).deriv, hs]
  obtain ⟨g, _, hg, hg0, hgd, hgphase⟩ := Real.exists_analytic_quadratic_chart
    hpan hpfirst hpsecond
  let pR := FormalMultilinearSeries.ofScalars ℝ
    (fun n => iteratedDeriv n (deriv (g : ℝ → ℝ)) 0 / (n ! : ℝ))
  let p := Complex.ofRealCLM.compFormalMultilinearSeries pR
  have hpR : HasFPowerSeriesAt (deriv (g : ℝ → ℝ)) pR 0 := hg.deriv.hasFPowerSeriesAt
  have hp : HasFPowerSeriesAt (fun x => ((deriv (g : ℝ → ℝ) x : ℝ) : ℂ)) p 0 := by
    obtain ⟨r, hr⟩ := hpR
    exact ⟨r, Complex.ofRealCLM.comp_hasFPowerSeriesOnBall hr⟩
  have hpc (n : ℕ) : p.coeff n =
      ((iteratedDeriv (n + 1) (g : ℝ → ℝ) 0 / (n ! : ℝ) : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ']
    calc
      p.coeff n = ((pR.coeff n : ℝ) : ℂ) := rfl
      _ = _ := by rw [FormalMultilinearSeries.coeff_ofScalars]
  have ha := hasAsymptoticExpansion_integral_cexp_of_analytic_quadratic_chart
    measurableSet_Ioi hcont.aestronglyMeasurable hg hg0
    (by rw [hgd.deriv]; positivity) hgphase
    (by simpa only [Complex.real_smul, mul_one] using hp) (Ioi_mem_nhds ht) hgap hi
  let a : ℕ → ℂ := fun n => Complex.Gamma ((n : ℂ) + 1 / 2) * p.coeff (2 * n)
  let C : ℂ := (π / 2 : ℂ) ^ (1 / 2 : ℂ) / π
  let F : ℂ → ℂ := fun z => (π * z / 2) ^ (1 / 2 : ℂ) *
    Complex.exp (z * angerMu lam) * angerA (-z) (lam * z)
  have hFvalue (z : ℂ) (hz : 0 < z.re) : F z = C *
      (z ^ (1 / 2 : ℂ) * ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-z * (phase x - phase t))) := by
    have hzlam : 0 < ((lam : ℂ) * z).re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using mul_pos h0 hz
    have hpower : (π * z / 2) ^ (1 / 2 : ℂ) =
        (π / 2 : ℂ) ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) := by
      rw [show (π * z / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) * z by push_cast; ring]
      -- TauCeti separates a nonnegative real factor without changing the complex branch.
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
        TauCeti.ofReal_mul_cpow (by positivity : 0 ≤ π / 2) z (1 / 2 : ℂ)
    have hint : Complex.exp (z * angerMu lam) *
        (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(-z) * x - (lam * z) * Real.sinh x)) =
        ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-z * (phase x - phase t)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [hmu, ← Complex.exp_add]
      congr 1
      dsimp only [phase]
      push_cast
      ring
    dsimp only [F]
    rw [AngerAsymptotics.angerA_eq_integral (-z) hzlam,
      AngerAsymptotics.integral_sinh]
    calc
      _ = ((π * z / 2) ^ (1 / 2 : ℂ) / π) *
          (Complex.exp (z * angerMu lam) *
            ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(-z) * x - (lam * z) * Real.sinh x)) := by ring
      _ = _ := by rw [hint, hpower]; dsimp only [C]; ring
  have hFexp (ε : ℝ) (hε : 0 < ε) : HasAsymptoticExpansion (sectorAtTop ε)
      (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℂ))) (fun n => C * a n) F := by
    have h := (ha ε hε).const_smul C
    have h' : HasAsymptoticExpansion (sectorAtTop ε)
        (fun (n : ℕ) (z : ℂ) => z ^ (-(n : ℂ))) (C • a) F := by
      refine h.congr' ?_
      refine eventually_sectorAtTop (R := 1) fun z hn hz => ?_
      have hzpos : 0 < z.re := by nlinarith
      simpa only [Pi.smul_def, smul_eq_mul, mul_one] using (hFvalue z hzpos).symm
    simpa only [Pi.smul_def, smul_eq_mul] using h'
  have hreal : Tendsto (fun v : ℝ => (v : ℂ)) atTop (sectorAtTop (1 / 2)) := by
    apply tendsto_inf.mpr
    constructor
    · apply tendsto_comap_iff.mpr
      have hn : Tendsto (fun v : ℝ => ‖(v : ℂ)‖) atTop atTop := by
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        simp only [Complex.norm_real, Real.norm_of_nonneg hv, id_eq]
      simpa only [Function.comp_def] using hn
    · apply tendsto_principal.mpr
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
      simp only [Complex.norm_real, Real.norm_of_nonneg hv, Complex.ofReal_re]
      linarith
  let fReal : ℝ → ℂ := fun v => F (v : ℂ)
  have hrealExp := (hFexp (1 / 2) (by norm_num)).comp_tendsto hreal
  have hrealSeries : HasAsymptoticPowerSeries atTop (fun v : ℝ => (v : ℂ)⁻¹)
      (PowerSeries.mk (fun n => C * a n)) fReal := by
    simpa only [HasAsymptoticPowerSeries, PowerSeries.coeff_mk, Function.comp_def,
      Complex.cpow_neg, Complex.cpow_natCast, inv_pow, fReal] using hrealExp
  have hcoeff (k : ℕ) : pochhammer (1 / 2) k * angerScaledB lam k = C * a k := by
    have he := asymptoticCoeff_eq_coeff_of_hasAsymptoticPowerSeries hrealSeries k
    dsimp only [fReal, F] at he
    simp only [PowerSeries.coeff_mk] at he
    dsimp only [angerScaledB]
    rw [he]
    have hne := pochhammer_ne_zero_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re) k
    field_simp [hne]
  have hC : C * Complex.Gamma (1 / 2) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hpow (x : ℝ) (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        ← Real.sqrt_eq_rpow] using (Complex.ofReal_cpow hx (1 / 2 : ℝ)).symm
    dsimp only [C]
    rw [Complex.Gamma_one_half_eq, hpow π Real.pi_pos.le]
    rw [show (π / 2 : ℂ) = ((π / 2 : ℝ) : ℂ) by push_cast; rfl,
      hpow (π / 2) (by positivity), Real.sqrt_div Real.pi_pos.le]
    push_cast
    field_simp
    norm_cast
    exact Real.sq_sqrt Real.pi_pos.le
  let w : ℝ → ℝ := fun x => g x - t
  have hw : AnalyticAt ℝ w 0 := hg.sub analyticAt_const
  have hw0 : w 0 = 0 := by simp only [w, hg0, sub_self]
  have hwd : deriv w = deriv (g : ℝ → ℝ) := deriv_sub_const_fun t
  have hwphase : ∀ᶠ x in 𝓝 (0 : ℝ), d * (Real.cosh (w x) - 1) +
      Real.sinh (w x) - w x = x ^ 2 := by
    filter_upwards [hgphase] with x hx
    dsimp only [phase] at hx
    dsimp only [w]
    have hhyper : lam * Real.sinh (g x) =
        d * Real.cosh (g x - t) + Real.sinh (g x - t) := by
      rw [show g x = t + (g x - t) by ring, Real.sinh_add]
      rw [show t + (g x - t) - t = g x - t by ring]
      linear_combination Real.cosh (g x - t) * hs + Real.sinh (g x - t) * hc
    linear_combination hx - hhyper + hs
  refine ⟨w, hw, hw0, ?_, hwphase, ?_, ?_⟩
  · simpa only [w, hpsecond_eq, d] using hgd.sub_const t
  · intro n
    have hn := hcoeff n
    dsimp only [a] at hn
    rw [add_comm (n : ℂ) (1 / 2),
      Gamma_add_nat_eq_pochhammer_mul_Gamma (by norm_num : 0 < (1 / 2 : ℂ).re)] at hn
    have hne := pochhammer_ne_zero_of_re_pos (by norm_num : 0 < (1 / 2 : ℂ).re) n
    have hn' : angerScaledB lam n = p.coeff (2 * n) / Real.sqrt 2 := by
      apply mul_left_cancel₀ hne
      calc
        _ = C * (pochhammer (1 / 2) n * Complex.Gamma (1 / 2) * p.coeff (2 * n)) := hn
        _ = pochhammer (1 / 2) n * (C * Complex.Gamma (1 / 2)) * p.coeff (2 * n) := by ring
        _ = _ := by rw [hC]; push_cast; ring
    rw [hn', hpc]
    simp only [iteratedDeriv_succ', hwd]
  · intro ε hε
    apply (hFexp ε hε).congr_coeff
    exact funext fun n => (hcoeff n).symm

/-- Asymptotic bound with the indicated comparison function: `(fun ν : ℂ => (π*ν/2)^(1/2:ℂ)*exp
(ν*angerMu lam)*angerA (-ν) (lam*ν)-∑ k ∈ Finset.range N, pochhammer (1/2) k*angerScaledB lam k/ν^k)
=O[sector (π/2-δ)] (fun ν : ℂ => ν^(-(N:ℤ)))`. -/
@[dlmf 11.11.E11]
theorem angerA_scaled_saddle {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < π/2) (N : ℕ) :
    (fun ν : ℂ => (π*ν/2)^(1/2:ℂ)*exp (ν*angerMu lam)*angerA (-ν) (lam*ν)-∑ k ∈ Finset.range N,
        pochhammer (1/2) k*angerScaledB lam k/ν^k) =O[sector (π/2-δ)]
            (fun ν : ℂ => ν^(-(N:ℤ))) := by
  obtain ⟨w, _, _, _, _, _, hFexp⟩ := exists_analytic_chart_angerScaledB h0 h1
  have hangle : sector (π / 2 - δ) ≤ sectorAtTop (Real.sin δ) := by
    apply inf_le_inf le_rfl
    apply principal_mono.mpr
    intro z hz
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (by linarith [Real.pi_pos] : π / 2 - δ ≤ π) hz.2
    rw [Real.cos_abs, Real.cos_pi_div_two_sub] at hcos
    calc
      Real.sin δ * ‖z‖ ≤ Real.cos z.arg * ‖z‖ :=
        mul_le_mul_of_nonneg_right hcos (norm_nonneg z)
      _ = z.re := by rw [mul_comm, Complex.norm_mul_cos_arg]
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have hN := (hFexp (Real.sin δ) hsin N).mono hangle
  refine hN.congr' ?_ ?_
  · exact Eventually.of_forall fun ν => by
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [Complex.cpow_neg, Complex.cpow_natCast, smul_eq_mul, div_eq_mul_inv]
      ring
  · exact Eventually.of_forall fun ν => by
      simp only [Complex.cpow_neg, Complex.cpow_natCast, zpow_neg, zpow_natCast]



/-- Identity under the stated parameter and domain assumptions: `angerScaledB lam 0 =
(1-lam^2:ℂ)^(-1/4:ℂ) ∧ angerScaledB lam 1 = (2+3*lam^2:ℂ)/(12*(1-lam^2:ℂ)^(7/4:ℂ)) ∧
angerScaledB lam 2 = (4+300*lam^2+81*lam^4:ℂ)/(864*(1-lam^2:ℂ)^(13/4:ℂ))`. -/
@[dlmf 11.11.E13]
theorem angerScaledB_initial {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    angerScaledB lam 0 = (1-lam^2:ℂ)^(-1/4:ℂ) ∧ angerScaledB lam 1 =
        (2+3*lam^2:ℂ)/(12*(1-lam^2:ℂ)^(7/4:ℂ)) ∧ angerScaledB lam 2 =
        (4+300*lam^2+81*lam^4:ℂ)/(864*(1-lam^2:ℂ)^(13/4:ℂ)) := by
  obtain ⟨w, hwan, hw0, hwd, hwphase, hcoeff, _⟩ := exists_analytic_chart_angerScaledB h0 h1
  let d := Real.sqrt (1 - lam ^ 2)
  let h := 1 / Real.sqrt (d / 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hseries : ∃ P S : ℝ⟦X⟧, constantCoeff S = 0 ∧ P.subst S = X ^ 2 ∧
      coeff 0 P = 0 ∧ coeff 1 P = 0 ∧ coeff 2 P = d / 2 ∧
      coeff 3 P = 1 / 6 ∧ coeff 4 P = d / 24 ∧ coeff 5 P = 1 / 120 ∧
      coeff 6 P = d / 720 ∧ ∀ n, coeff n S = iteratedDeriv n w 0 / (n ! : ℝ) := by
    let C : ℝ⟦X⟧ := mk (fun n => iteratedDeriv n Real.cosh 0 / (n ! : ℝ))
    let Sh : ℝ⟦X⟧ := mk (fun n => iteratedDeriv n Real.sinh 0 / (n ! : ℝ))
    let S : ℝ⟦X⟧ := mk (fun n => iteratedDeriv n w 0 / (n ! : ℝ))
    let P := PowerSeries.C d * (C - 1) + Sh - X
    have hw : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    have hC : HasAsymptoticPowerSeries (𝓝 (0 : ℝ)) (fun x => x) C Real.cosh := by
      simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, C] using
        hasAsymptoticPowerSeries_of_hasFPowerSeriesAt
          (Real.analyticAt_cosh (x := (0 : ℝ))).hasFPowerSeriesAt
    have hSh : HasAsymptoticPowerSeries (𝓝 (0 : ℝ)) (fun x => x) Sh Real.sinh := by
      simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, Sh] using
        hasAsymptoticPowerSeries_of_hasFPowerSeriesAt
          (Real.analyticAt_sinh (x := (0 : ℝ))).hasFPowerSeriesAt
    have hS : HasAsymptoticPowerSeries (𝓝 (0 : ℝ)) (fun x => x) S w := by
      simpa only [sub_zero, FormalMultilinearSeries.coeff_ofScalars, S] using
        hasAsymptoticPowerSeries_of_hasFPowerSeriesAt hwan.hasFPowerSeriesAt
    have hS0 : constantCoeff S = 0 := by
      simp only [← coeff_zero_eq_constantCoeff_apply, S, coeff_mk, iteratedDeriv_zero,
        hw0, zero_div]
    have hP : HasAsymptoticPowerSeries (𝓝 (0 : ℝ)) (fun x => x) P
        (fun x => d * (Real.cosh x - 1) + Real.sinh x - x) := by
      exact (((hC.sub (hasAsymptoticPowerSeries_const hw 1)).const_mul hw d).add hSh).sub
        (hasAsymptoticPowerSeries_var hw)
    have hcomp := hP.comp (by simpa only [hw0] using hwan.continuousAt.tendsto) hw hS0 hS
    have hpow := (hasAsymptoticPowerSeries_var hw).pow hw 2
    have hPS : P.subst S = X ^ 2 := by
      apply HasAsymptoticPowerSeries.unique hw _ (hcomp.congr' hwphase) hpow
      exact (frequently_mem_iff_neBot.mpr (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))).mono
        (fun x hx => hx)
    refine ⟨P, S, hS0, hPS, ?_⟩
    dsimp only [P]
    norm_num [map_sub, map_add, coeff_C_mul, C, Sh, coeff_mk, Real.iteratedDeriv_add_one_cosh,
      Real.iteratedDeriv_add_one_sinh, iteratedDeriv_zero, Real.cosh_zero, Real.sinh_zero,
      coeff_one, coeff_X, S, div_eq_mul_inv]
  obtain ⟨P, S, hS0, hPS, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hcoeffS⟩ := hseries
  have hS1 : coeff 1 S = h := by rw [hcoeffS]; simpa only [iteratedDeriv_one,
    Nat.factorial_one, Nat.cast_one, div_one] using hwd.deriv
  have hjet := coeff_two_three_four_five_of_subst_eq_X_sq hS0 hS1
    hP0 hP1 hP2 hP3 hP4 hP5 hP6 hPS
  have h3 := hjet.2.1
  have h5 := hjet.2.2.2
  rw [hcoeffS] at h3 h5
  norm_num at h3 h5
  have hderivs : iteratedDeriv 3 w 0 / 2 = (5 - 3 * d ^ 2) * h ^ 3 / (24 * d ^ 2) ∧
      iteratedDeriv 5 w 0 / 24 =
        (385 - 462 * d ^ 2 + 81 * d ^ 4) * h ^ 5 / (3456 * d ^ 4) := by
    constructor
    · linear_combination (norm := field_simp [hd.ne']) 3 * h3
      ring
    · linear_combination (norm := field_simp [hd.ne']) 5 * h5
      ring
  have halgebra : ((h : ℝ) : ℂ) / Real.sqrt 2 = (1 - lam ^ 2 : ℂ) ^ (-1 / 4 : ℂ) ∧
      (((5 - 3 * d ^ 2) * h ^ 3 / (24 * d ^ 2) : ℝ) : ℂ) / Real.sqrt 2 =
        (2 + 3 * lam ^ 2 : ℂ) / (12 * (1 - lam ^ 2 : ℂ) ^ (7 / 4 : ℂ)) ∧
      (((385 - 462 * d ^ 2 + 81 * d ^ 4) * h ^ 5 / (3456 * d ^ 4) : ℝ) : ℂ) /
        Real.sqrt 2 = (4 + 300 * lam ^ 2 + 81 * lam ^ 4 : ℂ) /
          (864 * (1 - lam ^ 2 : ℂ) ^ (13 / 4 : ℂ)) := by
    dsimp only [h, d]
    let A := 1 - lam ^ 2
    have hA : 0 < A := by dsimp only [A]; nlinarith
    let d := Real.sqrt A
    let s := Real.sqrt d
    have hd : 0 < d := Real.sqrt_pos.mpr hA
    have hs : 0 < s := Real.sqrt_pos.mpr hd
    have hd2 : d ^ 2 = A := Real.sq_sqrt hA.le
    have hs2 : s ^ 2 = d := Real.sq_sqrt hd.le
    have hquarter : (A : ℂ) ^ (1 / 4 : ℂ) = (s : ℂ) := by
      have hreal : A ^ (1 / 4 : ℝ) = s := by
        dsimp only [s, d]
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hA.le]
        norm_num
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, hreal] using
        (Complex.ofReal_cpow hA.le (1 / 4 : ℝ)).symm
    have hhalf : (A : ℂ) ^ (1 / 2 : ℂ) = (d : ℂ) := by
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        ← Real.sqrt_eq_rpow, d] using (Complex.ofReal_cpow hA.le (1 / 2 : ℝ)).symm
    have h7 : (A : ℂ) ^ (7 / 4 : ℂ) = (d : ℂ) ^ 3 * s := by
      rw [show (7 / 4 : ℂ) = (1 / 2) * 3 + 1 / 4 by norm_num,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hA.ne'),
        Complex.cpow_mul_ofNat, hhalf, hquarter]
    have hbase : (1 - (lam : ℂ) ^ 2) = (A : ℂ) := by dsimp only [A]; push_cast; rfl
    have h13 : (A : ℂ) ^ (13 / 4 : ℂ) = (d : ℂ) ^ 6 * s := by
      rw [show (13 / 4 : ℂ) = (1 / 2) * 6 + 1 / 4 by norm_num,
        Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hA.ne'),
        Complex.cpow_mul_ofNat, hhalf, hquarter]
    have hneg : (A : ℂ) ^ (-1 / 4 : ℂ) = (s : ℂ)⁻¹ := by
      rw [show (-1 / 4 : ℂ) = -(1 / 4) by ring, Complex.cpow_neg, hquarter]
    rw [hbase, h7, h13, hneg]
    have hroot : Real.sqrt (d / 2) = s / Real.sqrt 2 := Real.sqrt_div hd.le 2
    constructor
    · have hr : (1 / Real.sqrt (d / 2)) / Real.sqrt 2 = 1 / s := by
        rw [hroot]
        field_simp
      simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_inv, one_div, A, d] using
        congrArg Complex.ofReal hr
    constructor
    · have hr : ((5 - 3 * d ^ 2) * (1 / Real.sqrt (d / 2)) ^ 3 / (24 * d ^ 2)) /
          Real.sqrt 2 = (2 + 3 * lam ^ 2) / (12 * d ^ 3 * s) := by
        rw [hroot]
        field_simp [hd.ne', hs.ne', Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]
        ring_nf
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs2]
        dsimp only [A] at hd2
        linear_combination -72 * d * hd2
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, A, d, mul_assoc] using
          congrArg Complex.ofReal hr
    · have hr : ((385 - 462 * d ^ 2 + 81 * d ^ 4) *
          (1 / Real.sqrt (d / 2)) ^ 5 / (3456 * d ^ 4)) / Real.sqrt 2 =
          (4 + 300 * lam ^ 2 + 81 * lam ^ 4) / (864 * d ^ 6 * s) := by
        rw [hroot]
        field_simp [hd.ne', hs.ne', Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]
        ring_nf
        have hl2 : lam ^ 2 = 1 - d ^ 2 := by dsimp only [A] at hd2; linarith
        rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2,
          show lam ^ 4 = (lam ^ 2) ^ 2 by ring, hl2]
        ring
      simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat, A, d, mul_assoc] using
          congrArg Complex.ofReal hr

  constructor
  · have hb : angerScaledB lam 0 = (h : ℂ) / Real.sqrt 2 := by
      simpa only [Nat.mul_zero, zero_add, iteratedDeriv_one, hwd.deriv,
        Nat.factorial_zero, Nat.cast_one, div_one] using hcoeff 0
    exact hb.trans halgebra.1
  constructor
  · have hb : angerScaledB lam 1 = ((iteratedDeriv 3 w 0 / 2 : ℝ) : ℂ) /
        Real.sqrt 2 := hcoeff 1
    rw [hderivs.1] at hb
    exact hb.trans halgebra.2.1
  · have hb : angerScaledB lam 2 = ((iteratedDeriv 5 w 0 / 24 : ℝ) : ℂ) /
        Real.sqrt 2 := hcoeff 2
    rw [hderivs.2] at hb
    exact hb.trans halgebra.2.2



end DLMF.Struve
