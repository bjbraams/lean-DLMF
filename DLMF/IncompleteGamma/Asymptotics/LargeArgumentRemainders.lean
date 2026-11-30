/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Gamma.ComplexBinet
public import DLMF.IncompleteGamma.Basic.Definitions
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Algebra.Polynomial.Derivative
import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.ExpIntegralAsymptotics
import DLMF.IncompleteGamma.RealIntegrals
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.IncompleteGamma.Regularized
import DLMF.Statistical.IncompleteGamma
import DLMF.Confluent.IncompleteGamma
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Large-argument and large-parameter incomplete Gamma expansions (DLMF §8.11(i)–(ii))

The large-argument expansion of `Γ(a, z)` with its remainder, and the large-parameter series of
`γ(a, z)`.

## Main definitions

* `incGammaAsymptoticCoeff`, `incGammaAsymptoticRemainder`: the coefficients and the remainder
  of the large-argument expansion, DLMF 8.11.1–8.11.2.
* `incGammaLambdaPolynomial`: the polynomials `b_k(λ)` of DLMF 8.11.9.

## Main results

* `upperIncompleteGamma_log_asymptotic`: the large-`z` expansion of `Γ(a, z)`, DLMF 8.11.3, with
  the real remainder bound `incGammaAsymptoticRemainder_real_bound` (§8.11(i)).
* `lowerIncompleteGamma_large_parameter_hasSum`, `lowerIncompleteGamma_large_parameter_asymptotic`:
  DLMF 8.11.4.
* `regularizedGamma_large_parameter_equivalent`: DLMF 8.11.5.

-/

public noncomputable section

open Complex
open Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

open DLMF.Core

namespace DLMF.Confluent

open DLMF.Statistical

/-- Falling-factorial incomplete-Gamma coefficients. -/
@[expose,
  dlmf 8.11.E1]
def incGammaAsymptoticCoeff (a : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ)^k*pochhammer (1-a) k

/-- Normalized finite upper-Gamma remainder on the logarithmic plane. -/
@[expose,
  dlmf 8.11.E2]
def incGammaAsymptoticRemainder (a : ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  exp ((1-a)*w+exp w)*upperIncompleteGammaOnLog a w-∑ k ∈ Finset.range N,
      incGammaAsymptoticCoeff a k*exp (-(k : ℂ)*w)

/-- DLMF 8.11.3: for every complex `a`, as `z = e^w → ∞` in `|ph z| ≤ 3π/2 - δ`,
`Γ(a, z) ∼ z^{a-1} e^{-z} ∑_k u_k z^{-k}` with `u_k = incGammaAsymptoticCoeff a k = (a-1)⋯(a-k)`,
`Γ(a, ·)` continued along the logarithmic plane. -/
@[dlmf 8.11.E3]
theorem upperIncompleteGamma_log_asymptotic (a : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 3*π/2) :
    HasAsymptoticExpansion (logSector (3*π/2-δ)) (fun k w => exp ((a-1-k)*w-exp w))
        (incGammaAsymptoticCoeff a) (fun w => upperIncompleteGammaOnLog a w) := by
  have h := (expIntegralE_log_sector_asymptotic (1-a) hδ hδ1).smul_left (fun w => exp (a*w))
  have hφ : (fun (k : ℕ) (w : ℂ) => exp (a*w) * exp (-exp w-(k+1 : ℂ)*w)) =
      fun (k : ℕ) w => exp ((a-1-k)*w-exp w) := by
    funext k w; rw [← Complex.exp_add]; congr 1; ring
  have hf : (fun w => exp (a*w) • genExpIntEOnLog (1-a) w) = fun w =>
      upperIncompleteGammaOnLog a w := by
    funext w
    rw [smul_eq_mul, genExpIntEOnLog, show (1:ℂ) - (1 - a) = a by ring, ← mul_assoc,
      ← Complex.exp_add, show a*w + (1-a-1)*w = 0 by ring, Complex.exp_zero, one_mul]
  rw [hφ, hf] at h
  exact h

/-- The signed next-term real bound in DLMF §8.11(i). -/
theorem incGammaAsymptoticRemainder_real_bound {a x : ℝ} (hx : 0 < x) {N : ℕ} (hN : a-1 ≤ N) :
    ‖incGammaAsymptoticRemainder a N (Real.log x)‖ ≤ ‖incGammaAsymptoticCoeff a N/(x : ℂ)^N‖ ∧ 0 ≤
        (incGammaAsymptoticRemainder a N (Real.log x)).re*(incGammaAsymptoticCoeff a
        N/(x : ℂ)^N).re := by
  have hx0 : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  set θ : ℝ := x^((N:ℝ)+1-a)*Real.exp x*(upperIncompleteGamma ((a-N:ℝ):ℂ) x).re
  have hθ0 : 0 < θ := by
    have := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_pos (a := a-N) hx
        (IncompleteGammaRealIntegrals.integrableOn_rpow_exp_of_le_one (by linarith) hx)
    positivity
  have hθ1 : θ ≤ 1 := by
    have hle := IncompleteGammaRealIntegrals.upperIncompleteGamma_re_le (a := a-N) (by linarith) hx
    calc θ ≤ x^((N:ℝ)+1-a)*Real.exp x*(x^(a-N-1)*Real.exp (-x)) := by
          simp only [θ]; gcongr
      _ = 1 := by
        rw [show x^((N:ℝ)+1-a)*Real.exp x*(x^(a-N-1)*Real.exp (-x)) =
          (x^((N:ℝ)+1-a)*x^(a-N-1))*(Real.exp x*Real.exp (-x)) by ring,
          ← Real.rpow_add hx, ← Real.exp_add]; ring_nf; simp
  have hlog : upperIncompleteGammaOnLog a (Real.log x) = upperIncompleteGamma a x := by
    rw [DLMF.Confluent.upperIncompleteGammaOnLog_eq_upperIncompleteGamma a
        (by simpa using Real.pi_pos)
        (by simpa using Real.pi_pos.le),
      ← ofReal_exp, Real.exp_log hx]
  have hR : incGammaAsymptoticRemainder a N (Real.log x) =
      incGammaAsymptoticCoeff a N/(x : ℂ)^N*θ := by
    set X : ℂ := (x:ℂ)
    have hE : exp ((1-(a:ℂ))*(Real.log x : ℂ)+exp (Real.log x : ℂ)) = X^(1-(a:ℂ))*exp X := by
      rw [← ofReal_exp, Real.exp_log hx, ofReal_log hx.le, Complex.exp_add, cpow_def_of_ne_zero hx0,
        mul_comm (log X)]
    have hk : ∀ k : ℕ, exp (-(k:ℂ)*(Real.log x : ℂ)) = X^(-(k:ℂ)) := by
      intro k; rw [ofReal_log hx.le, cpow_def_of_ne_zero hx0, mul_comm]
    have hU := IncompleteGammaRealIntegrals.upperIncompleteGamma_expansion (a:ℂ) hx0 N
    have hθc : ((θ:ℝ):ℂ) = X^((N:ℂ)+1-a)*exp X*upperIncompleteGamma ((a-N:ℝ):ℂ) x := by
      simp only [θ]
      conv_rhs => rw [IncompleteGammaRealIntegrals.upperIncompleteGamma_ofReal_re (a-N) hx]
      push_cast
      rw [ofReal_cpow hx.le]; push_cast; simp only [X]
    have hsum : ∀ k ∈ Finset.range N,
        X^(1-(a:ℂ))*exp X*((-1:ℂ)^k*pochhammer (1-a) k*(X^((a:ℂ)-1-k)*exp (-X))) =
        incGammaAsymptoticCoeff a k*X^(-(k:ℂ)) := by
      intro k _
      have he : exp X*exp (-X) = 1 := by rw [← Complex.exp_add]; simp
      have hc : X^(1-(a:ℂ))*X^((a:ℂ)-1-k) = X^(-(k:ℂ)) := by
        rw [← cpow_add _ _ hx0]; ring_nf
      rw [incGammaAsymptoticCoeff]
      linear_combination ((-1:ℂ)^k*pochhammer (1-a) k)*(X^(1-(a:ℂ))*X^((a:ℂ)-1-k))*he +
        ((-1:ℂ)^k*pochhammer (1-a) k)*hc
    have hpow : X^(1-(a:ℂ)) = X^((N:ℂ)+1-a)*(X^N)⁻¹ := by
      rw [← cpow_natCast, ← cpow_neg, ← cpow_add _ _ hx0]; ring_nf
    unfold incGammaAsymptoticRemainder
    rw [hE, hlog, hU, mul_add, Finset.mul_sum, Finset.sum_congr rfl hsum]
    simp_rw [hk]
    rw [hθc, hpow, incGammaAsymptoticCoeff]
    push_cast
    simp only [X]
    ring
  rw [hR]
  constructor
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0]
    exact mul_le_of_le_one_right (norm_nonneg _) hθ1
  · rw [re_mul_ofReal]; nlinarith [sq_nonneg (incGammaAsymptoticCoeff a N/(x : ℂ)^N).re]

/-- The series with terms `(fun k : ℕ => z^a*exp (-z)*z^k/pochhammer a (k+1))` converges to
`(lowerIncompleteGamma a z)`. -/
@[dlmf 8.11.E4]
theorem lowerIncompleteGamma_large_parameter_hasSum {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    HasSum (fun k : ℕ => z^a*exp (-z)*z^k/pochhammer a (k+1)) (lowerIncompleteGamma a z) := by
  have hs := (tricomiIncompleteGamma_hasSum_exponential a z).mul_left (Gamma a*z^a)
  have he : Gamma a*z^a*tricomiIncompleteGamma a z=lowerIncompleteGamma a z := by
    rw [(tricomiIncompleteGamma_regularized_pair a z).2,lowerIncompleteGamma_eq_regularized ha]
    ring
  rw [he] at hs
  refine hs.congr_fun fun k => ?_
  have hg := Gamma_add_nat_div_Gamma_eq (n:=k+1) a ha
  rw [← pochhammer,div_eq_iff (Gamma_ne_zero ha)] at hg
  rw [show a+(k:ℂ)+1=a+((k+1:ℕ):ℂ) by push_cast; ring,hg]
  field_simp [Gamma_ne_zero ha]

/-- In the sector `|arg a| ≤ π - δ`, every shift `a + m` with `m ≥ 0` keeps a fixed fraction
of the modulus: `sin δ · ‖a‖ ≤ ‖a + m‖`. -/
theorem sin_mul_norm_le_norm_add_of_abs_arg_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < π) {a : ℂ}
    (harg : |arg a| ≤ π - δ) {m : ℝ} (hm : 0 ≤ m) :
    Real.sin δ * ‖a‖ ≤ ‖a + m‖ := by
  have hs : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le hδ1.le
  have hcos : -Real.cos δ ≤ Real.cos (arg a) := by
    rw [← Real.cos_abs (arg a), ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) harg
  have hre : a.re = ‖a‖ * Real.cos (arg a) := (Complex.norm_mul_cos_arg a).symm
  have hn : ‖a‖^2 = a.re^2 + a.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn' : ‖a + m‖^2 = (a.re + m)^2 + a.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsc := Real.sin_sq_add_cos_sq δ
  have h0 : 0 ≤ ‖a‖ := norm_nonneg _
  have hre' : -(‖a‖ * Real.cos δ) ≤ a.re := by rw [hre]; nlinarith
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mul_pow, hn', hn]
  nlinarith [sq_nonneg (‖a‖ * Real.cos δ - m),
      mul_nonneg hm (by linarith : 0 ≤ a.re + ‖a‖ * Real.cos δ)]

/-- Pochhammer lower bound in the sector: `(sin δ · ‖a‖)^k ≤ ‖(a + m)_k‖` for `m ≥ 0`. -/
theorem pow_le_norm_pochhammer_of_abs_arg_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < π) {a : ℂ}
    (harg : |arg a| ≤ π - δ) {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    (Real.sin δ * ‖a‖)^k ≤ ‖pochhammer (a + m) k‖ := by
  have hs : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ.le hδ1.le
  induction k with
  | zero => simp [pochhammer_zero]
  | succ k ih =>
    rw [pochhammer_succ, norm_mul, pow_succ]
    have h := sin_mul_norm_le_norm_add_of_abs_arg_le hδ hδ1 harg (m := m + k) (by positivity)
    rw [show a + ((m + k : ℝ) : ℂ) = a + m + k by push_cast; ring] at h
    exact mul_le_mul ih h (by positivity) (norm_nonneg _)

/-- Formula under the stated hypotheses: `IsBigO (sector (π-δ)) (fun a => lowerIncompleteGamma a
z-z^a*exp (-z)*∑ k ∈ Finset.range N, z^k/pochhammer a (k+1)) (fun a => z^a*exp (-z)*z^N/pochhammer a
(N+1))`. -/
@[dlmf 8.11.E4]
theorem lowerIncompleteGamma_large_parameter_asymptotic {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < π) (N : ℕ) :
    IsBigO (sector (π-δ))
        (fun a => lowerIncompleteGamma a z-z^a*exp (-z)*∑ k ∈ Finset.range N,
            z^k/pochhammer a (k+1))
        (fun a => z^a*exp (-z)*z^N/pochhammer a (N+1)) := by
  set c := Real.sin δ with hc
  have hc0 : 0 < c := Real.sin_pos_of_pos_of_lt_pi hδ hδ1
  have hev : ∀ᶠ a in sector (π-δ), 2*‖z‖/c ≤ ‖a‖ ∧ a ≠ 0 ∧ |arg a| ≤ π-δ := by
    have h1 : ∀ᶠ a in sector (π-δ), 2*‖z‖/c ≤ ‖a‖ :=
      ((eventually_ge_atTop (2*‖z‖/c)).comap norm).filter_mono inf_le_left
    have h2 : ∀ᶠ a in sector (π-δ), a ≠ 0 ∧ |arg a| ≤ π-δ :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [h1, h2] with a ha1 ha2 using ⟨ha1, ha2⟩
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hev] with a ⟨hR, ha0, harg⟩
  have hnp : ∀ n : ℕ, a ≠ -n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h | h
    · exact ha0 (by simp [hn, h])
    · have : arg a = π := by
        rw [hn, show -(n:ℂ) = ((-(n:ℝ) : ℝ) : ℂ) by push_cast; ring]
        have hn0 : (0:ℝ) < n := by exact_mod_cast h
        exact Complex.arg_ofReal_of_neg (by linarith)
      rw [this, abs_of_pos Real.pi_pos] at harg
      linarith
  set B : ℂ := z^a*exp (-z)*z^N/pochhammer a (N+1) with hB
  have hs := lowerIncompleteGamma_large_parameter_hasSum hnp z
  have htail := (hasSum_nat_add_iff' N).mpr hs
  have hterm : ∀ k : ℕ, z^a*exp (-z)*z^(k+N)/pochhammer a (k+N+1) = B *
      (z^k/pochhammer (a+((N+1:ℕ):ℝ)) k) := by
    intro k
    rw [show k+N+1 = (N+1)+k by ring, pochhammer_add, hB]
    push_cast
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, pow_add]
    ring
  simp only [hterm] at htail
  clear_value B
  have hbound : ∀ k : ℕ, ‖B * (z^k/pochhammer (a+((N+1:ℕ):ℝ)) k)‖ ≤ ‖B‖ * (1/2)^k := by
    intro k
    rw [norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hp := pow_le_norm_pochhammer_of_abs_arg_le hδ hδ1 harg (m := ((N+1:ℕ):ℝ)) (by positivity) k
    have hca : 2*‖z‖ ≤ c*‖a‖ := by
      rw [div_le_iff₀ hc0] at hR; linarith
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpos : 0 < (c*‖a‖)^k := pow_pos (by nlinarith) k
    rw [div_le_iff₀ (lt_of_lt_of_le hpos hp)]
    calc ‖z‖^k = (1/2)^k * (2*‖z‖)^k := by rw [← mul_pow]; ring_nf
      _ ≤ (1/2)^k * (c*‖a‖)^k := by gcongr
      _ ≤ (1/2)^k * ‖pochhammer (a+((N+1:ℕ):ℝ)) k‖ := by gcongr
  have hgeom : HasSum (fun k : ℕ => ‖B‖ * (1/2:ℝ)^k) (‖B‖ * 2) := by
    have := (hasSum_geometric_two).mul_left ‖B‖
    simpa [one_div] using this
  have hle := htail.norm_le_of_bounded hgeom hbound
  rw [Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range N, z^a*exp (-z)*(z^k/pochhammer a (k+1)) =
      ∑ k ∈ Finset.range N, z^a*exp (-z)*z^k/pochhammer a (k+1) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  linarith

namespace IncompleteGammaAsymptotics

/-- On the logarithmic sector, `exp` maps into the principal sector. -/
theorem tendsto_exp_logSector {α : ℝ} (hα : α < π) :
    Tendsto exp (logSector α) (sector α) := by
  refine tendsto_inf.mpr ⟨?_, ?_⟩
  · rw [tendsto_comap_iff]
    have : (norm ∘ exp : ℂ → ℝ) = fun w : ℂ => Real.exp w.re := by
      funext w; simp [Complex.norm_exp]
    rw [this]
    exact tendsto_comap.mono_left inf_le_left
  · rw [tendsto_principal]
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    have hw' : |w.im| ≤ α := hw
    refine ⟨Complex.exp_ne_zero w, ?_⟩
    have h1 : -π < w.im := by linarith [neg_abs_le w.im]
    have h2 : w.im ≤ π := by linarith [le_abs_self w.im]
    rw [← Complex.log_im, Complex.log_exp h1 h2]
    exact hw'

/-- Points of a sector of half-angle `π - δ` are not nonpositive integers. -/
theorem ne_neg_nat {δ : ℝ} (hδ : 0 < δ) {a : ℂ} (ha0 : a ≠ 0) (harg : |arg a| ≤ π-δ) (n : ℕ) :
    a ≠ -n := by
  intro hn
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ha0 (by simp [hn, h])
  · have : arg a = π := by
      rw [hn, show -(n:ℂ) = ((-(n:ℝ) : ℝ) : ℂ) by push_cast; ring]
      have hn0 : (0:ℝ) < n := by exact_mod_cast h
      exact Complex.arg_ofReal_of_neg (by linarith)
    rw [this, abs_of_pos Real.pi_pos] at harg
    linarith

/-- First half of 8.11.5 on the principal sector. -/
theorem regularizedGamma_equiv_sector {z : ℂ} (hz : z ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < π) :
    IsEquivalent (sector (π-δ)) (fun a => regularizedGamma a z)
      (fun a => z^a*exp (-z)/Gamma (1+a)) := by
  have H := lowerIncompleteGamma_large_parameter_asymptotic hz hδ hδ1 1
  have hev : ∀ᶠ a in sector (π-δ), a ≠ 0 ∧ |arg a| ≤ π-δ :=
    mem_inf_of_right (mem_principal_self _)
  have hnorm : Tendsto (fun a : ℂ => ‖a‖) (sector (π-δ)) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hsmall : Tendsto (fun a : ℂ => z/(a+1)) (sector (π-δ)) (𝓝 0) := by
    have h2 : ∀ᶠ a in sector (π-δ), 2 ≤ ‖a‖ := hnorm.eventually_ge_atTop 2
    have hlim : Tendsto (fun a : ℂ => ‖z‖/(‖a‖-1)) (sector (π-δ)) (𝓝 0) := by
      have := (tendsto_atTop_add_const_right _ (-1) hnorm).inv_tendsto_atTop.const_mul ‖z‖
      simpa [div_eq_mul_inv, sub_eq_add_neg] using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [h2] with a ha
    rw [norm_div]
    have h1 : ‖a‖-1 ≤ ‖a+1‖ := by
      have := norm_sub_norm_le a (-1); simp at this; linarith [norm_add_le a 1, norm_sub_le a (-1)]
    gcongr
    linarith
  have hlo : (fun a => z^a*exp (-z)/Gamma (1+a) * (z/(a+1))) =o[sector (π-δ)]
      (fun a => z^a*exp (-z)/Gamma (1+a)) := by
    have := (isBigO_refl (fun a => z^a*exp (-z)/Gamma (1+a)) (sector (π-δ))).mul_isLittleO
      ((isLittleO_one_iff ℂ).mpr hsmall)
    simpa using this
  refine IsBigO.trans_isLittleO ?_ hlo
  have H2 := H.mul (isBigO_refl (fun a => (Gamma a)⁻¹) (sector (π-δ)))
  refine (H2.congr' ?_ ?_)
  · filter_upwards [hev] with a ⟨ha0, harg⟩
    have hnp := ne_neg_nat hδ ha0 harg
    simp only [Pi.sub_apply]
    rw [regularizedGamma_eq hnp, add_comm 1 a,
      Complex.Gamma_add_one a ha0]
    simp [pochhammer_one]
    field_simp
  · filter_upwards [hev] with a ⟨ha0, harg⟩
    have hnp := ne_neg_nat hδ ha0 harg
    have ha1 : a + 1 ≠ 0 := by simpa [add_eq_zero_iff_eq_neg] using hnp 1
    rw [add_comm 1 a, Complex.Gamma_add_one a ha0, show (1:ℕ)+1 = 2 by rfl]
    simp [pochhammer_succ, pochhammer_zero]
    field_simp

/-- Stirling's formula in the form used for 8.11.5. -/
theorem stirling_logSector {z : ℂ} (hz : z ≠ 0) {w : ℂ} (hw1 : -π < w.im) (hw2 : w.im < π) :
    z^(exp w)*exp (-z)/Gamma (1+exp w) =
      exp (exp w-z+exp w*(log z-w)-w/2)/Real.sqrt (2*π) * exp (-DLMF.Gamma.binetMu (exp w)) := by
  set a := exp w with ha
  have ha0 : a ≠ 0 := Complex.exp_ne_zero w
  have hlog : log a = w := Complex.log_exp hw1 hw2.le
  have hslit : a ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]; refine ⟨?_, ha0⟩
    rw [← Complex.log_im, hlog]; exact hw2.ne
  have hG : Gamma (1+a) = exp (w + DLMF.Gamma.binetExponent a) := by
    rw [add_comm, Complex.Gamma_add_one a ha0, DLMF.Gamma.Gamma_eq_exp_binetExponent hslit,
      Complex.exp_add, ha]
  have hsq : (Real.sqrt (2*π) : ℂ) = exp ((1/2)*log (2*π)) := by
    have h2 : (0:ℝ) < 2*π := by positivity
    rw [show (2*π : ℂ) = ((2*π : ℝ) : ℂ) by push_cast; ring, ← ofReal_log h2.le,
      show (1/2 : ℂ) * ((Real.log (2*π) : ℝ) : ℂ) =
          (((1/2) * Real.log (2*π) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2, mul_comm]
  rw [hG, hsq, cpow_def_of_ne_zero hz, DLMF.Gamma.binetExponent, hlog]
  simp only [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

/-- The Binet remainder tends to zero on the logarithmic sector. -/
theorem tendsto_binetMu_logSector {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < π) :
    Tendsto (fun w => DLMF.Gamma.binetMu (exp w)) (logSector (π-δ)) (𝓝 0) := by
  have hc : 0 < 1 - Real.cos δ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hδ1.le hδ
    rw [Real.cos_zero] at this
    linarith
  have hE : Tendsto (fun w : ℂ => Real.exp w.re) (logSector (π-δ)) atTop :=
    tendsto_comap.mono_left inf_le_left
  have hlim : Tendsto (fun w : ℂ => 1/(6*(Real.exp w.re*(1-Real.cos δ))))
      (logSector (π-δ)) (𝓝 0) := by
    have := ((hE.atTop_mul_const hc).const_mul_atTop (by norm_num : (0:ℝ) < 6)).inv_tendsto_atTop
    refine this.congr fun w => ?_
    simp only [Pi.inv_apply, one_div]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  have hw' : |w.im| ≤ π-δ := hw
  have h1 : -π < w.im := by linarith [neg_abs_le w.im]
  have h2 : w.im < π := by linarith [le_abs_self w.im]
  set a := exp w
  have ha0 : a ≠ 0 := Complex.exp_ne_zero w
  have harg : arg a = w.im := by rw [← Complex.log_im, Complex.log_exp h1 h2.le]
  have hslit : a ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg]; exact ⟨by rw [harg]; exact h2.ne, ha0⟩
  have hn : ‖a‖ = Real.exp w.re := Complex.norm_exp w
  have hre : -(‖a‖*Real.cos δ) ≤ a.re := by
    have hcos : -Real.cos δ ≤ Real.cos (arg a) := by
      rw [← Real.cos_abs (arg a), ← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (by rw [harg]; exact hw')
    rw [← Complex.norm_mul_cos_arg a]; nlinarith [norm_nonneg a]
  refine (DLMF.Gamma.norm_binetMu_le hslit).trans ?_
  rw [← hn]
  have hp : 0 < ‖a‖*(1-Real.cos δ) := mul_pos (norm_pos_iff.mpr ha0) hc
  gcongr
  linarith

end IncompleteGammaAsymptotics

open IncompleteGammaAsymptotics

/-- DLMF 8.11.5: for fixed `z ≠ 0`, as `a = e^w → ∞` in `|ph a| ≤ π - δ`,
`P(a, z) ∼ z^a e^{-z}/Γ(1+a) ∼ (2π)^{-1/2} e^{a - z} (z/a)^a a^{-1/2}`. -/
@[dlmf 8.11.E5]
theorem regularizedGamma_large_parameter_equivalent {z : ℂ} (hz : z ≠ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < π) :
    IsEquivalent (logSector (π-δ)) (fun w => regularizedGamma (exp w) z)
        (fun w => z^(exp w)*exp (-z)/Gamma (1+exp w)) ∧
        IsEquivalent (logSector (π-δ)) (fun w => regularizedGamma (exp w) z)
        (fun w => exp (exp w-z+exp w*(log z-w)-w/2)/Real.sqrt (2*π)) := by
  have h1 := (regularizedGamma_equiv_sector hz hδ hδ1).comp_tendsto
    (tendsto_exp_logSector (by linarith : π-δ < π))
  refine ⟨h1, h1.trans ?_⟩
  have hmu := tendsto_binetMu_logSector hδ hδ1
  have hexp : Tendsto (fun w => exp (-DLMF.Gamma.binetMu (exp w))) (logSector (π-δ)) (𝓝 1) := by
    have := (Complex.continuous_exp.tendsto (-0)).comp hmu.neg
    simpa [Function.comp_def] using this
  refine (isEquivalent_iff_exists_eq_mul.mpr ⟨_, hexp, ?_⟩)
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  have hw' : |w.im| ≤ π-δ := hw
  simp only [Function.comp, Pi.mul_apply]
  rw [stirling_logSector hz (by linarith [neg_abs_le w.im]) (by linarith [le_abs_self w.im])]
  ring

/-- Polynomials b_k(lam), defined by the differential recurrence 8.11.9. -/
@[expose,
  dlmf 8.11.E9]
def incGammaLambdaPolynomial : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => Polynomial.X*(1-Polynomial.X)*(incGammaLambdaPolynomial k).derivative+
      Polynomial.C (2*(k : ℂ)+1)*Polynomial.X*incGammaLambdaPolynomial k

/-- DLMF 8.11.8: the first polynomials of 8.11.6–8.11.7 are `b₀(λ) = 1`, `b₁(λ) = λ` and
`b₂(λ) = λ(2λ + 1)`. -/
@[dlmf 8.11.E8]
theorem incGammaLambdaPolynomial_initial  :
    incGammaLambdaPolynomial 0=1 ∧ incGammaLambdaPolynomial 1=Polynomial.X ∧
        incGammaLambdaPolynomial 2=Polynomial.X*(2*Polynomial.X+1) := by
  norm_num [incGammaLambdaPolynomial, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.C_ofNat]
  ring

namespace IncompleteGammaAsymptotics

/-- `1 - x s > 0` for `x < 1` and `s ∈ [0,1]`. -/
theorem one_sub_mul_pos {x s : ℝ} (hx : x < 1) (hs : s ∈ Icc (0:ℝ) 1) : 0 < 1 - x*s := by
  rcases le_or_gt x 0 with h | h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h hs.1]
  · nlinarith [mul_le_mul_of_nonneg_left hs.2 h.le]

/-- Real version of the polynomials `b_k` of 8.11.9. -/
@[expose]
noncomputable def coeffPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k+1 => Polynomial.X*(1-Polynomial.X)*(coeffPoly k).derivative +
      Polynomial.C (2*(k:ℝ)+1)*Polynomial.X*coeffPoly k

/-- `coeffPoly` complexifies to `incGammaLambdaPolynomial`. -/
theorem coeffPoly_map (k : ℕ) : (coeffPoly k).map (algebraMap ℝ ℂ) =
    incGammaLambdaPolynomial k := by
  induction k with
  | zero => simp [coeffPoly, incGammaLambdaPolynomial]
  | succ k ih =>
    rw [coeffPoly, incGammaLambdaPolynomial, ← ih]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Polynomial.derivative_map]
    simp

/-- `b_k(x)` at a real point. -/
theorem coeffPoly_eval (k : ℕ) (x : ℝ) :
    (incGammaLambdaPolynomial k).eval (x : ℂ) = (((coeffPoly k).eval x : ℝ) : ℂ) := by
  rw [← coeffPoly_map, Polynomial.eval_map, show (x:ℂ) = algebraMap ℝ ℂ x from rfl,
    Polynomial.eval₂_at_apply]
  rfl

/-- `v_k(y) = b_k(y)/(1-y)^{2k}`. -/
@[expose]
noncomputable def coeffRational (k : ℕ) (y : ℝ) : ℝ := (coeffPoly k).eval y / (1-y)^(2*k)

/-- `v_0 = 1`. -/
theorem coeffRational_zero (y : ℝ) : coeffRational 0 y = 1 := by simp [coeffRational, coeffPoly]

/-- The primitive `W_k(t) = b_k(λt)/(1-λt)^{2k+1}`. -/
@[expose]
noncomputable def ibpPrimitive (k : ℕ) (l t : ℝ) : ℝ := (coeffPoly k).eval (l*t) / (1-l*t)^(2*k+1)

/-- The derivative of `W_k`. -/
@[expose]
noncomputable def derivIbpPrimitive (k : ℕ) (l t : ℝ) : ℝ :=
  l*((coeffPoly k).derivative.eval (l*t)*(1-l*t) + (2*k+1)*(coeffPoly k).eval (l*t))/(1-l*t)^(2*k+2)

/-- `W_k` has derivative `W_k'` where `1 - λt ≠ 0`. -/
theorem hasDerivAt_ibpPrimitive (k : ℕ) {l t : ℝ} (h : 1 - l*t ≠ 0) :
    HasDerivAt (ibpPrimitive k l) (derivIbpPrimitive k l t) t := by
  have hP := ((coeffPoly k).hasDerivAt (l*t)).comp t ((hasDerivAt_id t).const_mul l)
  have hD := (((hasDerivAt_id t).const_mul l).const_sub 1).pow (2*k+1)
  have hq := hP.div hD (pow_ne_zero _ h)
  unfold ibpPrimitive
  convert hq using 1
  · funext s; simp [Function.comp_def]
  unfold derivIbpPrimitive
  simp only [id, mul_one, Function.comp_apply, Pi.pow_apply]
  rw [show 2*k+1-1 = 2*k by omega]
  field_simp
  push_cast
  ring

/-- `t W_k'(t) = v_{k+1}(λt)`. -/
theorem mul_W' (k : ℕ) (l t : ℝ) :
    t * derivIbpPrimitive k l t = coeffRational (k+1) (l*t) := by
  unfold derivIbpPrimitive coeffRational
  simp only [coeffPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
  rw [show 2*(k+1) = 2*k+2 by ring]
  field_simp

/-- The integrand `g(t) = t^{a-1} e^{λa(1-t)}` of `e^{λa} γ*`-type integrals. -/
@[expose]
noncomputable def powMulExpIntegrand (l : ℝ) (a : ℂ) (t : ℝ) : ℂ := (t:ℂ)^(a-1) * exp (l*a*(1-t))

/-- `H(t) = t^a e^{λa(1-t)}`. -/
@[expose]
noncomputable def powMulExp (l : ℝ) (a : ℂ) (t : ℝ) : ℂ := (t:ℂ)^a * exp (l*a*(1-t))

/-- `H' = a(1-λt) g` for `t > 0`. -/
theorem hasDerivAt_powMulExp (l : ℝ) (a : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powMulExp l a) (a*(1-l*t)*powMulExpIntegrand l a t) t := by
  have hslit : (t:ℂ) ∈ slitPlane := by simpa using ofReal_mem_slitPlane.mpr ht
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := a) hslit).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun s : ℝ => exp (l*a*(1-(s:ℂ)))) (exp (l*a*(1-t)) * (-(l*a))) t := by
    have := ((((hasDerivAt_id' (t:ℂ)).const_sub 1).const_mul ((l:ℂ)*a)).cexp).comp_ofReal
    convert this using 1; ring
  have h := h1.mul h2
  unfold powMulExp
  convert h using 1
  unfold powMulExpIntegrand
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [show (t:ℂ)^a = (t:ℂ)^(a-1) * t by
        have := cpow_add (a-1) 1 ht0; rwa [sub_add_cancel, cpow_one] at this]
  ring

/-- `W_k` is continuous on `[0,1]` for `λ < 1`. -/
theorem continuousOn_ibpPrimitive (k : ℕ) {l : ℝ} (hl : l < 1) :
    ContinuousOn (ibpPrimitive k l) (uIcc 0 1) := by
  unfold ibpPrimitive
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pow_ne_zero _ (one_sub_mul_pos hl hs).ne'

/-- `t ↦ v_k(λt)` is continuous on `[0,1]` for `λ < 1`. -/
theorem continuousOn_coeffRational (k : ℕ) {l : ℝ} (hl : l < 1) :
    ContinuousOn (fun s => coeffRational k (l*s)) (uIcc 0 1) := by
  unfold coeffRational
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pow_ne_zero _ (one_sub_mul_pos hl hs).ne'

/-- `W_k'` is continuous on `[0,1]` for `λ < 1`. -/
theorem continuousOn_W' (k : ℕ) {l : ℝ} (hl : l < 1) :
    ContinuousOn (derivIbpPrimitive k l) (uIcc 0 1) := by
  unfold derivIbpPrimitive
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pow_ne_zero _ (one_sub_mul_pos hl hs).ne'

/-- `g` is continuous for `Re a > 1`. -/
theorem continuous_powMulExpIntegrand (l : ℝ) {a : ℂ} (ha : 1 < a.re) : Continuous
    (powMulExpIntegrand l a) := by
  unfold powMulExpIntegrand
  refine Continuous.mul ?_ (by fun_prop)
  exact continuous_iff_continuousAt.mpr fun t =>
    (Complex.continuousAt_ofReal_cpow_const t (a-1) (Or.inl (by simp; linarith)))

/-- One complex integration by parts. -/
theorem ibp_complex (k : ℕ) {l : ℝ} (hl : l < 1) {a : ℂ} (ha : 1 < a.re) :
    ∫ t in (0:ℝ)..1, powMulExpIntegrand l a t * coeffRational k (l*t) =
      ibpPrimitive k l 1/a - 1/a * ∫ t in (0:ℝ)..1, powMulExpIntegrand l a t *
          coeffRational (k+1) (l*t) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
  have hgc := continuous_powMulExpIntegrand l ha
  have hHc : ContinuousOn (powMulExp l a) (uIcc 0 1) := by
    unfold powMulExp
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact (continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_ofReal_cpow_const t a (Or.inl (by linarith)))).continuousOn
  have hv : ContinuousOn (fun s : ℝ => ((ibpPrimitive k l s : ℝ) : ℂ)/a) (uIcc 0 1) :=
    ((continuous_ofReal.comp_continuousOn (continuousOn_ibpPrimitive k hl))).div_const _
  have hu' : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt (powMulExp l a)
      (a*(1-l*t)*powMulExpIntegrand l a t) t := fun t ht =>
          hasDerivAt_powMulExp l a (by simpa using ht.1)
  have hv' : ∀ t ∈ Ioo (min (0:ℝ) 1) (max 0 1),
      HasDerivAt (fun s : ℝ => ((ibpPrimitive k l s : ℝ) : ℂ)/a)
      (((derivIbpPrimitive k l t : ℝ) : ℂ)/a) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    exact ((hasDerivAt_ibpPrimitive k
        (one_sub_mul_pos hl ⟨ht.1.le, ht.2.le⟩).ne').ofReal_comp).div_const _
  have hi1 : IntervalIntegrable (fun t : ℝ => a*(1-l*t)*powMulExpIntegrand l a t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ =>
          a*(1-l*t)*powMulExpIntegrand l a t).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => ((derivIbpPrimitive k l t : ℝ) : ℂ)/a) volume 0 1 :=
    ((continuous_ofReal.comp_continuousOn (continuousOn_W' k hl)).div_const
        _).intervalIntegrable
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hHc hv hu' hv' hi1 hi2
  have hc1 : ∫ t in (0:ℝ)..1, powMulExp l a t * (((derivIbpPrimitive k l t : ℝ) : ℂ)/a) =
      (∫ t in (0:ℝ)..1, powMulExpIntegrand l a t * coeffRational (k+1) (l*t))/a := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [← mul_W']
    unfold powMulExp powMulExpIntegrand
    rcases eq_or_ne t 0 with h0 | h0
    · subst h0; simp [zero_cpow ha0]
    · have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast h0
      rw [show (t:ℂ)^a = (t:ℂ)^(a-1) * t by
        have := cpow_add (a-1) 1 ht0; rwa [sub_add_cancel, cpow_one] at this]
      push_cast; ring
  have hc2 : ∫ t in (0:ℝ)..1, a*(1-l*t)*powMulExpIntegrand l a t *
      (((ibpPrimitive k l t : ℝ) : ℂ)/a) =
      ∫ t in (0:ℝ)..1, powMulExpIntegrand l a t * coeffRational k (l*t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := (one_sub_mul_pos hl ht).ne'
    have h1' : (1:ℂ) - l*t ≠ 0 := by exact_mod_cast h1
    simp only [ibpPrimitive, coeffRational]
    push_cast
    field_simp
    ring
  rw [hc1, hc2] at H
  have hH1 : powMulExp l a 1 = 1 := by simp [powMulExp]
  have hH0 : powMulExp l a 0 = 0 := by simp [powMulExp, zero_cpow ha0]
  rw [hH1, hH0] at H
  field_simp at H ⊢
  linear_combination H

/-- Iterated complex integration by parts. -/
theorem ibp_iterate_complex {l : ℝ} (hl : l < 1) {a : ℂ} (ha : 1 < a.re) (N : ℕ) :
    ∫ t in (0:ℝ)..1, powMulExpIntegrand l a t =
      ∑ k ∈ Finset.range N, (-1)^k/a^(k+1) * (ibpPrimitive k l 1 : ℂ) +
        (-1)^N/a^N * ∫ t in (0:ℝ)..1, powMulExpIntegrand l a t * coeffRational N (l*t) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha; linarith
  induction N with
  | zero => simp [coeffRational_zero]
  | succ N ih =>
    rw [ih, ibp_complex N hl ha, Finset.sum_range_succ]
    ring

/-- `∫₀¹ e^{-c(1-t)} dt ≤ 1/c`. -/
theorem integral_exp_le {c : ℝ} (hc0 : 0 < c) :
    ∫ t in (0:ℝ)..1, Real.exp (-c*(1-t)) ≤ 1/c := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => Real.exp (-c*(1-s))/c)
      (Real.exp (-c*(1-s))) s := by
    intro s _
    have := ((Real.hasDerivAt_exp (-c*(1-s))).comp s
      (((hasDerivAt_id s).const_sub 1).const_mul (-c))).div_const c
    convert this using 1
    simp only [id, Function.comp_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-c*(1-s))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero]
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hc0]
  linarith [Real.exp_pos (-c*(1-0))]

/-- Pointwise bound `‖t^{a-1} e^{λa(1-t)}‖ ≤ e^{-(Re a(1-λ)-1)(1-t)}`. -/
theorem norm_powMulExpIntegrand_le {l : ℝ} {a : ℂ} (ha : 1 < a.re) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ‖powMulExpIntegrand l a t‖ ≤ Real.exp (-(a.re*(1-l)-1)*(1-t)) := by
  unfold powMulExpIntegrand
  rcases ht0.eq_or_lt with h | h
  · subst h
    have : a - 1 ≠ 0 := fun h' => by
      have := congrArg Complex.re h'; simp at this; linarith
    simp [zero_cpow this]; positivity
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h, Complex.norm_exp]
  have hre : (l * a * (1 - (t:ℂ))).re = l*a.re*(1-t) := by simp
  rw [hre, sub_re, one_re]
  have h1 : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have h2 : t^(a.re-1) ≤ Real.exp ((t-1)*(a.re-1)) := by
    rw [Real.exp_mul]; exact Real.rpow_le_rpow h.le h1 (by linarith)
  calc t^(a.re-1) * Real.exp (l*a.re*(1-t)) ≤ Real.exp ((t-1)*(a.re-1)) * Real.exp (l*a.re*(1-t)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(a.re*(1-l)-1)*(1-t)) := by rw [← Real.exp_add]; ring_nf

/-- Remainder bound for the complex integral. -/
theorem norm_integral_le {l : ℝ} (hl : l < 1) {a : ℂ} (ha : 1 < a.re) (ha2 : 2 ≤ a.re*(1-l))
    {N : ℕ} {K : ℝ} (hK : ∀ t ∈ Icc (0:ℝ) 1, |coeffRational N (l*t)| ≤ K) :
    ‖∫ t in (0:ℝ)..1, powMulExpIntegrand l a t * coeffRational N (l*t)‖ ≤ K * (2/(a.re*(1-l))) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0 ⟨le_rfl, zero_le_one⟩)
  set c := (a.re*(1-l))/2 with hc_def
  have hc : 0 < c := by linarith
  have hcont : ContinuousOn
      (fun t : ℝ => powMulExpIntegrand l a t * coeffRational N (l*t)) (uIcc 0 1) :=
    (continuous_powMulExpIntegrand l ha).continuousOn.mul
      (continuous_ofReal.comp_continuousOn (continuousOn_coeffRational N hl))
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  calc ∫ t in (0:ℝ)..1, ‖powMulExpIntegrand l a t * coeffRational N (l*t)‖
      ≤ ∫ t in (0:ℝ)..1, K * Real.exp (-c*(1-t)) := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont.norm.intervalIntegrable
          ((by fun_prop : Continuous fun t : ℝ => K *
                 Real.exp (-c*(1-t))).intervalIntegrable _ _) ?_
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        refine mul_le_mul (hK t ht) ((norm_powMulExpIntegrand_le ha ht.1 ht.2).trans ?_)
            (norm_nonneg _) hK0
        rw [Real.exp_le_exp]
        have : 0 ≤ 1 - t := by linarith [ht.2]
        nlinarith
    _ = K * ∫ t in (0:ℝ)..1, Real.exp (-c*(1-t)) := intervalIntegral.integral_const_mul _ _
    _ ≤ K * (1/c) := mul_le_mul_of_nonneg_left (integral_exp_le hc) hK0
    _ = K * (2/(a.re*(1-l))) := by rw [hc_def]; field_simp

end IncompleteGammaAsymptotics

end DLMF.Confluent

end
