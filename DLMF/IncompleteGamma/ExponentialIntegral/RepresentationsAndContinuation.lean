/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.IncompleteGamma.Basic.Definitions
public import DLMF.Confluent.Basic.ExponentialIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import DLMF.IncompleteGamma.SeriesRecurrences
import DLMF.IncompleteGamma.BoundsFractions
import DLMF.IncompleteGamma.IncrementSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMF.IncompleteGamma.SpecialValues
import DLMF.IncompleteGamma.ContinuedProperties
import DLMF.Statistical.IncompleteGamma
import DLMF.ExpIntegrals.AnalyticProperties
import DLMF.Confluent.ExpIntegral
import DLMF.Confluent.IncompleteGamma
import DLMF.Core.ImproperIntegrals
import DLMF.Confluent.IntegralRepresentations.EulerAndBessel
import DLMF.Confluent.IntegralRepresentations.EulerAndLaplace
import DLMF.Confluent.BasicProperties.IntegerParametersAndLimits
import DLMF.ExpIntegrals.Basic.Properties

/-!
# Generalized exponential integral: representations and continuation

For the generalized exponential integral `E_p(z)`, the series, derivatives,
continued fraction and logarithmic-plane continuation follow DLMF 8.19.2–8.19.18.
Complex powers use the stated principal or lifted logarithms.

## Main results

* `expIntegralE_horizontal_integral`.
* `expIntegralE_parameter_derivatives`.
* `expIntegralE_continuedFraction`.
* `genExpIntEOnLog_monodromy`.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core
open DLMF.Statistical

namespace DLMF.Confluent

open DLMF.Statistical

/-- The generalized exponential integral `E_p(z) = z^{p-1} Γ(1-p, z)` (DLMF 8.19.1) on the
logarithmic plane: at `z = e^w` with logarithm `w`, `E_p = e^{(p-1)w} Γ(1-p, e^w)`, where
`Γ(1-p, ·)` is continued to the sheet of `w` (`upperIncompleteGammaOnLog`). It is defined for
every complex `p`. -/
@[expose]
def genExpIntEOnLog (p w : ℂ) : ℂ :=
  exp ((p-1)*w)*upperIncompleteGammaOnLog (1-p) w

/-- The generalized exponential integral `expIntegralE p z` extended to `z = 0` by its limit
`E_p(0) = 1/(p - 1)`, valid for `Re p > 1` (DLMF 8.19.6). For `Re p ≤ 1` the value at `0` is the
same formula, which is not a limit there; `expIntegralE` itself keeps its totalized value at
`z = 0`. -/
@[expose]
def genExpIntEExtended (p z : ℂ) : ℂ :=
  if z=0 then 1/(p-1) else expIntegralE p z

/-- Horizontal-ray integral representation of the generalized exponential integral on the
principal slit plane. -/
@[dlmf 8.19.E2]
theorem expIntegralE_horizontal_integral (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasIntegralAtTop (fun t : ℝ => (z+t)^(-p)*exp (-(z+t))) 0 (z^(1-p)*expIntegralE p z) := by
  have h := (upperIncompleteGamma_horizontal_integral (1-p) hz).congr
    (g := fun t : ℝ => (z+t)^(-p)*exp (-(z+t))) fun t _ => by rw [show 1-p-1 = -p by ring]
  convert h using 1
  rw [expIntegralE, ← mul_assoc, ← cpow_add _ _ (slitPlane_ne_zero hz)]
  simp

/-- Laplace integral representation of the generalized exponential integral for arguments with
positive real part. -/
@[dlmf 8.19.E3]
theorem expIntegralE_laplace_complex (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    expIntegralE p z=∫ t : ℝ in Ioi 1, exp (-z*t)*(t : ℂ)^(-p) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (Or.inl hz)
  have hU := kummerU_laplace (a:=1) (b:=2-p) (z:=z) (by norm_num) hz
  simp only [Gamma_one, div_one, one_mul, sub_self, cpow_zero, mul_one,
    show (2-p:ℂ)-1-1 = -p by ring] at hU
  rw [expIntegralE_eq_exp_mul_kummerU p hz0, hU, ← integral_const_mul]
  have ht := setIntegral_Ioi_comp_add_right
    (fun s : ℝ => exp (-z*s)*(s:ℂ)^(-p)) 0 1
  simp only [zero_add] at ht
  rw [← ht]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  push_cast
  rw [show -z*((t:ℂ)+1) = -z + -z*t by ring, Complex.exp_add]
  rw [add_comm (1:ℂ) t]
  ring

/-- Stieltjes-type representation of the generalized exponential integral when both the order and
argument have positive real part. -/
@[dlmf 8.19.E4]
theorem expIntegralE_stieltjes {p z : ℂ} (hp : 0 < p.re) (hz : 0 < z.re) :
    expIntegralE p z=z^(p-1)*exp (-z)/Gamma
        p*(∫ t : ℝ in Ioi 0, (t : ℂ)^(p-1)*exp (-z*t)/(1+t)) := by
  rw [expIntegralE_eq_cpow_mul_kummerU, kummerU_laplace hp hz]
  have hI : (∫ t : ℝ in Ioi 0, exp (-z*t)*(t : ℂ)^(p-1)*(1+(t:ℂ))^(p-p-1)) =
      ∫ t : ℝ in Ioi 0, (t : ℂ)^(p-1)*exp (-z*t)/(1+t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [sub_self, zero_sub, cpow_neg_one]
    rw [div_eq_mul_inv]
    ring
  rw [hI]
  ring

/-- `z log z → 0` as `z → 0`, `z ≠ 0`, in `ℂ`. -/
theorem tendsto_mul_log_nhdsNE_zero :
    Tendsto (fun z : ℂ => z * log z) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc : Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + π * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Continuous (fun z : ℂ => |‖z‖ * Real.log ‖z‖| + π * ‖z‖) :=
      ((Real.continuous_mul_log.comp continuous_norm).abs).add
          (continuous_const.mul continuous_norm)
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_) hc
  rw [norm_mul]
  calc ‖z‖ * ‖log z‖ ≤ ‖z‖ * (|Real.log ‖z‖| + π) := by
        gcongr
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [log_re, log_im]
        gcongr
        exact abs_arg_le_pi z
    _ = _ := by rw [abs_mul, abs_norm]; ring

/-- For orders with real part greater than one, the generalized exponential integral extends
continuously to zero with value `1/(p-1)`. -/
@[dlmf 8.19.E6]
theorem genExpIntEExtended_zero {p : ℂ} (hp : 1 < p.re) :
    genExpIntEExtended p 0=1/(p-1) ∧ ContinuousAt (genExpIntEExtended p) 0 := by
  have hval : genExpIntEExtended p 0 = 1/(p-1) := by simp [genExpIntEExtended]
  refine ⟨hval, ?_⟩
  have hp1 : p - 1 ≠ 0 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hG : Gamma (1 - (2 - p)) / Gamma (1 - (2 - p) + 1) = 1/(p-1) := by
    have hG0 : Gamma (p - 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [show (1:ℂ) - (2 - p) = p - 1 by ring, Gamma_add_one _ hp1]
    field_simp
  have hU : Tendsto (fun z => kummerU 1 (2 - p) z) (𝓝[≠] 0) (𝓝 (1/(p-1))) := by
    rw [← hG, ← tendsto_sub_nhds_zero_iff]
    rw [show (1:ℂ) - (2 - p) + 1 = 1 - (2 - p) + 1 by ring]
    by_cases hb : (2 - p).re ≤ 0
    · by_cases hb0 : 2 - p = 0
      · have h := (isBigO_kummerU_at_zero_b_zero 1).trans_tendsto tendsto_mul_log_nhdsNE_zero
        rw [hb0]
        simpa using h
      · exact ((isBigO_kummerU_at_zero_re_nonpos 1 (2 - p) hb hb0).mono
            nhdsWithin_le_nhds).trans_tendsto
          ((continuous_id.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
    · push Not at hb
      refine (isBigO_kummerU_at_zero_re_zero_to_one 1 (2 - p) hb
          (by simp; linarith)).trans_tendsto ?_
      have hr : 0 < ((1 - (2 - p).re : ℝ) : ℂ).re := by simp; linarith
      have hc := (continuousAt_cpow_zero_of_re_pos hr).tendsto.comp
        ((continuous_id.prodMk continuous_const).tendsto (0 : ℂ))
      have h0 : (0 : ℂ) ^ (((1 - (2 - p).re : ℝ) : ℂ)) = 0 :=
        zero_cpow (fun h => by rw [h] at hr; simp at hr)
      simp only [Function.comp_def, id] at hc
      rw [h0] at hc
      exact_mod_cast hc.mono_left nhdsWithin_le_nhds
  have hE : Tendsto (genExpIntEExtended p) (𝓝[≠] 0) (𝓝 (1/(p-1))) := by
    have he : Tendsto (fun z : ℂ => exp (-z)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (continuous_neg.cexp.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ((he.mul hU).congr' ?_).trans (by rw [one_mul])
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 0 := hz
    simp only [genExpIntEExtended, hz', ↓reduceIte, expIntegralE_eq_exp_mul_kummerU p hz']
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hval]
  exact hE

/-- At integral orders at least two, express the generalized exponential integral using `E₁` and a
finite factorial sum. -/
@[dlmf 8.19.E7]
theorem expIntegralE_nat_finite {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    expIntegralE n z=(-z)^(n-1)/(n-1).factorial*expIntegralE 1 z+exp
        (-z)/(n-1).factorial*(∑ k ∈ Finset.range (n-1), ((n-k-2).factorial : ℂ)*(-z)^k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  have h := upperIncompleteGamma_neg_nat_finite (m+1) hz
  rw [show m+2-1 = m+1 by omega, expIntegralE]
  push_cast
  rw [show (1:ℂ)-(m+2) = -((m:ℂ)+1) by ring, show (m:ℂ)+2-1 = ((m+1:ℕ):ℂ) by push_cast; ring,
    cpow_natCast]
  push_cast at h
  rw [h]
  have hsum : (∑ k ∈ Finset.range (m+1), ((m+2-k-2).factorial : ℂ)*(-z)^k) =
      ∑ k ∈ Finset.range (m+1), (-1:ℂ)^(m+k)*(k.factorial : ℂ)*z^(m-k) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m-k, by omega⟩
    rw [show k+j+1-1-k = j by omega, show k+j+2-j-2 = k by omega, show k+j-k = j by omega,
      neg_pow, pow_add]
    have hk2 : ((-1:ℂ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination -(-1:ℂ)^j*(k.factorial:ℂ)*z^j*hk2
  have hterm : ∀ k ∈ Finset.range (m+1), z^(m+1)*((-1:ℂ)^(m+1)/((m+1).factorial : ℂ)*(exp (-z)*
      ((-1:ℂ)^k*(k.factorial:ℂ)/z^(k+1)))) =
      -(exp (-z)/((m+1).factorial : ℂ)*((-1:ℂ)^(m+k)*(k.factorial : ℂ)*z^(m-k))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m-k, by omega⟩
    rw [show k+j-k = j by omega]
    have hzk : z^(k+1) ≠ 0 := pow_ne_zero _ hz
    rw [show k+j+1 = j+(k+1) by ring, pow_add z, pow_add (-1:ℂ) j (k+1),
      show k+j+k = j+2*k by ring, pow_add (-1:ℂ) j (2*k), pow_mul, neg_one_sq, one_pow]
    have hk2 : ((-1:ℂ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    field_simp
    rw [pow_succ]
    linear_combination (-(k.factorial : ℂ) / ((j + (k + 1)).factorial : ℂ)) * hk2
  have hS : z^(m+1)*((-1:ℂ)^(m+1)/((m+1).factorial : ℂ)*(exp (-z)*
      ∑ k ∈ Finset.range (m+1), (-1:ℂ)^k*(k.factorial:ℂ)/z^(k+1))) =
      -(exp (-z)/((m+1).factorial : ℂ)*
        ∑ k ∈ Finset.range (m+1), (-1:ℂ)^(m+k)*(k.factorial : ℂ)*z^(m-k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum, neg_pow z]
  linear_combination -hS

/-- At positive integral order, the logarithmic digamma term and the omitted-index exponential
series give the generalized exponential integral. -/
@[dlmf 8.19.E8]
theorem expIntegralE_nat_hasSum {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => if k=n-1 then 0 else (-z)^k/((k.factorial : ℂ)*(1-(n : ℂ)+k)))
        ((-z)^(n-1)/(n-1).factorial*(digamma n-log z)-expIntegralE n z) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have h := upperIncompleteGamma_neg_nat_hasSum m hz
  simp only [Nat.add_sub_cancel]
  convert h using 1
  · funext k
    push_cast
    rw [show 1-((m:ℂ)+1)+k = k - m by ring]
  · rw [expIntegralE, zpow_natCast, neg_pow]
    push_cast
    rw [show (m:ℂ)+1-1 = m by ring, show 1-((m:ℂ)+1) = -m by ring, cpow_natCast]
    ring

/-- `∑_{j=0}^{n} (-1)^j C(n+1, j+1) = 1`. -/
theorem GeneralizedExpIntegral.alt_choose_succ (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1) : ℚ) * (-1)^j = 1 := by
  have h := Int.alternating_sum_range_choose (n := n+1)
  simp only [Nat.add_one_ne_zero, ↓reduceIte] at h
  rw [Finset.sum_range_succ'] at h
  have h' : (∑ j ∈ Finset.range (n+1), ((-1:ℤ)^(j+1) * ((n+1).choose (j+1) : ℤ))) = -1 := by
    simp at h; linarith
  have h'' : (∑ j ∈ Finset.range (n+1), (((n+1).choose (j+1) : ℤ) * (-1)^j)) = 1 := by
    have : (∑ j ∈ Finset.range (n+1), ((-1:ℤ)^(j+1) * ((n+1).choose (j+1) : ℤ))) =
        -∑ j ∈ Finset.range (n+1), (((n+1).choose (j+1) : ℤ) * (-1)^j) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  exact_mod_cast h''

/-- `∑_{j=1}^{n} (-1)^{j-1} C(n,j)/j = H_n`. -/
theorem GeneralizedExpIntegral.sum_choose_harmonic (n : ℕ) :
    ∑ j ∈ Finset.range n, (n.choose (j+1) : ℚ) * (-1)^j / (j+1) = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, ← ih]
    have hsplit : ∀ j ∈ Finset.range (n+1), ((n+1).choose (j+1) : ℚ) * (-1)^j / (j+1) =
        (n.choose j : ℚ) * (-1)^j / (j+1) + (n.choose (j+1) : ℚ) * (-1)^j / (j+1) := by
      intro j _; rw [Nat.choose_succ_succ']; push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ (fun j =>
      (n.choose (j+1) : ℚ) * (-1)^j / (j+1)), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
      zero_div, add_zero]
    have hB : ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ) * (-1)^j / (j+1) = 1/(n+1) := by
      have hc : ∀ j ∈ Finset.range (n+1), (n.choose j : ℚ) * (-1)^j / (j+1) =
          ((n+1).choose (j+1) : ℚ) * (-1)^j / (n+1) := by
        intro j _
        have := Nat.add_one_mul_choose_eq n j
        have hq : ((n:ℚ)+1) * n.choose j = (n+1).choose (j+1) * ((j:ℚ)+1) := by exact_mod_cast this
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (-1:ℚ)^j * hq
      rw [Finset.sum_congr rfl hc, ← Finset.sum_div, GeneralizedExpIntegral.alt_choose_succ]
    rw [hB]; push_cast; ring

/-- The `E₁` part of DLMF 6.6.2 as a power series in `z`, with constant term `-γ`. -/
theorem GeneralizedExpIntegral.hasSum_E1_add_log {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => if k = 0 then -(Real.eulerMascheroniConstant : ℂ)
      else -(-z)^k/((k.factorial : ℂ)*k)) (expIntegralE 1 z + log z) := by
  have h := hasSum_expIntegralEin z
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, Nat.add_one_ne_zero]
  rw [expIntegralE_one_eq_expIntegralEin_sub_log hz]
  convert h using 1
  · funext k; push_cast; rw [neg_pow z, pow_succ (-1:ℂ)]; ring
  · ring

/-- Identity under the stated parameter and domain assumptions: `(-(-z)^(j+1)/(((j+1).factorial :
ℂ)*((j+1:ℕ):ℂ))) * (z^(n-(j+1))/((n-(j+1)).factorial : ℂ)) = z^n/(n.factorial : ℂ) *
((n.choose (j+1) : ℂ) * (-1)^j / ((j:ℂ)+1))`. -/
theorem GeneralizedExpIntegral.digamma_conv_term {n j : ℕ} (hj : j < n) (z : ℂ) :
    (-(-z)^(j+1)/(((j+1).factorial : ℂ)*((j+1:ℕ):ℂ))) * (z^(n-(j+1))/((n-(j+1)).factorial : ℂ)) =
      z^n/(n.factorial : ℂ) * ((n.choose (j+1) : ℂ) * (-1)^j / ((j:ℂ)+1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = (j+1) + m := ⟨n-(j+1), by omega⟩
  have hc := Nat.choose_mul_factorial_mul_factorial (n := j+1+m) (k := j+1) (by omega)
  rw [show j+1+m-(j+1) = m by omega] at hc ⊢
  have hc' : ((j+1+m).choose (j+1) : ℂ) * ((j+1).factorial : ℂ) * (m.factorial : ℂ) =
      ((j+1+m).factorial : ℂ) := by exact_mod_cast hc
  rw [← hc', neg_pow z (j+1), pow_succ (-1:ℂ) j, pow_add z (j+1) m]
  have h1 : ((j+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : ((j:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h4 : ((j+1+m).choose (j+1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  push_cast
  field_simp

/-- The series with terms `(fun k : ℕ => z^k/(k.factorial : ℂ)*digamma (k+1))` converges to `(exp
z*(expIntegralE 1 z+log z))`. -/
@[dlmf 6.6.E3]
theorem expIntE1_digamma_series {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => z^k/(k.factorial : ℂ)*digamma (k+1)) (exp z*(expIntegralE 1 z+log z)) := by
  set g : ℕ → ℂ := fun k => if k = 0 then -(Real.eulerMascheroniConstant : ℂ)
      else -(-z)^k/((k.factorial : ℂ)*k) with hgdef
  set e : ℕ → ℂ := fun k => z^k/(k.factorial : ℂ) with hedef
  have hg := GeneralizedExpIntegral.hasSum_E1_add_log hz
  have he : HasSum e (exp z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hen : Summable fun k => ‖e k‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).congr fun k => ?_
    simp [e, norm_pow]
  have hgn : Summable fun k => ‖g k‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖z‖))
    simp only [g, Nat.add_one_ne_zero, ↓reduceIte, norm_neg, norm_div, norm_pow, norm_mul,
      Complex.norm_natCast]
    have hf : (0:ℝ) < ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_div_iff₀ (by positivity) hf]
    have : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 k
    have h5 := mul_le_mul_of_nonneg_left this
      (mul_nonneg (pow_nonneg (norm_nonneg z) (k+1)) hf.le)
    linarith
  have hC := hasSum_sum_range_mul_of_summable_norm hgn hen
  rw [hg.tsum_eq, he.tsum_eq, mul_comm] at hC
  convert hC using 1
  funext n
  rw [Finset.sum_range_succ']
  have hterm : ∀ j ∈ Finset.range n, g (j+1) * e (n-(j+1)) =
      z^n/(n.factorial : ℂ) * ((n.choose (j+1) : ℂ) * (-1)^j / ((j:ℂ)+1)) := by
    intro j hj
    simp only [g, e, Nat.add_one_ne_zero, ↓reduceIte]
    exact GeneralizedExpIntegral.digamma_conv_term (Finset.mem_range.mp hj) z
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hH := congrArg (Rat.cast : ℚ → ℂ) (GeneralizedExpIntegral.sum_choose_harmonic n)
  push_cast at hH
  rw [hH]
  simp only [g, e, ↓reduceIte, Nat.sub_zero]
  rw [show ((n:ℂ)+1) = ((n:ℕ):ℂ)+1 from rfl, Complex.digamma_nat_add_one]
  ring

/-- Factorial form of DLMF 8.19.9, by induction through 8.19.12. -/
theorem GeneralizedExpIntegral.expIntegralE_succ_digamma (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    expIntegralE ((m:ℂ)+1) z = (-1:ℂ)^(m+1)*z^m/(m.factorial : ℂ)*log z +
      exp (-z)/(m.factorial : ℂ)*(∑ k ∈ Finset.range m, (-z)^k*((m-(k+1)).factorial : ℂ)) +
      exp (-z)*(-z)^m/(m.factorial : ℂ)*(∑' k : ℕ, z^k/(k.factorial : ℂ)*digamma (k+1)) := by
  have hS := (expIntE1_digamma_series hz).tsum_eq
  rw [hS]
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one]
    have he : exp (-z) * exp z = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (-(expIntegralE 1 z + log z)) * he
  | succ m ih =>
    have hr := expIntegralE_add_one ((m:ℂ)+1) hz
    rw [ih] at hr
    have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [Finset.sum_range_succ']
    have hsum : ∑ k ∈ Finset.range m, (-z)^(k+1)*((m+1-(k+1+1)).factorial : ℂ) =
        -z * ∑ k ∈ Finset.range m, (-z)^k*((m-(k+1)).factorial : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show m+1-(k+1+1) = m-(k+1) by omega]; ring
    rw [hsum, show m+1-(0+1) = m by omega, Nat.factorial_succ]
    push_cast
    apply mul_left_cancel₀ hm
    rw [show ((m:ℂ)+1+1) = ((m:ℂ)+1)+1 from rfl]
    have hr' : ((m:ℂ)+1) * expIntegralE ((m:ℂ)+1+1) z = exp (-z) - z *
        ((-1:ℂ)^(m+1)*z^m/(m.factorial : ℂ)*log z +
      exp (-z)/(m.factorial : ℂ)*(∑ k ∈ Finset.range m, (-z)^k*((m-(k+1)).factorial : ℂ)) +
      exp (-z)*(-z)^m/(m.factorial : ℂ)*(exp z*(expIntegralE 1 z+log z))) := by
      linear_combination hr
    rw [hr']
    field_simp
    ring

/-- The digamma-series representation of the generalized exponential integral at positive integral
order and nonzero argument. -/
@[dlmf 8.19.E9]
theorem expIntegralE_nat_digamma_series {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    expIntegralE n z=(-1 : ℂ)^n*z^(n-1)/(n-1).factorial*log z+exp
        (-z)/(n-1).factorial*(∑ k ∈ Finset.range (n-1), (-z)^k*Gamma (n-(k+1)))+exp
        (-z)*(-z)^(n-1)/(n-1).factorial*(∑' k : ℕ, z^k/(k.factorial : ℂ)*digamma (k+1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hG : ∀ k ∈ Finset.range m, (-z)^k*Gamma (((m+1:ℕ):ℂ)-(k+1)) =
      (-z)^k*((m-(k+1)).factorial : ℂ) := by
    intro k hk
    have hk' : k+1 ≤ m := Finset.mem_range.mp hk
    rw [show ((m+1:ℕ):ℂ)-(k+1) = ((m-(k+1) : ℕ) : ℂ)+1 by push_cast [Nat.cast_sub hk']; ring,
      Complex.Gamma_nat_eq_factorial]
  rw [Finset.sum_congr rfl hG, show ((m+1:ℕ):ℂ) = (m:ℂ)+1 by push_cast; rfl,
    GeneralizedExpIntegral.expIntegralE_succ_digamma m hz]

/-- Excluding positive integral `p` excludes nonpositive integral `1-p`. -/
theorem one_sub_ne_neg_nat {p : ℂ} (hp : ∀ n : ℕ, p ≠ n+1) : ∀ n : ℕ, 1-p ≠ -n :=
  fun n h => hp n (by linear_combination -h)

/-- Power-series representation away from positive integral orders, with the singular power
term separated using Gamma. -/
@[dlmf 8.19.E10]
theorem expIntegralE_hasSum_noninteger {p : ℂ} (hp : ∀ n : ℕ, p ≠ n+1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-z)^k/((k.factorial : ℂ)*(1-p+k)))
        (z^(p-1)*Gamma (1-p)-expIntegralE p z) := by
  have h := (upperIncompleteGamma_hasSum_alternating (one_sub_ne_neg_nat hp) hz).mul_left (z^(p-1))
  rw [expIntegralE, ← mul_sub]
  refine h.congr_fun fun k => ?_
  rw [cpow_add _ _ hz, cpow_natCast, neg_pow]
  have hp1 : z^(p-1)*z^(1-p) = 1 := by rw [← cpow_add _ _ hz]; simp
  linear_combination -(-1:ℂ)^k*z^k/((k.factorial : ℂ)*(1-p+k)) * hp1

/-- Reciprocal-Gamma exponential series for the generalized exponential integral, away from
positive integral order parameters. -/
@[dlmf 8.19.E11]
theorem expIntegralE_hasSum_exponential {p : ℂ} (hp : ∀ n : ℕ, p ≠ n+1) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => exp (-z)*z^k/Gamma (2-p+k)) (z^(p-1)-expIntegralE p z/Gamma (1-p)) := by
  have ha := one_sub_ne_neg_nat hp
  have h := tricomiIncompleteGamma_hasSum_exponential (1-p) z
  rw [tricomiIncompleteGamma_eq ha hz] at h
  convert h using 1
  · funext k; congr 2; ring
  · have hc := lowerIncompleteGamma_add_upperIncompleteGamma ha hz
    rw [expIntegralE, show -(1-p) = p-1 by ring]
    field_simp [Gamma_ne_zero ha]
    linear_combination -z^(p-1)*hc

/-- The required limiting interpretation at positive integral p. -/
@[dlmf 8.19.E10, dlmf 8.19.E11]
theorem expIntegralE_series_integer_limits {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun p : ℂ => z^(p-1)*Gamma (1-p)-∑' k : ℕ, (-z)^k/((k.factorial : ℂ)*(1-p+k)))
        (𝓝[≠] (n : ℂ)) (𝓝 (expIntegralE n z)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hcont : Continuous fun p : ℂ => expIntegralE p z :=
    ((continuous_const_cpow' hz).comp (continuous_id.sub continuous_const)).mul
      ((differentiable_upperIncompleteGamma_parameter hz).continuous.comp
          (continuous_const.sub continuous_id))
  have hmap : Tendsto (fun p : ℂ => 1-p) (𝓝[≠] ((m+1:ℕ) : ℂ)) (𝓝[≠] (-(m:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun p : ℂ => 1-p) (𝓝 ((m+1:ℕ) : ℂ)) (𝓝 (1-((m+1:ℕ) : ℂ))) :=
        (continuous_const.sub continuous_id).tendsto _
      convert h.mono_left nhdsWithin_le_nhds using 2; push_cast; ring
    · filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [mem_compl_iff, mem_singleton_iff] at hp ⊢
      intro h
      apply hp
      push_cast
      linear_combination -h
  have hev := hmap.eventually (eventually_nhdsNE_neg_nat_ne m)
  refine ((hcont.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hev] with p hp
  have hp' : ∀ k : ℕ, p ≠ k+1 := fun k h => hp k (by rw [h]; ring)
  rw [(expIntegralE_hasSum_noninteger hp' hz).tsum_eq]
  ring

/-- First-order differential equation for the exponentially scaled generalized exponential
integral on the principal slit plane. -/
@[dlmf 8.19.E14]
theorem expIntegralE_scaled_derivative (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun t => exp t*expIntegralE p t) (exp z*expIntegralE p z*(1+(p-1)/z)-1/z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_id z).cexp).mul (hasDerivAt_expIntegralE p hz)
  have hr := expIntegralE_add_one (p-1) hz0
  rw [sub_add_cancel] at hr
  simp only [id_eq] at h
  refine h.congr_deriv ?_
  have he := Complex.exp_add z (-z)
  simp only [add_neg_cancel, Complex.exp_zero] at he
  field_simp
  linear_combination -exp z * hr + he

/-- `t^s e^{-bt}` is integrable on `(1,∞)` for `b > 0`. -/
theorem GeneralizedExpIntegral.integrableOn_rpow_mul_exp_neg {s b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t^s * Real.exp (-b*t)) (Ioi 1) := by
  refine integrable_of_isBigO_exp_neg (b := b/2) (by positivity) ?_ ?_
  · intro t ht
    have ht0 : (0:ℝ) < t := by have : (1:ℝ) ≤ t := ht; linarith
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')).mul
      (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  · have h := (isLittleO_rpow_exp_pos_mul_atTop s (b := b/2) (by positivity)).isBigO.mul
      (isBigO_refl (fun t : ℝ => Real.exp (-b*t)) atTop)
    refine h.congr' (Eventually.of_forall fun t => rfl) (Eventually.of_forall fun t => ?_)
    simp only
    rw [← Real.exp_add]; ring_nf

/-- The integrand of the `j`-th parameter derivative. -/
theorem GeneralizedExpIntegral.norm_paramIntegrand_le (j : ℕ) (q z : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    ‖(Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t)‖ ≤ t^((j:ℝ) - q.re) * Real.exp (-z.re*t) := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlt : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
  have hre : (-z*(t:ℂ)).re = -z.re*t := by simp
  rw [hre, Real.rpow_sub ht0, Real.rpow_natCast, neg_re, Real.rpow_neg ht0.le, div_eq_mul_inv]
  have : Real.log t ^ j ≤ t^j := pow_le_pow_left₀ hl0 hlt j
  gcongr

/-- The function `(fun t : ℝ => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))` is continuous on
`(Ioi 0)`. -/
theorem GeneralizedExpIntegral.continuousOn_paramIntegrand (j : ℕ) (q z : ℂ) :
    ContinuousOn (fun t : ℝ => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t)) (Ioi 0) := by
  intro t ht
  have ht0 : (0:ℝ) < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ((continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')).pow
      j).mul ?_ |>.mul ?_
  · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne'))
  · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousAt

/-- The kernel `(fun t : ℝ => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))` is integrable on `(Ioi
1)`. -/
theorem GeneralizedExpIntegral.paramIntegrand_integrableOn (j : ℕ) (q : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t)) (Ioi 1) := by
  refine Integrable.mono'
      (GeneralizedExpIntegral.integrableOn_rpow_mul_exp_neg (s := (j:ℝ) - q.re) hz) ?_ ?_
  · exact ((GeneralizedExpIntegral.continuousOn_paramIntegrand j q z).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact GeneralizedExpIntegral.norm_paramIntegrand_le j q z (le_of_lt ht)

/-- At `q`, the function `(fun q => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))` has derivative
`(-((Real.log t : ℂ)^(j+1)*(t : ℂ)^(-q)*exp (-z*t)))`. -/
theorem GeneralizedExpIntegral.hasDerivAt_paramIntegrand (j : ℕ) (q z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun q => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))
      (-((Real.log t : ℂ)^(j+1)*(t : ℂ)^(-q)*exp (-z*t))) q := by
  have h := ((hasDerivAt_neg q).const_cpow (c := (t:ℂ)) (Or.inl (ofReal_ne_zero.mpr ht.ne')))
  have h2 := (h.const_mul ((Real.log t : ℂ)^j)).mul_const (exp (-z*t))
  convert h2 using 1
  rw [← ofReal_log ht.le]; ring

/-- Differentiation under the integral sign in the order parameter. -/
theorem GeneralizedExpIntegral.hasDerivAt_paramIntegral (j : ℕ) (q : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun q => ∫ t : ℝ in Ioi 1, (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))
      (-(∫ t : ℝ in Ioi 1, (Real.log t : ℂ)^(j+1)*(t : ℂ)^(-q)*exp (-z*t))) q := by
  have hb := GeneralizedExpIntegral.integrableOn_rpow_mul_exp_neg (s := ((j+1:ℕ):ℝ) + (1 - q.re)) hz
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (1:ℝ)))
    (x₀ := q) (s := Metric.ball q 1)
        (bound := fun t : ℝ => t^(((j+1:ℕ):ℝ) + (1 - q.re)) * Real.exp (-z.re*t))
    (F := fun q (t:ℝ) => (Real.log t : ℂ)^j*(t : ℂ)^(-q)*exp (-z*t))
    (F' := fun q (t:ℝ) => -((Real.log t : ℂ)^(j+1)*(t : ℂ)^(-q)*exp (-z*t)))
    (Metric.ball_mem_nhds q one_pos)
    (Eventually.of_forall fun q' =>
        (GeneralizedExpIntegral.paramIntegrand_integrableOn j q' hz).aestronglyMeasurable)
    (GeneralizedExpIntegral.paramIntegrand_integrableOn j q hz)
    ((GeneralizedExpIntegral.paramIntegrand_integrableOn (j+1) q hz).neg.aestronglyMeasurable)
    ?_ hb ?_
  · rw [integral_neg] at h; exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q' hq'
    have ht1 : (1:ℝ) ≤ t := le_of_lt ht
    rw [norm_neg]
    refine (GeneralizedExpIntegral.norm_paramIntegrand_le (j+1) q' z ht1).trans ?_
    gcongr
    · have := (abs_re_le_norm (q' - q)).trans_lt (Metric.mem_ball.mp hq' |> fun h => by
        rwa [dist_eq_norm] at h)
      rw [sub_re, abs_lt] at this
      push_cast; linarith [this.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht q' _
    exact GeneralizedExpIntegral.hasDerivAt_paramIntegrand j q' z (zero_lt_one.trans ht)

/-- Differentiating with respect to the order inserts powers of the logarithm into the Laplace
integral, with sign `(-1)^j`. -/
@[dlmf 8.19.E15]
theorem expIntegralE_parameter_derivatives (j : ℕ) (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv j (fun q => expIntegralE q z)
        p=(-1 : ℂ)^j*(∫ t : ℝ in Ioi 1, (Real.log t : ℂ)^j*(t : ℂ)^(-p)*exp (-z*t)) := by
  have h0 : (fun q => expIntegralE q z) = fun q => ∫ t : ℝ in Ioi 1,
      (Real.log t : ℂ)^0*(t : ℂ)^(-q)*exp (-z*t) := by
    funext q; rw [expIntegralE_laplace_complex q hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [h0]
  revert p
  induction j with
  | zero => intro p; simp
  | succ j ih =>
    intro p
    rw [iteratedDeriv_succ, show iteratedDeriv j _ = _ from funext ih]
    rw [((GeneralizedExpIntegral.hasDerivAt_paramIntegral j p hz).const_mul ((-1:ℂ)^j)).deriv]
    ring

namespace ContinuedFractionScaling

/-- Once a continued fraction has terminated, it stays terminated. -/
theorem continuedFractionContinuants_stopped_succ {a b : ℕ → ℂ} {n : ℕ}
    (h : (continuedFractionContinuants a b 0 n).2.2 = true) :
    (continuedFractionContinuants a b 0 (n + 1)).2.2 = true := by
  rcases n with _ | _ | n
  · simp [continuedFractionContinuants_zero] at h
  · simp [continuedFractionContinuants_one] at h
  · rw [continuedFractionContinuants_add_two]
    simp [h]

/-- The invariant of an equivalence transformation `a'₀ = λ c₀ a₀`, `a'ₖ₊₁ = cₖ cₖ₊₁ aₖ₊₁`,
`b'ₖ = cₖ bₖ` at step `n`: both fractions have the same termination flag, and there is a nonzero
`μ` (equal to `∏_{j<n} cⱼ` before termination) with `A'ₙ = λ μ Aₙ` and `B'ₙ = μ Bₙ`. -/
def Invariant (a b a' b' : ℕ → ℂ) (lam : ℂ) (c : ℕ → ℂ) (n : ℕ) : Prop :=
  (continuedFractionContinuants a' b' 0 n).2.2 = (continuedFractionContinuants a b 0 n).2.2 ∧
    ∃ μ : ℂ, μ ≠ 0 ∧
      (continuedFractionContinuants a' b' 0 n).1 =
        lam * μ * (continuedFractionContinuants a b 0 n).1 ∧
      (continuedFractionContinuants a' b' 0 n).2.1 =
        μ * (continuedFractionContinuants a b 0 n).2.1 ∧
      ((continuedFractionContinuants a b 0 n).2.2 = false → μ = ∏ j ∈ Finset.range n, c j)

/-- The invariant of an equivalence transformation holds at every pair of consecutive steps. -/
theorem invariant {a b a' b' : ℕ → ℂ} {lam : ℂ} {c : ℕ → ℂ} (hc : ∀ k, c k ≠ 0)
    (ha0 : a' 0 = lam * c 0 * a 0) (ha : ∀ k, a' (k + 1) = c k * c (k + 1) * a (k + 1))
    (hb : ∀ k, b' k = c k * b k) (n : ℕ) :
    Invariant a b a' b' lam c n ∧ Invariant a b a' b' lam c (n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨by simp [continuedFractionContinuants_zero], 1, one_ne_zero, ?_, ?_, fun _ => ?_⟩,
      ⟨by simp [continuedFractionContinuants_one], c 0, hc 0, ?_, ?_, fun _ => ?_⟩⟩ <;>
      simp [continuedFractionContinuants_zero, continuedFractionContinuants_one, ha0, hb]
  | succ n ih =>
    obtain ⟨⟨-, μ₀, -, hA0, hB0, hP0⟩, hQ1⟩ := ih
    refine ⟨hQ1, ?_⟩
    obtain ⟨hf1, μ₁, hμ₁, hA1, hB1, hP1⟩ := hQ1
    have hiff : ((continuedFractionContinuants a' b' 0 (n + 1)).2.2 = true ∨ a' (0 + n + 1) = 0) ↔
        ((continuedFractionContinuants a b 0 (n + 1)).2.2 = true ∨ a (0 + n + 1) = 0) := by
      rw [hf1, zero_add, ha n, mul_eq_zero, mul_eq_zero, or_iff_right (hc n),
        or_iff_right (hc (n + 1))]
    unfold Invariant
    rw [continuedFractionContinuants_add_two, continuedFractionContinuants_add_two]
    by_cases hstop : (continuedFractionContinuants a b 0 (n + 1)).2.2 = true ∨ a (0 + n + 1) = 0
    · simp only [hiff.mpr hstop, hstop, ↓reduceIte]
      exact ⟨trivial, μ₁, hμ₁, hA1, hB1, fun h => absurd h (by simp)⟩
    · simp only [(not_congr hiff).mpr hstop, hstop, ↓reduceIte]
      push Not at hstop
      have hu : (continuedFractionContinuants a b 0 (n + 1)).2.2 = false := by
        simpa using hstop.1
      have hv : (continuedFractionContinuants a b 0 n).2.2 = false := by
        by_contra h
        exact absurd (continuedFractionContinuants_stopped_succ (by simpa using h)) (by simp [hu])
      have e1 := hP1 hu
      have e0 := hP0 hv
      refine ⟨trivial, ∏ j ∈ Finset.range (n + 2), c j,
        Finset.prod_ne_zero_iff.mpr fun j _ => hc j, ?_, ?_, fun _ => rfl⟩
      · simp only [GenContFract.nextConts, GenContFract.nextNum, hA0, hA1, e0, e1, zero_add,
          ha n, hb, Finset.prod_range_succ]
        ring
      · simp only [GenContFract.nextConts, GenContFract.nextDen, hB0, hB1, e0, e1, zero_add,
          ha n, hb, Finset.prod_range_succ]
        ring

/-- An equivalence transformation `a'₀ = λ c₀ a₀`, `a'ₖ₊₁ = cₖ cₖ₊₁ aₖ₊₁`, `b'ₖ = cₖ bₖ` with
nonzero `cₖ` multiplies every convergent by `λ`, also when the fraction terminates. -/
theorem continuedFractionTail_eq_mul {a b a' b' : ℕ → ℂ} {lam : ℂ} {c : ℕ → ℂ}
    (hc : ∀ k, c k ≠ 0) (ha0 : a' 0 = lam * c 0 * a 0)
    (ha : ∀ k, a' (k + 1) = c k * c (k + 1) * a (k + 1)) (hb : ∀ k, b' k = c k * b k) (N : ℕ) :
    continuedFractionTail a' b' 0 N = lam * continuedFractionTail a b 0 N := by
  obtain ⟨-, μ, hμ, hA, hB, -⟩ := (invariant hc ha0 ha hb N).1
  rw [continuedFractionTail_def, continuedFractionTail_def, hA, hB, mul_assoc, mul_div_assoc,
    mul_div_mul_left _ _ hμ]

end ContinuedFractionScaling

/-- Continued-fraction representation of the generalized exponential integral on the principal
slit plane, with alternating order and argument coefficients. -/
@[dlmf 8.19.E17]
theorem expIntegralE_continuedFraction (p : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasContinuedFraction
        (fun k => if k=0 then exp (-z) else if Odd k then p+((k-1)/2 : ℕ) else ((k/2 : ℕ) : ℂ))
        (fun k => if Even k then z else 1) (expIntegralE p z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h := upperIncompleteGamma_continuedFraction_complex (1 - p) hz
  have hval : expIntegralE p z =
      exp (-z) * (z ^ (-(1 - p)) * exp z * upperIncompleteGamma (1 - p) z) := by
    rw [expIntegralE_def, neg_sub, show exp (-z) * (z ^ (p - 1) * exp z *
      upperIncompleteGamma (1 - p) z) = z ^ (p - 1) * upperIncompleteGamma (1 - p) z *
        (exp (-z) * exp z) by ring, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [hval]
  unfold HasContinuedFraction at h ⊢
  refine (h.const_mul (exp (-z))).congr fun N => ?_
  refine (ContinuedFractionScaling.continuedFractionTail_eq_mul
    (c := fun k => if Even k then z else 1) (fun k => by split_ifs; exacts [hz0, one_ne_zero])
    ?_ ?_ (fun k => by simp) N).symm
  · simp [hz0]
  · intro k
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : Odd (k + 1) := hk.add_one
      have : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk1
      obtain ⟨m, rfl⟩ := hk
      simp only [hk1, this, ↓reduceIte, add_eq_zero, one_ne_zero, and_false, Nat.add_sub_cancel,
        show Even (m + m) from ⟨m, rfl⟩]
      have h1 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (m + m) / 2 = m := by omega
      rw [h1, h2]
      field_simp
      push_cast
      ring
    · have hk1 : Even (k + 1) := hk.add_one
      have : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hk1
      have : ¬ Even k := Nat.not_even_iff_odd.mpr hk
      simp only [hk1, this, ↓reduceIte, add_eq_zero, one_ne_zero, and_false,
        Nat.not_odd_iff_even.mpr hk1]
      field_simp

/-- Monodromy of the generalized exponential integral at nonintegral order under an integral
number of turns in the logarithmic argument. -/
@[dlmf 8.19.E18]
theorem genExpIntEOnLog_monodromy {p : ℂ} (hp : ∀ n : ℤ, p ≠ n) (w : ℂ) (m : ℤ) :
    genExpIntEOnLog p (w+2*m*π*I)=2*π*I*exp (m*p*π*I)/Gamma p*sin (m*p*π)/sin (p*π)*exp
        ((p-1)*w)+genExpIntEOnLog p w := by
  have ha : ∀ n : ℕ, 1-p ≠ -n := fun n h => hp (n+1) (by push_cast; linear_combination -h)
  have hp0 : ∀ n : ℕ, p ≠ -n := fun n h => hp (-n) (by rw [h]; push_cast; ring)
  have hs : Complex.sin (p*π) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    exact hp k (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk)
  have hG := Gamma_ne_zero hp0
  have hr := Complex.Gamma_mul_Gamma_one_sub p
  rw [mul_comm (π:ℂ) p] at hr
  unfold genExpIntEOnLog
  rw [show w+2*m*π*I=w+2*π*m*I by ring, upperIncompleteGammaOnLog_monodromy w m ha]
  have e1 : exp ((p-1)*(w+2*π*m*I))*exp (2*π*m*I*(1-p))=exp ((p-1)*w) := by
    rw [← Complex.exp_add, show (p-1)*(w+2*π*m*I)+2*π*m*I*(1-p)=(p-1)*w by ring]
  have e2 : exp ((p-1)*(w+2*π*m*I))=exp (m*p*π*I)*exp (m*p*π*I)*exp ((p-1)*w) := by
    have := exp_add_two_pi_int_mul_I ((p-1)*w+2*m*p*π*I) (-m)
    rw [← Complex.exp_add, ← Complex.exp_add,
      show m*p*π*I+m*p*π*I+(p-1)*w=(p-1)*w+2*m*p*π*I by ring, ← this]; congr 1; push_cast; ring
  have e3 : exp (m*p*π*I)*exp (2*π*m*I*(1-p))=exp (-(m*p*π*I)) := by
    rw [← Complex.exp_add]
    have := exp_add_two_pi_int_mul_I (-(m*p*π*I)) m
    rw [← this]; congr 1; ring
  have hsin : Complex.sin (m*p*π)*(2*I)=exp (m*p*π*I)-exp (-(m*p*π*I)) := by
    rw [Complex.sin]; ring_nf; rw [I_sq]; ring
  rw [mul_add, ← mul_assoc, e1]
  have hG1 : Gamma (1-p)=π/(Complex.sin (p*π)*Gamma p) := by
    rw [eq_div_iff (mul_ne_zero hs hG)]; rw [eq_div_iff hs] at hr; linear_combination hr
  rw [hG1]
  rw [e2]
  linear_combination exp (m*p*π*I)*exp ((p-1)*w)*π*(Complex.sin (p*π)*Gamma p)⁻¹*(-e3-hsin)

/-- At positive integral order, a full turn in the logarithmic argument adds the explicit
exponential monodromy term. -/
@[dlmf 8.19.E18]
theorem genExpIntEOnLog_nat_monodromy {n : ℕ} (hn : 1 ≤ n) (w : ℂ) (m : ℤ) :
    genExpIntEOnLog n (w+2*m*π*I)=genExpIntEOnLog n w+2*π*I*m*(-1 : ℂ)^n/(n-1).factorial*exp
        (((n : ℂ)-1)*w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  unfold genExpIntEOnLog
  have h1 : (1:ℂ)-((k+1:ℕ):ℂ) = -(k:ℂ) := by push_cast; ring
  have he : exp ((((k+1:ℕ):ℂ)-1)*(w+2*m*π*I))=exp ((((k+1:ℕ):ℂ)-1)*w) := by
    have := exp_add_two_pi_int_mul_I ((((k+1:ℕ):ℂ)-1)*w) (k*m)
    rw [← this]; congr 1; push_cast; ring
  rw [h1, he, show w+2*m*π*I=w+2*π*m*I by ring, upperIncompleteGammaOnLog_neg_nat_monodromy,
    show k+1-1=k by omega, pow_succ]
  ring

/-- At nonpositive integral order, the generalized exponential integral is unchanged by full turns
in the logarithmic argument. -/
@[dlmf 8.19.E18]
theorem genExpIntEOnLog_nonpos_nat_monodromy (n : ℕ) (w : ℂ) (m : ℤ) :
    genExpIntEOnLog (-n) (w+2*m*π*I)=genExpIntEOnLog (-n) w := by
  unfold genExpIntEOnLog
  have ha : ∀ k : ℕ, 1-(-(n:ℂ)) ≠ -k := fun k h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have he : exp ((-(n:ℂ)-1)*(w+2*m*π*I))=exp ((-(n:ℂ)-1)*w) := by
    have := exp_add_two_pi_int_mul_I ((-(n:ℂ)-1)*w) (-(n+1)*m)
    rw [← this]; congr 1; push_cast; ring
  have he2 : exp (2*π*m*I*(1-(-(n:ℂ))))=1 := by
    have := exp_add_two_pi_int_mul_I 0 ((n+1)*m)
    rw [Complex.exp_zero] at this
    rw [show 2*π*m*I*(1-(-(n:ℂ)))=0+2*π*(((n+1)*m : ℤ):ℂ)*I by push_cast; ring]; exact this
  rw [he, show w+2*m*π*I=w+2*π*m*I by ring, upperIncompleteGammaOnLog_monodromy w m ha, he2]
  ring

/-- Each nonzero-argument branch is entire in p. -/
theorem differentiable_genExpIntEOnLog_parameter (w : ℂ) :
    Differentiable ℂ (fun p => genExpIntEOnLog p w) := by
  unfold genExpIntEOnLog
  have h := (differentiable_upperIncompleteGammaOnLog_parameter w).comp
      (differentiable_const (1:ℂ) |>.sub differentiable_id)
  exact (by fun_prop : Differentiable ℂ fun p : ℂ => exp ((p-1)*w)).mul
      (by simpa [Function.comp_def] using h)

/-- Nontrivial monodromy except at nonpositive integral order. -/
theorem genExpIntEOnLog_branch_point {p : ℂ} (hp : ∀ n : ℕ, p ≠ -n) (w : ℂ) :
    genExpIntEOnLog p (w+2*π*I) ≠ genExpIntEOnLog p w := by
  by_cases hz : ∀ n : ℤ, p ≠ n
  · have h := genExpIntEOnLog_monodromy hz w 1
    have hs : Complex.sin (p*π) ≠ 0 := by
      rw [Complex.sin_ne_zero_iff]
      intro k hk
      exact hz k (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hk)
    push_cast at h
    simp only [one_mul, mul_one] at h
    rw [h]
    intro h'
    have h0 := add_eq_right.mp h'
    rw [mul_div_assoc, div_self hs, mul_one] at h0
    simp [Gamma_ne_zero hp, Real.pi_ne_zero, I_ne_zero, Complex.exp_ne_zero] at h0
  · push Not at hz
    obtain ⟨n, rfl⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k+1 := by
      rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
      · rcases j with _ | j
        · exact absurd (by simp) (hp 0)
        · exact ⟨j, by push_cast; ring⟩
      · exact absurd (by push_cast; ring) (hp j)
    subst hk
    have h := genExpIntEOnLog_nat_monodromy (n := k+1) (by omega) w 1
    push_cast at h ⊢
    simp only [mul_one] at h
    rw [h]
    intro h'
    have h0 := add_eq_left.mp h'
    simp [Real.pi_ne_zero, I_ne_zero, Complex.exp_ne_zero, Nat.factorial_ne_zero] at h0

end DLMF.Confluent
