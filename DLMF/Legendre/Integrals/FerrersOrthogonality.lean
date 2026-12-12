/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Legendre.BoundaryAsymptotics
public import DLMF.Legendre.Associated.Wronskians
import DLMF.Legendre.Integrals.FerrersBarnes
import DLMF.Legendre.Hypergeometric
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.AssociatedRecurrences
import DLMF.Legendre.HypergeometricRecurrences
import DLMF.Hypergeometric.Basic.CutPlane
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Orthogonality integrals of Ferrers functions

The Barnes-type integral DLMF 14.17.5 and the orthogonality relations DLMF 14.17.6–14.17.9 of
Ferrers functions of integer degree and order, and the weight and boundary terms of the Green
identity for order-zero Ferrers functions.

## Main definitions

* `FerrersGreen.weight`: the weight `(1-x²)^{-1/4}` that dominates Ferrers functions on `(-1, 1)`.
* `FerrersGreen.logCoeff`, `FerrersGreen.constTerm`: the logarithmic coefficient and the constant
  term of `𝖯_α` at `-1`.
* `FerrersGreen.boundaryRemainder`, `FerrersGreen.boundaryRemainderPos`: the polynomial remainders
  of the Green boundary form at `-1` and `+1`.

## Main results

* `ferrers_barnes_integral`: DLMF 14.17.5.
* `ferrers_orthogonality_degree`, `ferrers_orthogonality_degree_neg_order`: DLMF 14.17.6, 14.17.7.
* `ferrers_orthogonality_order`, `ferrers_orthogonality_order_neg_order`: DLMF 14.17.8, 14.17.9.
* `FerrersGreen.ferrersP_neg_one_isBigO`: the logarithmic expansion of `𝖯_α` at `-1`.

## Implementation notes

DLMF 14.17.6 assumes `m ≤ l` as well as `m ≤ n`; `ferrers_orthogonality_degree` needs only `m ≤ n`.
In `ferrers_orthogonality_order` and `ferrers_orthogonality_order_neg_order` (DLMF 14.17.8, 14.17.9,
with weight
`1/(1-x²)`) one of the orders is assumed positive, since the integral diverges when both orders
vanish.
-/

public noncomputable section

open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF

open scoped Real Topology Nat

namespace DLMF.Legendre

/-- DLMF 14.17.5: for `Re σ > -1` and `Re μ > -1`, `∫₀¹ x^σ (1-x²)^{μ/2} 𝖯^{-μ}_ν(x) dx = Γ((σ+1)/2)
Γ(σ/2+1)/(2^{μ+1} Γ((σ-ν+μ)/2+1) Γ((σ+ν+μ+3)/2))`. -/
@[dlmf 14.17.E5]
theorem ferrers_barnes_integral {σ μ : ℂ} (hσ : -1 < σ.re) (hμ : -1 < μ.re) (ν : ℂ) :
    (∫ x : ℝ in 0..1, (x:ℂ)^σ*(1-x^2:ℂ)^(μ/2)*ferrersP ν (-μ) x)=Gamma ((σ+1)/2)*Gamma
        (σ/2+1)/(2^(μ+1)*Gamma ((σ-ν+μ)/2+1)*Gamma ((σ+ν+μ+3)/2)) := by
  exact FerrersBarnes.integral_value hσ hμ ν

/-- DLMF 14.17.6: for natural numbers `m ≤ n` (DLMF also assumes `m ≤ l`, which is not needed),
`∫_{-1}^{1} 𝖯^m_l(x) 𝖯^m_n(x) dx = (n+m)!/((n-m)! (n+1/2)) δ_{l,n}`. -/
@[dlmf 14.17.E6]
theorem ferrers_orthogonality_degree (l m n : ℕ) (hn : m ≤ n) :
    ∫ x : ℝ in -1..1, 1*ferrersP l (m) x*ferrersP n (m) x=if l=n then
        ((n+m).factorial:ℂ)/((n-m).factorial*(n+1/2:ℂ)) else 0 := by
  have hI : (∫ x : ℝ in -1..1, 1*ferrersP l (m) x*ferrersP n (m) x) =
      OrthogonalityIntegrals.weightedMoment m l n := by
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with t ht htm
    rw [uIoc_of_le (by norm_num)] at htm
    rw [one_mul, OrthogonalityIntegrals.ferrersP_mul l n m ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩]
  rw [hI, OrthogonalityIntegrals.weightedMoment_eq]
  split_ifs with h
  · have hp := OrthogonalityIntegrals.prod_factorial hn
    have hf : ((n-m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2*(n:ℂ)+1) ≠ 0 := by
      have : (0:ℝ) < 2*n+1 := by positivity
      exact_mod_cast this.ne'
    rw [← hp]
    field_simp
  · simp

/-- For natural numbers `m ≤ n` (no condition on `l`),
`∫_{-1}^{1} 𝖯^m_l(x) 𝖯^{-m}_n(x) dx = (-1)^m/(l+1/2) δ_{l,n}`. -/
@[dlmf 14.17.E7]
theorem ferrers_orthogonality_degree_neg_order (l m n : ℕ) (hn : m ≤ n) :
    ∫ x : ℝ in -1..1, 1*ferrersP l (m) x*ferrersP n (-m) x=if l=n then (-1)^m/(l+1/2:ℂ) else 0 := by
  have hk : ((n:ℂ)-m+1) = ((n-m:ℕ):ℂ)+1 := by rw [Nat.cast_sub hn]
  have hreg : ∀ k : ℕ, (n:ℂ)-m+1 ≠ -k := fun k h => by
    rw [hk] at h; have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hI : (∫ x : ℝ in -1..1, 1*ferrersP l (m) x*ferrersP n (-m) x) =
      (-1)^m*Gamma ((n:ℂ)-m+1)/Gamma ((n:ℂ)+m+1) *
        ∫ x : ℝ in -1..1, 1*ferrersP l (m) x*ferrersP n m x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with t ht htm
    rw [uIoc_of_le (by norm_num)] at htm
    rw [ferrersP_negative_integer_order (n:ℂ) m hreg ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩]
    ring
  rw [hI, ferrers_orthogonality_degree l m n hn, hk, show (n:ℂ)+m+1 = ((n+m:ℕ):ℂ)+1
      by push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  split_ifs with h
  · subst h
    have hf : ((l-m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf' : ((l+m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((l:ℂ)+1/2) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(l.cast_nonneg : (0:ℝ) ≤ l)]
    field_simp
  · simp

/-- Nonzero polynomial degrees and integrability are explicit; singular-weight integrals retain
their integrability conditions. -/
@[dlmf 14.17.E8]
theorem ferrers_orthogonality_order (l m n : ℕ) (hl : l ≤ n) (hm : m ≤ n) (hp : 0 < m) :
    ∫ x : ℝ in -1..1, 1/(1-x^2:ℂ)*ferrersP n (l) x*ferrersP n (m) x=if l=m then
        ((n+m).factorial:ℂ)/((n-m).factorial*m) else 0 := by
  split_ifs with h
  · subst h
    obtain ⟨k, rfl⟩ : ∃ k, l = k+1 := ⟨l-1, by omega⟩
    have hJ := OrthogonalityIntegrals.squareMoment_eq hm
    have hd := OrthogonalityIntegrals.ferrers_diag n k
    push_cast at hd ⊢
    rw [hd]
    have hf : ((n-(k+1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk : ((k:ℂ)+1) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    rw [← hJ]; field_simp
  · exact OrthogonalityIntegrals.ferrers_offDiag n l m h (by omega)

/-- Nonzero polynomial degrees and integrability are explicit; singular-weight integrals retain
their integrability conditions. -/
@[dlmf 14.17.E9]
theorem ferrers_orthogonality_order_neg_order (l m n : ℕ) (hl : l ≤ n) (hm : m ≤ n) (hp : 0 < l) :
    ∫ x : ℝ in -1..1, 1/(1-x^2:ℂ)*ferrersP n (l) x*ferrersP n (-m) x=if l=m then
        (-1)^l/(l:ℂ) else 0 := by
  have hk : ((n:ℂ)-m+1) = ((n-m:ℕ):ℂ)+1 := by rw [Nat.cast_sub hm]
  have hreg : ∀ k : ℕ, (n:ℂ)-m+1 ≠ -k := fun k h => by
    rw [hk] at h; have := congrArg re h; simp at this; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
  have hI : (∫ x : ℝ in -1..1, 1/(1-x^2:ℂ)*ferrersP n (l) x*ferrersP n (-m) x) =
      (-1)^m*Gamma ((n:ℂ)-m+1)/Gamma ((n:ℂ)+m+1) *
        ∫ x : ℝ in -1..1, 1/(1-x^2:ℂ)*ferrersP n l x*ferrersP n m x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by simp [ae_iff]
    filter_upwards [this] with t ht htm
    rw [uIoc_of_le (by norm_num)] at htm
    rw [ferrersP_negative_integer_order (n:ℂ) m hreg ⟨htm.1, lt_of_le_of_ne htm.2 ht⟩]
    ring
  rw [hI]
  split_ifs with h
  · subst h
    rw [ferrers_orthogonality_order l l n hl hm hp]
    simp only [↓reduceIte]
    rw [hk, show (n:ℂ)+l+1 = ((n+l:ℕ):ℂ)+1 by push_cast; ring,
      Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
    have hf : ((n-l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf' : ((n+l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hl0 : (l:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · rw [OrthogonalityIntegrals.ferrers_offDiag n l m h (by omega), mul_zero]

/-! ### Green's identity for order-zero Ferrers functions of general degree

The products `𝖯_ν 𝖯_λ` are integrated through Green's identity
`((1-x²)(f g' - g f'))' = (ν(ν+1) - λ(λ+1)) f g`, with the boundary form rewritten by the
recurrence 14.10.4 and evaluated at `-1` from the logarithmic behaviour of `𝖯_α` there
(DLMF 15.8.10 at `m = 0`, `BoundaryAsymptotics.zeroBalanced_isBigO`). Helper names live in the
namespace `FerrersGreen`. -/
/-- `𝖯_α(x) = 𝐅(α+1,-α;1;(1-x)/2)`. -/
theorem FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric (α : ℂ) (x : ℝ) :
    ferrersP α 0 x = regularizedGaussHypergeometric (α+1) (-α) 1 ((1-(x:ℂ))/2) := by
  simp [ferrersP]

/-- `𝖯_α` is continuous on `(-1,∞)`. -/
theorem FerrersGreen.continuousAt_ferrersP (α : ℂ) {x : ℝ} (hx : -1 < x) :
    ContinuousAt (ferrersP α 0) x := by
  have hw := OrthogonalityIntegrals.half_mem_cutPlane hx
  have : ferrersP α 0 = fun y : ℝ => regularizedGaussHypergeometric (α+1) (-α) 1 ((1-(y:ℂ))/2) :=
    funext (FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric α)
  rw [this]
  exact ContinuousAt.comp (g := regularizedGaussHypergeometric (α+1) (-α) 1)
    (differentiableAt_regularizedGaussHypergeometric _ _ _ hw).continuousAt (by fun_prop)

/-- The Ferrers function satisfies `ferrersP α 0 1 = 1` for every complex degree `α`. -/
theorem FerrersGreen.ferrersP_one (α : ℂ) : ferrersP α 0 1 = 1 := by
  rw [FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric]
  simpa using regularizedGaussHypergeometric_zero (α + 1) (-α) 1

/-- `ferrersP α 0 x → 1` as `x → 1⁻`. -/
theorem FerrersGreen.tendsto_ferrersP_one (α : ℂ) :
    Tendsto (ferrersP α 0) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have := (FerrersGreen.continuousAt_ferrersP α (show (-1:ℝ) < 1 by norm_num)).tendsto
  rw [FerrersGreen.ferrersP_one] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The map `x ↦ (1+x)/2` sends `x → -1⁺` to `τ → 0⁺`. -/
theorem FerrersGreen.tendsto_half :
    Tendsto (fun x : ℝ => (1+x)/2) (𝓝[>] (-1:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => (1+x)/2) (𝓝 (-1)) (𝓝 ((1+(-1))/2)) :=
      (tendsto_const_nhds.add tendsto_id).div_const 2
    simpa using h.mono_left (nhdsWithin_le_nhds (s := Ioi (-1)))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x)
    simp only [mem_Ioi]; linarith

/-- Behaviour of `𝖯_α` at `-1`: `𝖯_α(x) = -K ln((1+x)/2) + C + O(t ln t)`, `t = (1+x)/2`,
with `K = 1/(Γ(α+1)Γ(-α))`, for every `α`. -/
theorem FerrersGreen.ferrersP_neg_one_isBigO (α : ℂ) :
    (fun x : ℝ => ferrersP α 0 x + BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) *
        Real.log ((1+x)/2) -
      (BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) - 2 * Real.eulerMascheroniConstant *
          BoundaryAsymptotics.zeroBalancedConst (α+1) (-α))) =O[𝓝[>] (-1:ℝ)]
      (fun x : ℝ => (1+x)/2 * Real.log ((1+x)/2)) := by
  have h := (BoundaryAsymptotics.zeroBalanced_isBigO (α+1) (-α)).comp_tendsto
      FerrersGreen.tendsto_half
  refine h.congr_left fun x => ?_
  simp only [Function.comp_apply]
  rw [FerrersGreen.ferrersP_zero_eq_regularizedGaussHypergeometric, show α + 1 + -α = 1 by ring]
  congr 3
  push_cast; ring

/-- The weight `(1-x²)^{-1/4}` used to dominate Ferrers functions on `(-1,1)`. -/
@[expose]
def FerrersGreen.weight (x : ℝ) : ℝ := ((1-x^2)/4)^(-(1/4:ℝ))

/-- On `(-1,1)` the weight satisfies `1 ≤ FerrersGreen.weight x`. -/
theorem FerrersGreen.weight_one_le {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 1 ≤ FerrersGreen.weight x :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith [hx.1, hx.2]) (by nlinarith)
    (by norm_num)

/-- On `(-1,1)` the weight `FerrersGreen.weight x` is positive. -/
theorem FerrersGreen.weight_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < FerrersGreen.weight x :=
  lt_of_lt_of_le one_pos (FerrersGreen.weight_one_le hx)

/-- On `(-1,1)`, `FerrersGreen.weight x = ((1+x)/2)^(-1/4) * ((1-x)/2)^(-1/4)`. -/
theorem FerrersGreen.weight_eq {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    FerrersGreen.weight x = ((1+x)/2)^(-(1/4:ℝ)) * ((1-x)/2)^(-(1/4:ℝ)) := by
  rw [FerrersGreen.weight, ← Real.mul_rpow (by linarith [hx.1]) (by linarith [hx.2])]
  congr 1; ring

/-- `|ln y| ≤ 4 y^{-1/4}` on `(0,1]`. -/
theorem FerrersGreen.abs_log_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |Real.log y| ≤ 4 * y^(-(1/4:ℝ)) := by
  have h := Real.abs_log_mul_self_rpow_lt y (1/4) hy0 hy1 (by norm_num)
  have hp : 0 < y^(1/4:ℝ) := Real.rpow_pos_of_pos hy0 _
  rw [abs_mul, abs_of_pos hp, show (1:ℝ)/(1/4) = 4 by norm_num] at h
  rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact h.le

/-- For `0 < y ≤ 1`, `1 ≤ y^(-1/4)`. -/
theorem FerrersGreen.rpow_ge_one {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) : 1 ≤ y^(-(1/4:ℝ)) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1 (by norm_num)

/-- `ln((1+x)/2) = O((1-x²)^{-1/4})` as `x → -1⁺`. -/
theorem FerrersGreen.log_isBigO_left :
    (fun x : ℝ => Real.log ((1+x)/2)) =O[𝓝[>] (-1:ℝ)] FerrersGreen.weight := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have ht0 : 0 < (1+x)/2 := by linarith [hx.1]
  have ht1 : (1+x)/2 ≤ 1 := by linarith [hx.2]
  have hs0 : 0 < (1-x)/2 := by linarith [hx.2]
  have hs1 : (1-x)/2 ≤ 1 := by linarith [hx.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (FerrersGreen.weight_pos hx),
      FerrersGreen.weight_eq hx]
  calc |Real.log ((1+x)/2)| ≤ 4 * ((1+x)/2)^(-(1/4:ℝ)) := FerrersGreen.abs_log_le ht0 ht1
    _ ≤ 4 * (((1+x)/2)^(-(1/4:ℝ)) * ((1-x)/2)^(-(1/4:ℝ))) := by
      gcongr
      exact le_mul_of_one_le_right (Real.rpow_nonneg ht0.le _) (FerrersGreen.rpow_ge_one hs0 hs1)

/-- `ln((1-x)/2) = O((1-x²)^{-1/4})` as `x → 1⁻`. -/
theorem FerrersGreen.log_isBigO_right :
    (fun x : ℝ => Real.log ((1-x)/2)) =O[𝓝[<] (1:ℝ)] FerrersGreen.weight := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  have ht0 : 0 < (1+x)/2 := by linarith [hx.1]
  have ht1 : (1+x)/2 ≤ 1 := by linarith [hx.2]
  have hs0 : 0 < (1-x)/2 := by linarith [hx.2]
  have hs1 : (1-x)/2 ≤ 1 := by linarith [hx.1]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (FerrersGreen.weight_pos hx),
      FerrersGreen.weight_eq hx]
  calc |Real.log ((1-x)/2)| ≤ 4 * ((1-x)/2)^(-(1/4:ℝ)) := FerrersGreen.abs_log_le hs0 hs1
    _ ≤ 4 * (((1+x)/2)^(-(1/4:ℝ)) * ((1-x)/2)^(-(1/4:ℝ))) := by
      gcongr
      exact le_mul_of_one_le_left (Real.rpow_nonneg hs0.le _) (FerrersGreen.rpow_ge_one ht0 ht1)

/-- The constant `1` is `O(FerrersGreen.weight)` as `x → -1⁺`. -/
theorem FerrersGreen.one_isBigO_left : (fun _ : ℝ => (1:ℝ)) =O[𝓝[>] (-1:ℝ)]
    FerrersGreen.weight := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (-1:ℝ) < 1 by norm_num)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (FerrersGreen.weight_pos hx), abs_one, one_mul]
  exact FerrersGreen.weight_one_le hx

/-- The constant `1` is `O(FerrersGreen.weight)` as `x → 1⁻`. -/
theorem FerrersGreen.one_isBigO_right : (fun _ : ℝ => (1:ℝ)) =O[𝓝[<] (1:ℝ)]
    FerrersGreen.weight := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (FerrersGreen.weight_pos hx), abs_one, one_mul]
  exact FerrersGreen.weight_one_le hx

/-- A function continuous on `(-1,1)` and `O((1-x²)^{-1/4})` at both ends is globally bounded by a
multiple of `(1-x²)^{-1/4}`. -/
theorem FerrersGreen.bound {f : ℝ → ℂ} (hc : ContinuousOn f (Ioo (-1) 1))
    (h1 : f =O[𝓝[>] (-1:ℝ)] FerrersGreen.weight) (h2 : f =O[𝓝[<] (1:ℝ)] FerrersGreen.weight) :
    ∃ M, ∀ x ∈ Ioo (-1:ℝ) 1, ‖f x‖ ≤ M * FerrersGreen.weight x := by
  obtain ⟨c1, -, hc1⟩ := h1.exists_pos
  obtain ⟨c2, -, hc2⟩ := h2.exists_pos
  obtain ⟨u, hu, hU⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hc1.bound
  obtain ⟨v, hv, hV⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hc2.bound
  have hK : Icc (min u 0) (max v 0) ⊆ Ioo (-1:ℝ) 1 := by
    intro x hx
    simp only [mem_Ioi, mem_Iio] at hu hv
    constructor
    · exact lt_of_lt_of_le (lt_min hu (by norm_num)) hx.1
    · exact lt_of_le_of_lt hx.2 (max_lt hv (by norm_num))
  obtain ⟨B, hB⟩ := (isCompact_Icc).exists_bound_of_continuousOn (hc.mono hK)
  refine ⟨max (max c1 c2) (max B 0), fun x hx => ?_⟩
  have hw1 := FerrersGreen.weight_one_le hx
  have hw0 := FerrersGreen.weight_pos hx
  by_cases hxu : x < u
  · have := hU ⟨hx.1, hxu⟩
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hw0] at this
    calc ‖f x‖ ≤ c1 * FerrersGreen.weight x := this
      _ ≤ _ := by gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _)
  by_cases hxv : v < x
  · have := hV ⟨hxv, hx.2⟩
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hw0] at this
    calc ‖f x‖ ≤ c2 * FerrersGreen.weight x := this
      _ ≤ _ := by gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hxK : x ∈ Icc (min u 0) (max v 0) :=
    ⟨le_trans (min_le_left _ _) (not_lt.mp hxu), le_trans (not_lt.mp hxv) (le_max_left _ _)⟩
  calc ‖f x‖ ≤ B := hB x hxK
    _ ≤ max B 0 := le_max_left _ _
    _ ≤ max B 0 * FerrersGreen.weight x := le_mul_of_one_le_right (le_max_right _ _) hw1
    _ ≤ max (max c1 c2) (max B 0) * FerrersGreen.weight x :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hw0.le

/-- The product of two functions dominated by `(1-x²)^{-1/4}` is integrable on `[-1,1]`. -/
theorem FerrersGreen.intervalIntegrable_mul {f g : ℝ → ℂ} (hf : ContinuousOn f (Ioo (-1) 1))
    (hg : ContinuousOn g (Ioo (-1) 1)) {M N : ℝ}
        (hfM : ∀ x ∈ Ioo (-1:ℝ) 1, ‖f x‖ ≤ M * FerrersGreen.weight x)
    (hgN : ∀ x ∈ Ioo (-1:ℝ) 1, ‖g x‖ ≤ N * FerrersGreen.weight x) :
    IntervalIntegrable (fun x => f x * g x) volume (-1) 1 := by
  have hI := (OrthogonalityIntegrals.intervalIntegrable_rpow (r := -1/2) (Or.inl rfl)).const_mul
      (M*N/4^(-1/2:ℝ))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hI ⊢
  refine hI.mono' ((hf.mul hg).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]
  have h0 : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2]
  have hw : FerrersGreen.weight x * FerrersGreen.weight x = (1-x^2)^(-1/2:ℝ) / 4^(-1/2:ℝ) := by
    rw [FerrersGreen.weight, ← Real.rpow_add' (by positivity) (by norm_num),
        Real.div_rpow h0 (by norm_num)]
    norm_num
  calc ‖f x‖ * ‖g x‖ ≤ (M * FerrersGreen.weight x) * (N * FerrersGreen.weight x) :=
        mul_le_mul (hfM x hx) (hgN x hx) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hfM x hx))
    _ = M*N/4^(-1/2:ℝ)*(1-x^2)^(-1/2:ℝ) := by rw [mul_mul_mul_comm, hw]; ring

/-- `t ln t → 0`, so `t ln t = O(1)`, as `x → -1⁺`, `t = (1+x)/2`. -/
theorem FerrersGreen.mul_log_isBigO_left :
    (fun x : ℝ => (1+x)/2 * Real.log ((1+x)/2)) =O[𝓝[>] (-1:ℝ)] FerrersGreen.weight := by
  have h : Tendsto (fun x : ℝ => (1+x)/2 * Real.log ((1+x)/2)) (𝓝[>] (-1:ℝ)) (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).comp
      (FerrersGreen.tendsto_half.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using this
  exact (h.isBigO_one ℝ).trans FerrersGreen.one_isBigO_left

/-- `𝖯_α = O((1-x²)^{-1/4})` at `-1`. -/
theorem FerrersGreen.ferrersP_isBigO_left (α : ℂ) : ferrersP α 0 =O[𝓝[>] (-1:ℝ)]
    FerrersGreen.weight := by
  have h1 := (FerrersGreen.ferrersP_neg_one_isBigO α).trans FerrersGreen.mul_log_isBigO_left
  have h2 := (isBigO_ofReal_left.mpr FerrersGreen.log_isBigO_left).const_mul_left
      (BoundaryAsymptotics.zeroBalancedConst (α+1) (-α))
  have h3 := ((isBigO_const_one ℝ
      (BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) - 2 * Real.eulerMascheroniConstant *
    BoundaryAsymptotics.zeroBalancedConst (α+1) (-α)) (𝓝[>] (-1:ℝ))).trans
        FerrersGreen.one_isBigO_left)
  exact ((h1.sub h2).add h3).congr_left fun _ => by ring

/-- `𝖯_α = O((1-x²)^{-1/4})` at `1`. -/
theorem FerrersGreen.ferrersP_isBigO_right (α : ℂ) : ferrersP α 0 =O[𝓝[<] (1:ℝ)]
    FerrersGreen.weight :=
  ((FerrersGreen.tendsto_ferrersP_one α).isBigO_one ℝ).trans FerrersGreen.one_isBigO_right

/-- `ferrersP α 0` is continuous on `(-1,1)`. -/
theorem FerrersGreen.continuousOn_ferrersP (α : ℂ) : ContinuousOn (ferrersP α 0) (Ioo (-1) 1) :=
  fun _ hx => (FerrersGreen.continuousAt_ferrersP α hx.1).continuousWithinAt

/-- `𝖯_ν 𝖯_λ` is integrable on `[-1,1]`. -/
theorem FerrersGreen.intervalIntegrable_PP (ν lam : ℂ) :
    IntervalIntegrable (fun x => ferrersP ν 0 x * ferrersP lam 0 x) volume (-1) 1 := by
  obtain ⟨M, hM⟩ := FerrersGreen.bound (FerrersGreen.continuousOn_ferrersP ν)
      (FerrersGreen.ferrersP_isBigO_left ν)
    (FerrersGreen.ferrersP_isBigO_right ν)
  obtain ⟨N, hN⟩ := FerrersGreen.bound (FerrersGreen.continuousOn_ferrersP lam)
      (FerrersGreen.ferrersP_isBigO_left lam)
    (FerrersGreen.ferrersP_isBigO_right lam)
  exact FerrersGreen.intervalIntegrable_mul (FerrersGreen.continuousOn_ferrersP ν)
    (FerrersGreen.continuousOn_ferrersP lam) hM hN

section Constants
open DLMF.Gamma

/-- Derivative of `Γ(s)⁻¹ = s Γ(s+1)⁻¹`: `(1/Γ)'(s) = 1/Γ(s+1) + s (1/Γ)'(s+1)`. -/
theorem FerrersGreen.recipGammaDeriv_recurrence (s : ℂ) :
    recipGammaDeriv 1 s = (Gamma (s+1))⁻¹ + s * recipGammaDeriv 1 (s+1) := by
  have hfun : (fun w : ℂ => (Gamma w)⁻¹) = fun w => w * (Gamma (w+1))⁻¹ :=
    funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
  have h1 := hasDerivAt_recip_Gamma' s
  rw [hfun] at h1
  have h2 : HasDerivAt (fun w : ℂ => w * (Gamma (w+1))⁻¹)
      (1 * (Gamma (s+1))⁻¹ + s * recipGammaDeriv 1 (s+1)) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_recip_Gamma' (s+1)).comp_add_const s 1)
  rw [h1.unique h2, one_mul]

/-- `K_{α+1} = -K_α` for the constant `K_α = 1/(Γ(α+1)Γ(-α))`. -/
theorem FerrersGreen.logCoeff_succ (α : ℂ) : BoundaryAsymptotics.zeroBalancedConst (α+1+1) (-(α+1))
    = -BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) := by
  unfold BoundaryAsymptotics.zeroBalancedConst
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α+1),
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(α+1)), show -(α+1)+1 = -α by ring]
  ring

/-- `(α+1)(K'_{α+1} + K'_α) = 2K_α`. -/
theorem FerrersGreen.logCoeffDeriv_succ (α : ℂ) :
    (α+1) * (BoundaryAsymptotics.zeroBalancedConstDeriv (α+1+1) (-(α+1)) +
        BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α)) = 2 *
        BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) := by
  unfold BoundaryAsymptotics.zeroBalancedConstDeriv BoundaryAsymptotics.zeroBalancedConst
  have r1 := FerrersGreen.recipGammaDeriv_recurrence (-(α+1))
  have r2 := FerrersGreen.recipGammaDeriv_recurrence (α+1)
  have r3 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α+1)
  have r4 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(α+1))
  rw [show -(α+1)+1 = -α by ring] at r1 r4
  linear_combination (α+1)*(Gamma (α+1+1))⁻¹ * r1 + (α+1)*recipGammaDeriv 1 (α+1+1) * r4 +
    ((α+1)*recipGammaDeriv 1 (-α) - 2*(Gamma (-α))⁻¹) * r3 + (α+1)*(Gamma (-α))⁻¹ * r2

/-- `π K_α = -sin(πα)`. -/
theorem FerrersGreen.logCoeff_eq (α : ℂ) : (π:ℂ) *
    BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) = -sin (π*α) := by
  have := Complex.pi_mul_inv_Gamma_mul_inv_Gamma_one_sub (-α)
  rw [show (1:ℂ) - -α = α+1 by ring, mul_neg, sin_neg] at this
  unfold BoundaryAsymptotics.zeroBalancedConst; rw [← this]; ring

/-- `K'_α = cos(πα) - 2ψ(α+1)K_α` when `α+1` is not a pole. -/
theorem FerrersGreen.logCoeffDeriv_eq {α : ℂ} (hα : ∀ m : ℕ, α+1 ≠ -(m:ℂ)) :
    BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) = cos (π*α) -
        2*digamma (α+1)*BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) := by
  have hr := BoundaryAsymptotics.reflection_deriv (-α)
  rw [show (1:ℂ) - -α = α+1 by ring, mul_neg, cos_neg] at hr
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr' := mul_left_cancel₀ hpi hr
  have hd := recipGammaDeriv_one_eq hα
  unfold BoundaryAsymptotics.zeroBalancedConstDeriv BoundaryAsymptotics.zeroBalancedConst
  rw [← hr', hd]
  ring

end Constants

/-- Green's identity for two order-zero Legendre solutions:
`((1-x²)(f g' - g f'))' = (ν(ν+1) - λ(λ+1)) f g`. -/
theorem FerrersGreen.green {ν lam : ℂ} {f g : ℝ → ℂ} (hf : IsFerrersSolution ν 0 f)
    (hg : IsFerrersSolution lam 0 g) {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun y : ℝ => (1-(y:ℂ)^2)*(f y*deriv g y-g y*deriv f y))
      ((ν*(ν+1) - lam*(lam+1)) * (f y * g y)) y := by
  obtain ⟨hf1, f2, hf2, ef⟩ := hf y hy
  obtain ⟨hg1, g2, hg2, eg⟩ := hg y hy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at ef eg
  have hsq : HasDerivAt (fun y : ℝ => 1-(y:ℂ)^2) (-(2*(y:ℂ))) y := by
    have := ((hasDerivAt_id y).ofReal_comp.pow 2).const_sub 1
    simpa using this
  refine (hsq.mul ((hf1.hasDerivAt.mul hg2).sub (hg1.hasDerivAt.mul hf2))).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination (f y)*eg-(g y)*ef

/-- The logarithmic coefficient `K_α = 1/(Γ(α+1)Γ(-α))` of `𝖯_α` at `-1`. -/
@[expose]
def FerrersGreen.logCoeff (α : ℂ) : ℂ := BoundaryAsymptotics.zeroBalancedConst (α+1) (-α)

/-- The defining equation of `logCoeff`. -/
theorem FerrersGreen.logCoeff_def (α : ℂ) :
    logCoeff α = BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) := rfl

/-- The constant term `C_α` of `𝖯_α` at `-1`. -/
@[expose]
def FerrersGreen.constTerm (α : ℂ) : ℂ :=
  BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) - 2 * Real.eulerMascheroniConstant *
      BoundaryAsymptotics.zeroBalancedConst (α+1) (-α)

/-- The defining equation of `constTerm`. -/
theorem FerrersGreen.constTerm_def (α : ℂ) :
    constTerm α =
      BoundaryAsymptotics.zeroBalancedConstDeriv (α+1) (-α) - 2 * Real.eulerMascheroniConstant *
          BoundaryAsymptotics.zeroBalancedConst (α+1) (-α) := rfl

/-- The polynomial remainder in the boundary form at `-1`. -/
@[expose]
def FerrersGreen.boundaryRemainder (Kn Kl Cn Cl rn rl n l : ℂ) (v : Fin 11 → ℂ) : ℂ :=
  (2*Kl*Kn*l - 2*Kl*Kn*n)*v 2 +
    (-2*Kl*l + 2*Kl*n)*v 7*v 0 +
    (-2*Kn*l + 2*Kn*n)*v 8*v 0 +
    (-2*Cl*Kn*l + 2*Cl*Kn*n - 2*Cn*Kl*l + 2*Cn*Kl*n)*v 1 +
    (2*l - 2*n)*v 0*v 3*v 4 +
    (2*Cl*l - 2*Cl*n)*v 0*v 3 +
    (2*Cn*l - 2*Cn*n)*v 0*v 4 +
    (2*Cl*Cn*l - 2*Cl*Cn*n)*v 0 +
    (-Kl*n - Kl)*v 7 +
    (Kn*l + Kn)*v 8 +
    (Kn*l + Kn)*v 9 +
    (-Kl*n - Kl)*v 10 +
    (-l + n)*v 3*v 4 +
    (-l - 1)*v 3*v 5 +
    (Cl*n + Cl - l*rl - rl)*v 3 +
    (n + 1)*v 4*v 6 +
    (-Cn*l - Cn + n*rn + rn)*v 4 +
    (-Cn*l - Cn)*v 5 +
    (Cl*n + Cl)*v 6

/-- The boundary-form remainder `FerrersGreen.boundaryRemainder Kn Kl Cn Cl rn rl n l` is continuous
in `v`. -/
theorem FerrersGreen.continuous_boundaryRemainder (Kn Kl Cn Cl rn rl n l : ℂ) : Continuous
    (FerrersGreen.boundaryRemainder Kn Kl Cn Cl rn rl n l) := by
  unfold FerrersGreen.boundaryRemainder; fun_prop

/-- The polynomial remainder in the boundary form at `+1`. -/
@[expose]
def FerrersGreen.boundaryRemainderPos (kf kg cf cg rf rg n l : ℂ) (v : Fin 11 → ℂ) : ℂ :=
  (-2*kf*kg*l + 2*kf*kg*n)*v 2 +
    (2*kg*l - 2*kg*n)*v 7*v 0 +
    (2*kf*l - 2*kf*n)*v 8*v 0 +
    (2*cf*kg*l - 2*cf*kg*n + 2*cg*kf*l - 2*cg*kf*n)*v 1 +
    (-2*l + 2*n)*v 0*v 3*v 4 +
    (-2*cg*l + 2*cg*n)*v 0*v 3 +
    (-2*cf*l + 2*cf*n)*v 0*v 4 +
    (-2*cf*cg*l + 2*cf*cg*n)*v 0 +
    (kg*n + kg)*v 7 +
    (-kf*l - kf)*v 8 +
    (kf*l + kf)*v 9 +
    (-kg*n - kg)*v 10 +
    (l - n)*v 3*v 4 +
    (-l - 1)*v 3*v 5 +
    (-cg*n - cg - l*rg - rg)*v 3 +
    (n + 1)*v 4*v 6 +
    (cf*l + cf + n*rf + rf)*v 4 +
    (-cf*l - cf)*v 5 +
    (cg*n + cg)*v 6

/-- The defining equation of `boundaryRemainderPos`. -/
theorem FerrersGreen.boundaryRemainderPos_def (kf kg cf cg rf rg n l : ℂ) (v : Fin 11 → ℂ) :
    boundaryRemainderPos kf kg cf cg rf rg n l v =
      (-2*kf*kg*l + 2*kf*kg*n)*v 2 +
        (2*kg*l - 2*kg*n)*v 7*v 0 +
        (2*kf*l - 2*kf*n)*v 8*v 0 +
        (2*cf*kg*l - 2*cf*kg*n + 2*cg*kf*l - 2*cg*kf*n)*v 1 +
        (-2*l + 2*n)*v 0*v 3*v 4 +
        (-2*cg*l + 2*cg*n)*v 0*v 3 +
        (-2*cf*l + 2*cf*n)*v 0*v 4 +
        (-2*cf*cg*l + 2*cf*cg*n)*v 0 +
        (kg*n + kg)*v 7 +
        (-kf*l - kf)*v 8 +
        (kf*l + kf)*v 9 +
        (-kg*n - kg)*v 10 +
        (l - n)*v 3*v 4 +
        (-l - 1)*v 3*v 5 +
        (-cg*n - cg - l*rg - rg)*v 3 +
        (n + 1)*v 4*v 6 +
        (cf*l + cf + n*rf + rf)*v 4 +
        (-cf*l - cf)*v 5 +
        (cg*n + cg)*v 6 := rfl

/-- The boundary-form remainder `FerrersGreen.boundaryRemainderPos kf kg cf cg rf rg n l` is
continuous in `v`. -/
theorem FerrersGreen.continuous_boundaryRemainderPos (kf kg cf cg rf rg n l : ℂ) : Continuous
    (FerrersGreen.boundaryRemainderPos kf kg cf cg rf rg n l) := by
  unfold FerrersGreen.boundaryRemainderPos; fun_prop

/-- Basic limits at a boundary point where `τ → 0⁺`. -/
theorem FerrersGreen.basic_limits {l : Filter ℝ} {τ : ℝ → ℝ} (hτ : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun x => ((τ x : ℝ) : ℂ)) l (𝓝 0) ∧
    Tendsto (fun x => ((τ x : ℝ) : ℂ) * ((Real.log (τ x) : ℝ) : ℂ)) l (𝓝 0) ∧
    Tendsto (fun x => ((τ x : ℝ) : ℂ) * ((Real.log (τ x) : ℝ) : ℂ) * ((Real.log (τ x) : ℝ) : ℂ))
      l (𝓝 0) ∧
    Tendsto (fun x => τ x * Real.log (τ x)) l (𝓝 0) ∧
    Tendsto (fun x => Real.log (τ x) * (τ x * Real.log (τ x))) l (𝓝 0) := by
  have h1 : Tendsto (fun x => τ x * Real.log (τ x)) l (𝓝 0) := by
    have := (Real.continuous_mul_log.tendsto 0).comp (hτ.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun x => Real.log (τ x) * (τ x * Real.log (τ x))) l (𝓝 0) := by
    have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1/2) (by norm_num)).pow 2
    rw [show (0:ℝ)^2 = 0 by norm_num] at h
    refine (h.comp hτ).congr' ?_
    filter_upwards [hτ self_mem_nhdsWithin] with x (hx : 0 < τ x)
    have h2 : ((τ x)^(1/2:ℝ))^2 = τ x := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]
    simp only [Function.comp_apply]
    rw [mul_pow, h2]; ring
  refine ⟨?_, ?_, ?_, h1, h2⟩
  · have := (continuous_ofReal.tendsto 0).comp (hτ.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def] using this
  · have := (continuous_ofReal.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  · have := (continuous_ofReal.tendsto 0).comp h2
    have h3 : Tendsto (fun x => ((Real.log (τ x) : ℝ) : ℂ) * (((τ x : ℝ) : ℂ) *
        ((Real.log (τ x) : ℝ) : ℂ))) l (𝓝 0) := by simpa [Function.comp_def] using this
    exact h3.congr fun x => by ring

end DLMF.Legendre
end
