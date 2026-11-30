/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A supplied solution's comparison Green identity

Two homogeneous comparison solutions and a forced solution satisfy a variation-of-parameters
identity on a finite interval. Endpoint limits of the two Cauchy Wronskians allow singular
endpoints. Only the comparison Wronskian at the evaluation point is prescribed.

The formula is multiplied by the Wronskian, so zero Wronskians are included. It holds in every
complete normed commutative real algebra. Mathlib's derivative product rules and interval
fundamental theorem of calculus with endpoint limits give the identity.

## Main results

* `ODE.hasDerivAt_wronskian_of_second_order`: the forced Wronskian derivative.
* `ODE.mul_eq_boundary_add_integral_of_wronskian`: the endpoint-limit Green identity.
-/

public noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ODE
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
/-- A forced solution and a homogeneous comparison solution have the expected Wronskian
  derivative. No nonvanishing assumption on either solution is required. -/
theorem hasDerivAt_wronskian_of_second_order {F F' y y' : ℝ → A} {Q g : A} {t : ℝ}
    (hF : HasDerivAt F (F' t) t) (hF' : HasDerivAt F' (Q * F t) t)
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' (Q * y t + g) t) :
    HasDerivAt (fun x => F x * y' x - F' x * y x) (F t * g) t := by
  convert (hF.mul hy').sub (hF'.mul hy) using 1
  ring
variable [CompleteSpace A]
/-- Variation of parameters for a supplied forced solution, with limiting Cauchy coefficients
at the endpoints. The multiplied formula remains valid for a zero Wronskian and for values
in any complete normed commutative real algebra. -/
theorem mul_eq_boundary_add_integral_of_wronskian {a b : ℝ} (hab : a < b)
    {F F' H H' y y' Q g : ℝ → A} {Ω A₀ B₀ : A}
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t)
    (hF' : ∀ t ∈ Ioo a b, HasDerivAt F' (Q t * F t) t)
    (hH : ∀ t ∈ Ioo a b, HasDerivAt H (H' t) t)
    (hH' : ∀ t ∈ Ioo a b, HasDerivAt H' (Q t * H t) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (Q t * y t + g t) t)
    (hFg : IntervalIntegrable (fun t => F t * g t) volume a b)
    (hHg : IntervalIntegrable (fun t => H t * g t) volume a b)
    (hA₀ : Tendsto (fun t => y t * H' t - y' t * H t) (𝓝[>] a) (𝓝 A₀))
    (hA₁ : Tendsto (fun t => y t * H' t - y' t * H t) (𝓝[<] b)
      (𝓝 (y b * H' b - y' b * H b)))
    (hB₀ : Tendsto (fun t => F t * y' t - F' t * y t) (𝓝[>] a) (𝓝 B₀))
    (hB₁ : Tendsto (fun t => F t * y' t - F' t * y t) (𝓝[<] b)
      (𝓝 (F b * y' b - F' b * y b)))
    (hW : F b * H' b - F' b * H b = Ω) :
    Ω * y b = F b * A₀ + H b * B₀ +
      ∫ t : ℝ in a..b, (H b * F t - F b * H t) * g t := by
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun x => y x * H' x - y' x * H x) (-(H t * g t)) t := by
    convert ((hy t ht).mul (hH' t ht)).sub ((hy' t ht).mul (hH t ht)) using 1
    ring
  have hBd (t : ℝ) (ht : t ∈ Ioo a b) :=
    hasDerivAt_wronskian_of_second_order (hF t ht) (hF' t ht) (hy t ht) (hy' t ht)
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    hAd hHg.neg hA₀ hA₁
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    hBd hFg hB₀ hB₁
  rw [intervalIntegral.integral_neg] at hA
  have hkernel : (∫ t : ℝ in a..b, (H b * F t - F b * H t) * g t) =
      H b * (∫ t : ℝ in a..b, F t * g t) - F b * (∫ t : ℝ in a..b, H t * g t) := by
    simp_rw [sub_mul, mul_assoc]
    rw [intervalIntegral.integral_sub (hFg.const_mul _) (hHg.const_mul _)]
    congr 1
    · simpa only [smul_eq_mul] using hFg.integral_smul (H b)
    · simpa only [smul_eq_mul] using hHg.integral_smul (F b)
  rw [hkernel]
  linear_combination -(y b) * hW - F b * hA - H b * hB
end ODE
