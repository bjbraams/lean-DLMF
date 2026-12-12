/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Hill.InceSpecSturm
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import DLMFMathlib.Analysis.ODE.AnalyticZeroUniqueness
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ince polynomials: the finite eigenproblem (DLMF §28.31(ii))

Ince's operator `w ↦ -(w'' + ξ sin(2z) w' - p ξ cos(2z) w)` maps the span of `cos(kz)`
(resp. `sin(kz)`), `k ∈ inceFrequencies p`, into itself and is symmetric for the weighted inner
product `∫₀^{2π} e^{-ξ cos 2x / 2} conj(f) g` (Lagrange identity). The spectral theorem gives
`|K|` real eigenvalues; they are distinct since solutions with the same `η` are proportional,
and real-coefficient eigenfunctions are obtained by `u ↦ u + conj ∘ u ∘ conj`.

## Main results

* `inceC_spec_aux`, `inceS_spec_aux`: the statements of `inceC_spec`, `inceS_spec`
  (DLMF 28.31.10–12).
-/

public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DLMF.Mathieu
/-! ### The finite-dimensional eigenproblem -/

/-- `cos(c z)` is entire. -/
theorem differentiable_cos_mul (c : ℂ) : Differentiable ℂ fun z => Complex.cos (c * z) :=
  Complex.differentiable_cos.comp (differentiable_id.const_mul c)

/-- `sin(c z)` is entire. -/
theorem differentiable_sin_mul (c : ℂ) : Differentiable ℂ fun z => Complex.sin (c * z) :=
  Complex.differentiable_sin.comp (differentiable_id.const_mul c)

/-- `cos(c z)` as an entire function. -/
def cosE (c : ℂ) : entireSubmodule :=
  ⟨fun z => Complex.cos (c * z), mem_entireSubmodule.mpr (differentiable_cos_mul c)⟩

/-- `sin(c z)` as an entire function. -/
def sinE (c : ℂ) : entireSubmodule :=
  ⟨fun z => Complex.sin (c * z), mem_entireSubmodule.mpr (differentiable_sin_mul c)⟩

/-- The entire cosine mode of frequency `c` takes the value `cos(cz)` at `z`. -/
theorem cosE_apply (c z : ℂ) : (cosE c : ℂ → ℂ) z = Complex.cos (c * z) := by rfl

/-- The entire sine mode of frequency `c` takes the value `sin(cz)` at `z`. -/
theorem sinE_apply (c z : ℂ) : (sinE c : ℂ → ℂ) z = Complex.sin (c * z) := by rfl

/-- Differentiating a complex cosine mode gives the matching sine mode scaled by `-c`. -/
theorem deriv_cos_mul (c : ℂ) : deriv (fun z => Complex.cos (c * z)) =
    fun z => -(c * Complex.sin (c * z)) := funext fun z => by
  rw [((hasDerivAt_id' z).const_mul c).ccos.deriv]; ring

/-- Differentiating a complex sine mode gives the matching cosine mode scaled by `c`. -/
theorem deriv_sin_mul (c : ℂ) : deriv (fun z => Complex.sin (c * z)) =
    fun z => c * Complex.cos (c * z) := funext fun z => by
  rw [((hasDerivAt_id' z).const_mul c).csin.deriv]; ring

/-- Ince's operator on `cos(c z)`. -/
theorem inceOp_cosE (ξ p c : ℂ) (z : ℂ) : (inceOp ξ p (cosE c) : ℂ → ℂ) z =
    c ^ 2 * Complex.cos (c * z) + ξ / 2 * (p + c) * Complex.cos ((c - 2) * z) +
      ξ / 2 * (p - c) * Complex.cos ((c + 2) * z) := by
  simp only [inceOp_apply, cosE_apply]
  rw [show (cosE c : ℂ → ℂ) = fun z => Complex.cos (c * z) from funext (cosE_apply c),
    deriv_cos_mul]
  have h2 : deriv (fun z => -(c * Complex.sin (c * z))) z = -(c * (c * Complex.cos (c * z))) := by
    rw [(((hasDerivAt_id' z).const_mul c).csin.const_mul c).fun_neg.deriv]; ring
  rw [h2, sub_mul, add_mul, Complex.cos_sub, Complex.cos_add, two_mul, Complex.sin_add,
    Complex.cos_add]
  ring_nf

/-- Ince's operator on `sin(c z)`. -/
theorem inceOp_sinE (ξ p c : ℂ) (z : ℂ) : (inceOp ξ p (sinE c) : ℂ → ℂ) z =
    c ^ 2 * Complex.sin (c * z) + ξ / 2 * (p + c) * Complex.sin ((c - 2) * z) +
      ξ / 2 * (p - c) * Complex.sin ((c + 2) * z) := by
  simp only [inceOp_apply, sinE_apply]
  rw [show (sinE c : ℂ → ℂ) = fun z => Complex.sin (c * z) from funext (sinE_apply c),
    deriv_sin_mul]
  have h2 : deriv (fun z => c * Complex.cos (c * z)) z = -(c * (c * Complex.sin (c * z))) := by
    rw [(((hasDerivAt_id' z).const_mul c).ccos.const_mul c).deriv]; ring
  rw [h2, sub_mul, add_mul, Complex.sin_sub, Complex.sin_add, two_mul, Complex.sin_add,
    Complex.cos_add]
  ring_nf

/-- The span of `cos(k z)`, `k ∈ inceFrequencies p`. -/
def cosSpan (p : ℕ) : Submodule ℂ entireSubmodule :=
  Submodule.span ℂ (Set.range fun k : inceFrequencies p => cosE k)

/-- The span of `sin(k z)`, `k ∈ inceFrequencies p`, `k ≥ 1`. -/
def sinSpan (p : ℕ) : Submodule ℂ entireSubmodule :=
  Submodule.span ℂ (Set.range fun k : (inceFrequencies p).filter (fun k => 1 ≤ k) => sinE k)

/-- Each allowed Ince frequency gives a cosine in the degree-`p` cosine span. -/
theorem cosE_mem {p k : ℕ} (hk : k ∈ inceFrequencies p) : cosE k ∈ cosSpan p :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

/-- Each positive allowed Ince frequency gives a sine in the degree-`p` sine span. -/
theorem sinE_mem {p k : ℕ} (hk : k ∈ inceFrequencies p) (h1 : 1 ≤ k) : sinE k ∈ sinSpan p :=
  Submodule.subset_span ⟨⟨k, Finset.mem_filter.mpr ⟨hk, h1⟩⟩, rfl⟩

/-- Negating the frequency preserves the entire cosine mode. -/
theorem cosE_neg (c : ℂ) : cosE (-c) = cosE c :=
  Subtype.ext (funext fun z => by simp only [cosE_apply, neg_mul, Complex.cos_neg])

/-- Negating the frequency negates the entire sine mode. -/
theorem sinE_neg (c : ℂ) : sinE (-c) = -sinE c :=
  Subtype.ext (funext fun z => by
    simp only [sinE_apply, neg_mul, Complex.sin_neg, Submodule.coe_neg, Pi.neg_apply])

/-- The zero-frequency sine mode vanishes identically. -/
theorem sinE_zero : sinE 0 = 0 :=
  Subtype.ext (funext fun z => by simp [sinE_apply])

/-- Ince's operator on `cosE c`, as an identity in `entireSubmodule`. -/
theorem inceOp_cosE_eq (ξ p c : ℂ) : inceOp ξ p (cosE c) =
    c ^ 2 • cosE c + (ξ / 2 * (p + c)) • cosE (c - 2) + (ξ / 2 * (p - c)) • cosE (c + 2) :=
  Subtype.ext (funext fun z => by
    rw [inceOp_cosE]
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cosE_apply])

/-- Ince's operator on `sinE c`, as an identity in `entireSubmodule`. -/
theorem inceOp_sinE_eq (ξ p c : ℂ) : inceOp ξ p (sinE c) =
    c ^ 2 • sinE c + (ξ / 2 * (p + c)) • sinE (c - 2) + (ξ / 2 * (p - c)) • sinE (c + 2) :=
  Subtype.ext (funext fun z => by
    rw [inceOp_sinE]
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sinE_apply])

/-- Ince's operator maps the cosine span into itself. -/
theorem inceOp_mem_cosSpan (ξ : ℂ) (p : ℕ) {f : entireSubmodule} (hf : f ∈ cosSpan p) :
    inceOp ξ p f ∈ cosSpan p := by
  have key : ∀ k : inceFrequencies p, inceOp ξ p (cosE (k : ℕ)) ∈ cosSpan p := by
    rintro ⟨k, hk⟩
    obtain ⟨hkp, hpar⟩ := mem_inceFrequencies.mp hk
    rw [inceOp_cosE_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (cosE_mem hk)) ?_) ?_
    · by_cases h2 : 2 ≤ k
      · have : ((k : ℕ) : ℂ) - 2 = ((k - 2 : ℕ) : ℂ) := by push_cast [Nat.cast_sub h2]; ring
        rw [this]
        exact Submodule.smul_mem _ _ (cosE_mem (mem_inceFrequencies.mpr ⟨by omega, by omega⟩))
      · interval_cases k
        · by_cases hp2 : 2 ≤ p
          · rw [show ((0 : ℕ) : ℂ) - 2 = -((2 : ℕ) : ℂ) by push_cast; ring, cosE_neg]
            exact Submodule.smul_mem _ _ (cosE_mem (mem_inceFrequencies.mpr ⟨hp2, by omega⟩))
          · have hp0 : p = 0 := by omega
            subst hp0
            simp
        · rw [show ((1 : ℕ) : ℂ) - 2 = -((1 : ℕ) : ℂ) by push_cast; ring, cosE_neg]
          exact Submodule.smul_mem _ _ (cosE_mem hk)
    · by_cases h2 : k + 2 ≤ p
      · rw [show ((k : ℕ) : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring]
        exact Submodule.smul_mem _ _ (cosE_mem (mem_inceFrequencies.mpr ⟨h2, by omega⟩))
      · have hkp' : k = p := by omega
        subst hkp'
        simp
  have hle : cosSpan p ≤ (cosSpan p).comap (inceOp ξ p) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact key k)
  exact hle hf

/-- Ince's operator maps the sine span into itself. -/
theorem inceOp_mem_sinSpan (ξ : ℂ) (p : ℕ) {f : entireSubmodule} (hf : f ∈ sinSpan p) :
    inceOp ξ p f ∈ sinSpan p := by
  have key : ∀ k : (inceFrequencies p).filter (fun k => 1 ≤ k),
      inceOp ξ p (sinE (k : ℕ)) ∈ sinSpan p := by
    rintro ⟨k, hk⟩
    obtain ⟨hk', hk1⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkp, hpar⟩ := mem_inceFrequencies.mp hk'
    rw [inceOp_sinE_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (sinE_mem hk' hk1)) ?_) ?_
    · by_cases h3 : 3 ≤ k
      · have : ((k : ℕ) : ℂ) - 2 = ((k - 2 : ℕ) : ℂ) := by
          push_cast [Nat.cast_sub (by omega : 2 ≤ k)]; ring
        rw [this]
        exact Submodule.smul_mem _ _
          (sinE_mem (mem_inceFrequencies.mpr ⟨by omega, by omega⟩) (by omega))
      · interval_cases k
        · rw [show ((1 : ℕ) : ℂ) - 2 = -((1 : ℕ) : ℂ) by push_cast; ring, sinE_neg, smul_neg]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (sinE_mem hk' hk1))
        · rw [show ((2 : ℕ) : ℂ) - 2 = 0 by push_cast; ring, sinE_zero, smul_zero]
          exact Submodule.zero_mem _
    · by_cases h2 : k + 2 ≤ p
      · rw [show ((k : ℕ) : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring]
        exact Submodule.smul_mem _ _
          (sinE_mem (mem_inceFrequencies.mpr ⟨h2, by omega⟩) (by omega))
      · have hkp' : k = p := by omega
        subst hkp'
        simp
  have hle : sinSpan p ≤ (sinSpan p).comap (inceOp ξ p) :=
    Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact key k)
  exact hle hf

/-- The second derivative on entire functions. -/
def d2Op : entireSubmodule →ₗ[ℂ] entireSubmodule where
  toFun f := ⟨deriv (deriv f), mem_entireSubmodule.mpr (mem_entireSubmodule.mp f.2).deriv.deriv⟩
  map_add' f g := by
    have hf : Differentiable ℂ (f : ℂ → ℂ) := mem_entireSubmodule.mp f.2
    have hg : Differentiable ℂ (g : ℂ → ℂ) := mem_entireSubmodule.mp g.2
    refine Subtype.ext ?_
    simp only [Submodule.coe_add, deriv_add_fun hf hg, deriv_add_fun hf.deriv hg.deriv]
  map_smul' c f := by
    have hf : Differentiable ℂ (f : ℂ → ℂ) := mem_entireSubmodule.mp f.2
    refine Subtype.ext ?_
    simp only [Submodule.coe_smul, deriv_smul_fun c hf, deriv_smul_fun c hf.deriv,
      RingHom.id_apply]

/-- The second derivative operator acts by differentiating an entire function twice. -/
private theorem d2Op_apply (f : entireSubmodule) :
    (d2Op f : ℂ → ℂ) = deriv (deriv (f : ℂ → ℂ)) := by rfl

/-- The functions `cos(k z)`, `k ∈ inceFrequencies p`, are linearly independent. -/
theorem linearIndependent_cosE (p : ℕ) :
    LinearIndependent ℂ (fun k : inceFrequencies p => cosE k) := by
  refine Module.End.eigenvectors_linearIndependent' d2Op
    (fun k : inceFrequencies p => -((k : ℕ) : ℂ) ^ 2)
    (fun k k' h => by
      have h' : ((k : ℕ) : ℂ) ^ 2 = ((k' : ℕ) : ℂ) ^ 2 := neg_inj.mp h
      have h'' : (k : ℕ) ^ 2 = (k' : ℕ) ^ 2 := by exact_mod_cast h'
      exact Subtype.ext (Nat.pow_left_injective two_ne_zero h''))
    _ fun k => ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · refine Subtype.ext (funext fun z => ?_)
    rw [d2Op_apply]
    simp only [cosE_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have : (cosE ((k : ℕ) : ℂ) : ℂ → ℂ) = fun z => Complex.cos (((k : ℕ) : ℂ) * z) := by
      funext z; rw [cosE_apply]
    rw [this, deriv_cos_mul, (((hasDerivAt_id' z).const_mul _).csin.const_mul _).fun_neg.deriv]
    ring
  · intro h
    have := congrFun (congrArg Subtype.val h) 0
    simp [cosE_apply] at this

/-- The functions `sin(k z)`, `k ∈ inceFrequencies p`, `k ≥ 1`, are linearly independent. -/
theorem linearIndependent_sinE (p : ℕ) :
    LinearIndependent ℂ (fun k : (inceFrequencies p).filter (fun k => 1 ≤ k) => sinE k) := by
  refine Module.End.eigenvectors_linearIndependent' d2Op
    (fun k : (inceFrequencies p).filter (fun k => 1 ≤ k) => -((k : ℕ) : ℂ) ^ 2)
    (fun k k' h => by
      have h' : ((k : ℕ) : ℂ) ^ 2 = ((k' : ℕ) : ℂ) ^ 2 := neg_inj.mp h
      have h'' : (k : ℕ) ^ 2 = (k' : ℕ) ^ 2 := by exact_mod_cast h'
      exact Subtype.ext (Nat.pow_left_injective two_ne_zero h''))
    _ fun k => ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · refine Subtype.ext (funext fun z => ?_)
    rw [d2Op_apply]
    simp only [sinE_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have : (sinE ((k : ℕ) : ℂ) : ℂ → ℂ) = fun z => Complex.sin (((k : ℕ) : ℂ) * z) := by
      funext z; rw [sinE_apply]
    rw [this, deriv_sin_mul, (((hasDerivAt_id' z).const_mul _).ccos.const_mul _).deriv]
    ring
  · intro h
    have h0 : (sinE ((k : ℕ) : ℂ) : ℂ → ℂ) = fun _ => 0 := congrArg Subtype.val h
    have h1 := congrFun (deriv_sin_mul ((k : ℕ) : ℂ)) 0
    have h2 : (fun z => Complex.sin (((k : ℕ) : ℂ) * z)) = fun _ => 0 := by
      rw [← h0]; funext z; rw [sinE_apply]
    rw [h2, deriv_const] at h1
    have hk1 := (Finset.mem_filter.mp k.2).2
    simp only [mul_zero, Complex.cos_zero, mul_one] at h1
    exact absurd h1.symm (by exact_mod_cast (show (k : ℕ) ≠ 0 by omega))

/-- The weight `ρ(x) = e^{-ξ cos(2x)/2}` of Ince's equation. -/
def inceWeight (ξ x : ℝ) : ℝ := Real.exp (-ξ * Real.cos (2 * x) / 2)

/-- The Ince weight is strictly positive for every real parameter and argument. -/
theorem inceWeight_pos (ξ x : ℝ) : 0 < inceWeight ξ x := Real.exp_pos _

/-- For fixed real parameter the Ince weight is continuous on the real axis. -/
theorem continuous_inceWeight (ξ : ℝ) : Continuous (inceWeight ξ) := by
  unfold inceWeight; fun_prop

/-- The weighted inner product `∫₀^{2π} ρ conj(f) g` of two functions. -/
def inceInner (ξ : ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi, (inceWeight ξ x : ℂ) * (starRingEnd ℂ (f x) * g x)

/-- Continuous functions give a continuous weighted inner-product integrand on the real axis. -/
theorem continuous_inceIntegrand (ξ : ℝ) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x : ℝ => (inceWeight ξ x : ℂ) * (starRingEnd ℂ (f x) * g x) :=
  (Complex.continuous_ofReal.comp (continuous_inceWeight ξ)).mul
    ((Complex.continuous_conj.comp (hf.comp Complex.continuous_ofReal)).mul
      (hg.comp Complex.continuous_ofReal))

/-- The Ince pairing of a function with itself integrates its weighted squared norm over one
period. -/
theorem inceInner_self (ξ : ℝ) (f : ℂ → ℂ) :
    inceInner ξ f f = ((∫ x in (0 : ℝ)..2 * Real.pi, inceWeight ξ x * ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inceInner, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Complex.conj_mul']
  push_cast; ring

/-- An entire function vanishing on `[0, 2π]` vanishes. -/
theorem eq_zero_of_eq_zero_Icc {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), f x = 0) : f = 0 := by
  have hπ := Real.pi_pos
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hIcc : Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝 Real.pi := Icc_mem_nhds hπ (by linarith)
  have hev0 : ∀ᶠ t : ℝ in 𝓝 Real.pi, f (t : ℂ) = 0 := Filter.eventually_of_mem hIcc h
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] Real.pi, f (t : ℂ) = 0 := nhdsWithin_le_nhds hev0
  have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] Real.pi) (𝓝[≠] (Real.pi : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa using (ht : t ≠ Real.pi))
  have hfr : ∃ᶠ z in 𝓝[≠] (Real.pi : ℂ), f z = 0 := htend.frequently hev.frequently
  funext z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
    hfr (mem_univ z)

/-- The weighted inner product on a submodule of entire functions. -/
@[instance_reducible] def inceCore (ξ : ℝ) (W : Submodule ℂ entireSubmodule) :
    InnerProductSpace.Core ℂ W where
  inner f g := inceInner ξ (f : entireSubmodule) (g : entireSubmodule)
  conj_inner_symm f g := by
    simp only [inceInner]
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  re_inner_nonneg f := by
    change 0 ≤ Complex.re _
    rw [inceInner_self, Complex.ofReal_re]
    exact intervalIntegral.integral_nonneg (by positivity)
      fun x _ => mul_nonneg (inceWeight_pos ξ x).le (sq_nonneg _)
  add_left f g h := by
    have hf : Continuous ((f : entireSubmodule) : ℂ → ℂ) :=
      (mem_entireSubmodule.mp (f : entireSubmodule).2).continuous
    have hg : Continuous ((g : entireSubmodule) : ℂ → ℂ) :=
      (mem_entireSubmodule.mp (g : entireSubmodule).2).continuous
    have hh : Continuous ((h : entireSubmodule) : ℂ → ℂ) :=
      (mem_entireSubmodule.mp (h : entireSubmodule).2).continuous
    simp only [inceInner, Submodule.coe_add, Pi.add_apply, map_add, add_mul, mul_add]
    exact intervalIntegral.integral_add
      ((continuous_inceIntegrand ξ hf hh).intervalIntegrable _ _)
      ((continuous_inceIntegrand ξ hg hh).intervalIntegrable _ _)
  smul_left f g r := by
    simp only [inceInner, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  definite f hf := by
    rw [inceInner_self, Complex.ofReal_eq_zero] at hf
    have hc : Continuous ((f : entireSubmodule) : ℂ → ℂ) :=
      (mem_entireSubmodule.mp (f : entireSubmodule).2).continuous
    have h0 : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ((f : entireSubmodule) : ℂ → ℂ) x = 0 := by
      intro c hc'
      by_contra hne
      have := intervalIntegral.integral_pos (f := fun x => inceWeight ξ x *
          ‖((f : entireSubmodule) : ℂ → ℂ) x‖ ^ 2) (a := 0) (b := 2 * Real.pi)
        (by positivity) ((continuous_inceWeight ξ).mul
          ((hc.comp Complex.continuous_ofReal).norm.pow 2)).continuousOn
        (fun x _ => mul_nonneg (inceWeight_pos ξ x).le (sq_nonneg _))
        ⟨c, hc', mul_pos (inceWeight_pos ξ c) (by positivity)⟩
      linarith
    have := eq_zero_of_eq_zero_Icc (mem_entireSubmodule.mp (f : entireSubmodule).2) h0
    exact Subtype.ext (Subtype.ext this)

/-- The `2π`-periodic entire functions. -/
def periodicSubmodule : Submodule ℂ entireSubmodule where
  carrier := {f | ∀ z, (f : ℂ → ℂ) (z + 2 * Real.pi) = (f : ℂ → ℂ) z}
  add_mem' hf hg z := by simp only [Submodule.coe_add, Pi.add_apply, hf z, hg z]
  zero_mem' z := rfl
  smul_mem' c f hf z := by simp only [Submodule.coe_smul, Pi.smul_apply, hf z]

/-- Membership in the periodic submodule means invariance under translation by `2π`. -/
theorem mem_periodicSubmodule {f : entireSubmodule} :
    f ∈ periodicSubmodule ↔ ∀ z, (f : ℂ → ℂ) (z + 2 * Real.pi) = (f : ℂ → ℂ) z := by rfl

/-- Every element of the Ince cosine span is `2π`-periodic. -/
theorem cosSpan_le_periodic (p : ℕ) : cosSpan p ≤ periodicSubmodule :=
  Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    refine mem_periodicSubmodule.mpr fun z => ?_
    simp only [cosE_apply]
    rw [mul_add, show ((k : ℕ) : ℂ) * (2 * Real.pi) = ((k : ℕ) : ℂ) * (2 * Real.pi) from rfl,
      Complex.cos_add_nat_mul_two_pi])

/-- Every element of the Ince sine span is `2π`-periodic. -/
theorem sinSpan_le_periodic (p : ℕ) : sinSpan p ≤ periodicSubmodule :=
  Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    refine mem_periodicSubmodule.mpr fun z => ?_
    simp only [sinE_apply]
    rw [mul_add, Complex.sin_add_nat_mul_two_pi])

/-- The derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem deriv_add_two_pi {f : ℂ → ℂ} (hf : ∀ z, f (z + 2 * Real.pi) = f z) (z : ℂ) :
    deriv f (z + 2 * Real.pi) = deriv f z := by
  rw [← deriv_comp_add_const, show (fun z => f (z + 2 * Real.pi)) = f from funext hf]

/-- **Lagrange identity.** Ince's operator is symmetric for the weighted inner product on
`2π`-periodic entire functions, for real `ξ` and `p`. -/
theorem inceInner_inceOp (ξ p : ℝ) {f g : entireSubmodule} (hf : f ∈ periodicSubmodule)
    (hg : g ∈ periodicSubmodule) :
    inceInner ξ (inceOp ξ p f : entireSubmodule) g =
      inceInner ξ f (inceOp ξ p g : entireSubmodule) := by
  have df : Differentiable ℂ (f : ℂ → ℂ) := mem_entireSubmodule.mp f.2
  have dg : Differentiable ℂ (g : ℂ → ℂ) := mem_entireSubmodule.mp g.2
  have hF := mem_periodicSubmodule.mp hf
  have hG := mem_periodicSubmodule.mp hg
  let W : ℝ → ℂ := fun x => (inceWeight ξ x : ℂ) *
    (starRingEnd ℂ ((f : ℂ → ℂ) x) * deriv (g : ℂ → ℂ) x -
      starRingEnd ℂ (deriv (f : ℂ → ℂ) x) * (g : ℂ → ℂ) x)
  have hd : ∀ (H : ℂ → ℂ), Differentiable ℂ H → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => H t) (deriv H x) x ∧
        HasDerivAt (fun t : ℝ => starRingEnd ℂ (H t)) (starRingEnd ℂ (deriv H x)) x :=
    fun H hH x => ⟨(hH x).hasDerivAt.comp_ofReal, by
      simpa only [Complex.star_def] using HasDerivAt.star (hH x).hasDerivAt.comp_ofReal⟩
  have hρ : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (inceWeight ξ t : ℂ))
      ((ξ * Real.sin (2 * x) * inceWeight ξ x : ℝ) : ℂ) x :=
    fun x => (hasDerivAt_inceWeight ξ x).ofReal_comp
  have hW : ∀ x : ℝ, HasDerivAt W
      ((inceWeight ξ x : ℂ) * (starRingEnd ℂ ((inceOp ξ p f : ℂ → ℂ) x) * (g : ℂ → ℂ) x) -
        (inceWeight ξ x : ℂ) * (starRingEnd ℂ ((f : ℂ → ℂ) x) * (inceOp ξ p g : ℂ → ℂ) x)) x := by
    intro x
    obtain ⟨-, f1c⟩ := hd _ df x
    obtain ⟨-, f2c⟩ := hd _ df.deriv x
    obtain ⟨g1, -⟩ := hd _ dg x
    obtain ⟨g2, -⟩ := hd _ dg.deriv x
    refine ((hρ x).mul ((f1c.mul g2).sub (f2c.mul g1))).congr_deriv ?_
    rw [inceOp_apply, inceOp_apply]
    have hs : Complex.sin (2 * (x : ℂ)) = (Real.sin (2 * x) : ℂ) := by push_cast; ring
    have hc : Complex.cos (2 * (x : ℂ)) = (Real.cos (2 * x) : ℂ) := by push_cast; ring
    simp only [Pi.mul_apply, Pi.sub_apply, hs, hc, map_neg, map_sub, map_add, map_mul,
      Complex.conj_ofReal]
    push_cast
    ring
  have hint : ∀ (H₁ H₂ : entireSubmodule), IntervalIntegrable (fun x : ℝ =>
      (inceWeight ξ x : ℂ) * (starRingEnd ℂ ((H₁ : ℂ → ℂ) x) * (H₂ : ℂ → ℂ) x))
      MeasureTheory.volume 0 (2 * Real.pi) := fun H₁ H₂ =>
    (continuous_inceIntegrand ξ (mem_entireSubmodule.mp H₁.2).continuous
      (mem_entireSubmodule.mp H₂.2).continuous).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hW x)
    ((hint (inceOp ξ p f) g).sub (hint f (inceOp ξ p g)))
  rw [intervalIntegral.integral_sub (hint _ _) (hint _ _)] at hFTC
  have hper : W (2 * Real.pi) = W 0 := by
    have h2 : ((2 * Real.pi : ℝ) : ℂ) = (0 : ℂ) + 2 * Real.pi := by push_cast; ring
    have hw : inceWeight ξ (2 * Real.pi) = inceWeight ξ 0 := by
      simp only [inceWeight, mul_zero, Real.cos_zero]
      rw [show 2 * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_nat_mul_two_pi]
    simp only [W, hw, h2, hF, hG, deriv_add_two_pi hF, deriv_add_two_pi hG, Complex.ofReal_zero]
  rw [hper, sub_self] at hFTC
  exact sub_eq_zero.mp hFTC

/-- Reflection `u ↦ conj ∘ u ∘ conj` preserves solutions of Ince's equation with real
parameters. -/
theorem IsInceSolution.conj_conj {ξ η p : ℝ} {u : ℂ → ℂ} (hu : IsInceSolution ξ η p u) :
    IsInceSolution ξ η p (starRingEnd ℂ ∘ u ∘ starRingEnd ℂ) := by
  have hd : Differentiable ℂ (starRingEnd ℂ ∘ u ∘ starRingEnd ℂ) := fun z => by
    simpa using (hu.1 (starRingEnd ℂ z)).conj_conj
  refine ⟨hd, fun z => ?_⟩
  rw [deriv_conj_conj]
  have h := (hu.2 (starRingEnd ℂ z)).conj_conj
  rw [Complex.conj_conj] at h
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, map_sub, map_neg, map_mul, Complex.conj_ofReal,
    ← Complex.sin_conj, ← Complex.cos_conj, map_ofNat, Complex.conj_conj]

/-- The even entire functions. -/
def evenSubmodule : Submodule ℂ entireSubmodule where
  carrier := {f | ∀ z, (f : ℂ → ℂ) (-z) = (f : ℂ → ℂ) z}
  add_mem' hf hg z := by simp only [Submodule.coe_add, Pi.add_apply, hf z, hg z]
  zero_mem' z := rfl
  smul_mem' c f hf z := by simp only [Submodule.coe_smul, Pi.smul_apply, hf z]

/-- The odd entire functions. -/
def oddSubmodule : Submodule ℂ entireSubmodule where
  carrier := {f | ∀ z, (f : ℂ → ℂ) (-z) = -(f : ℂ → ℂ) z}
  add_mem' hf hg z := by simp only [Submodule.coe_add, Pi.add_apply, hf z, hg z, neg_add]
  zero_mem' z := by simp
  smul_mem' c f hf z := by simp only [Submodule.coe_smul, Pi.smul_apply, hf z, smul_neg]

/-- Every element of the Ince cosine span is even. -/
theorem cosSpan_le_even (p : ℕ) : cosSpan p ≤ evenSubmodule :=
  Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩ z
    simp only [cosE_apply, mul_neg, Complex.cos_neg])

/-- Every element of the Ince sine span is odd. -/
theorem sinSpan_le_odd (p : ℕ) : sinSpan p ≤ oddSubmodule :=
  Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩ z
    simp only [sinE_apply, mul_neg, Complex.sin_neg])

/-- Two even solutions with the same `η` are proportional. -/
theorem eq_mul_of_even {ξ η p : ℂ} {f g : ℂ → ℂ} (hs : IsInceSolution ξ η p f)
    (hne : ∃ z, f z ≠ 0) (he : ∀ z, f (-z) = f z) (hs' : IsInceSolution ξ η p g)
    (he' : ∀ z, g (-z) = g z) : ∀ z, g z = g 0 / f 0 * f z := by
  have hf0 : f 0 ≠ 0 := fun h0 => hs.deriv_ne_zero hne h0 (deriv_zero_of_even' he)
  have hD := hs'.linear_comb hs 1 (-(g 0 / f 0))
  have hev : ∀ z, (fun z => 1 * g z + -(g 0 / f 0) * f z) (-z) =
      (fun z => 1 * g z + -(g 0 / f 0) * f z) z := fun z => by simp only [he, he']
  have h0 : (fun z => 1 * g z + -(g 0 / f 0) * f z) 0 = 0 := by
    simp only; field_simp; ring
  intro z
  have := congrFun (hD.eq_zero_of h0 (deriv_zero_of_even' hev)) z
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- Two odd solutions with the same `η` are proportional. -/
theorem eq_mul_of_odd {ξ η p : ℂ} {f g : ℂ → ℂ} (hs : IsInceSolution ξ η p f)
    (hne : ∃ z, f z ≠ 0) (ho : ∀ z, f (-z) = -f z) (hs' : IsInceSolution ξ η p g)
    (ho' : ∀ z, g (-z) = -g z) : ∀ z, g z = deriv g 0 / deriv f 0 * f z := by
  have hz : ∀ {h : ℂ → ℂ}, (∀ z, h (-z) = -h z) → h 0 = 0 := fun {h} hh => by
    have := hh 0; rw [neg_zero] at this; linear_combination this / 2
  have hf0 := hs.deriv_ne_zero hne (hz ho)
  set s := deriv g 0 / deriv f 0
  have hD := hs'.linear_comb hs 1 (-s)
  have h0 : (fun z => 1 * g z + -s * f z) 0 = 0 := by simp only [hz ho, hz ho']; ring
  have hh : HasDerivAt (fun z => 1 * g z + -s * f z) (1 * deriv g 0 + -s * deriv f 0) 0 :=
    ((hs'.1 0).hasDerivAt.const_mul 1).add ((hs.1 0).hasDerivAt.const_mul (-s))
  have h1 : deriv (fun z => 1 * g z + -s * f z) 0 = 0 := by
    rw [hh.deriv]; simp only [s]; field_simp; ring
  intro z
  have := congrFun (hD.eq_zero_of h0 h1) z
  simp only [Pi.zero_apply] at this
  linear_combination this

/-- **Real coefficients (generic form).** Let `u = ∑_{k ∈ K} c_k φ_k` solve Ince's equation with
real parameters, where each `φ_k` satisfies `conj (φ_k (conj z)) = φ_k z`. Then there is a
nontrivial solution `∑_{k ∈ K} A_k φ_k` with real `A_k`. -/
theorem exists_real_solution {ξ η : ℝ} {p : ℕ} {K : Finset ℕ} {φ : ℕ → ℂ → ℂ}
    (hφ : ∀ k z, starRingEnd ℂ (φ k (starRingEnd ℂ z)) = φ k z) {c : ℕ → ℂ} {u : ℂ → ℂ}
    (hu : ∀ z, u z = ∑ k ∈ K, c k * φ k z) (hs : IsInceSolution ξ η p u) (hne : ∃ z, u z ≠ 0) :
    ∃ F : ℂ → ℂ, (∃ A : ℕ → ℝ, ∀ z, F z = ∑ k ∈ K, (A k : ℂ) * φ k z) ∧ (∃ z, F z ≠ 0) ∧
      IsInceSolution ξ η p F := by
  have hs' : IsInceSolution ξ η ((p : ℝ) : ℂ) u := by simpa using hs
  have hg := hs'.conj_conj
  simp only [Complex.ofReal_natCast] at hg
  set g := starRingEnd ℂ ∘ u ∘ starRingEnd ℂ
  have hgz : ∀ z, g z = ∑ k ∈ K, starRingEnd ℂ (c k) * φ k z := fun z => by
    simp only [g, Function.comp_apply, hu, map_sum, map_mul, hφ]
  have h1 := hs.linear_comb hg 1 1
  have h2 := hs.linear_comb hg (-I) I
  obtain ⟨z₀, hz₀⟩ := hne
  by_cases hF1 : ∃ z, 1 * u z + 1 * g z ≠ 0
  · refine ⟨_, ⟨fun k => 2 * (c k).re, fun z => ?_⟩, hF1, h1⟩
    rw [hu, hgz, one_mul, one_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul, Complex.add_conj]
  · refine ⟨_, ⟨fun k => 2 * (c k).im, fun z => ?_⟩, ?_, h2⟩
    · rw [hu, hgz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := Complex.sub_conj (c k)
      push_cast at this ⊢
      linear_combination (-I * φ k z) * this + (-2 * (c k).im * φ k z) * Complex.I_sq
    · push Not at hF1
      refine ⟨z₀, fun h => hz₀ ?_⟩
      have := hF1 z₀
      linear_combination (1 / 2 : ℂ) * this + (I / 2) * h +
        ((u z₀ - g z₀) / 2) * Complex.I_sq

/-- An eigenfunction of `inceOp` solves Ince's equation. -/
theorem isInceSolution_of_inceOp_eq {ξ η p : ℂ} {f : entireSubmodule}
    (h : inceOp ξ p f = η • f) : IsInceSolution ξ η p (f : ℂ → ℂ) := by
  have hf : Differentiable ℂ (f : ℂ → ℂ) := mem_entireSubmodule.mp f.2
  refine ⟨hf, fun z => (hf.deriv z).hasDerivAt.congr_deriv ?_⟩
  have := congrFun (congrArg Subtype.val h) z
  rw [inceOp_apply] at this
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  linear_combination -this

/-- **Spectral theorem for Ince's operator** on an invariant finite-dimensional space `W` of
`2π`-periodic entire functions on which solutions with the same `η` are proportional: there
are `dim W` distinct real eigenvalues with eigenfunctions in `W`. -/
theorem exists_eigen_of_submodule (ξ : ℝ) (p : ℕ) (W : Submodule ℂ entireSubmodule)
    [FiniteDimensional ℂ W] (hinv : ∀ f ∈ W, inceOp ξ p f ∈ W) (hper : W ≤ periodicSubmodule)
    (hprop : ∀ (η : ℂ) (f g : W), IsInceSolution ξ η p ((f : entireSubmodule) : ℂ → ℂ) →
      (∃ z, ((f : entireSubmodule) : ℂ → ℂ) z ≠ 0) →
      IsInceSolution ξ η p ((g : entireSubmodule) : ℂ → ℂ) →
      ∃ c : ℂ, ∀ z, ((g : entireSubmodule) : ℂ → ℂ) z = c * ((f : entireSubmodule) : ℂ → ℂ) z)
    {n : ℕ} (hn : Module.finrank ℂ W = n) :
    ∃ η : Fin n → ℝ, Function.Injective η ∧ ∃ u : Fin n → W, ∀ i,
      IsInceSolution ξ (η i) p ((u i : entireSubmodule) : ℂ → ℂ) ∧
        ∃ z, ((u i : entireSubmodule) : ℂ → ℂ) z ≠ 0 := by
  let cd := inceCore ξ W
  let _ : NormedAddCommGroup W := cd.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ W := InnerProductSpace.ofCore _
  let T : W →ₗ[ℂ] W := (inceOp ξ p).restrict hinv
  have hT : T.IsSymmetric := fun f g =>
    inceInner_inceOp ξ p (hper f.2) (hper g.2)
  set e := hT.eigenvectorBasis hn
  set μ := hT.eigenvalues hn
  have hsol : ∀ i, IsInceSolution ξ (μ i) p ((e i : entireSubmodule) : ℂ → ℂ) := fun i => by
    have h := hT.apply_eigenvectorBasis hn i
    exact isInceSolution_of_inceOp_eq (congrArg Subtype.val h)
  have hne : ∀ i, ∃ z, ((e i : entireSubmodule) : ℂ → ℂ) z ≠ 0 := fun i => by
    by_contra h
    push Not at h
    have h0 : e i = 0 := Subtype.ext (Subtype.ext (funext h))
    have := e.orthonormal.1 i
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  refine ⟨μ, fun i j hij => ?_, e, fun i => ⟨hsol i, hne i⟩⟩
  by_contra hne'
  have hsj := hsol j
  rw [← hij] at hsj
  obtain ⟨c, hc⟩ := hprop _ (e i) (e j) (hsol i) (hne i) hsj
  have hej : e j = c • e i := Subtype.ext (Subtype.ext (funext hc))
  have h0 : inner ℂ (e i) (e j) = 0 := e.orthonormal.2 hne'
  rw [hej, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i] at h0
  norm_num at h0
  obtain ⟨z, hz⟩ := hne j
  exact hz (by rw [hc, h0, zero_mul])

/-- Elements of a span of `φ_k`, `k ∈ K`, as finite sums over `K ⊆ ℕ`. -/
theorem exists_sum_of_mem_span {K : Finset ℕ} {b : ℕ → entireSubmodule} {f : entireSubmodule}
    (hf : f ∈ Submodule.span ℂ (Set.range fun k : K => b k)) :
    ∃ c : ℕ → ℂ, ∀ z, (f : ℂ → ℂ) z = ∑ k ∈ K, c k * (b k : ℂ → ℂ) z := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp hf
  refine ⟨fun k => if h : k ∈ K then c ⟨k, h⟩ else 0, fun z => ?_⟩
  rw [← hc, Submodule.coe_sum, Finset.sum_apply,
    ← Finset.sum_coe_sort K (fun k => (if h : k ∈ K then c ⟨k, h⟩ else 0) * (b k : ℂ → ℂ) z)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, k.2, ↓reduceDIte]

/-- **Enough eigenvalues (cosine case).** For real `ξ` there are `|inceFrequencies p|` distinct
real `η` with nontrivial cosine Ince polynomial solutions. -/
theorem cos_eigen (p : ℕ) (ξ : ℝ) :
    ∃ η : inceFrequencies p → ℝ, Function.Injective η ∧ ∃ F : inceFrequencies p → ℂ → ℂ,
      ∀ k, IsInceCosPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k) := by
  have : FiniteDimensional ℂ (cosSpan p) := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hn : Module.finrank ℂ (cosSpan p) = Fintype.card (inceFrequencies p) :=
    finrank_span_eq_card (linearIndependent_cosE p)
  obtain ⟨μ, hμ, u, hu⟩ := exists_eigen_of_submodule ξ p (cosSpan p)
    (fun f hf => inceOp_mem_cosSpan ξ p hf) (cosSpan_le_periodic p)
    (fun η f g hf hne hg => ⟨_, eq_mul_of_even hf hne (cosSpan_le_even p f.2) hg
      (cosSpan_le_even p g.2)⟩) hn
  set σ := Fintype.equivFin (inceFrequencies p)
  have key : ∀ k : inceFrequencies p, ∃ F : ℂ → ℂ, IsInceCosPoly p F ∧ (∃ z, F z ≠ 0) ∧
      IsInceSolution ξ (μ (σ k)) p F := fun k => by
    have hm : ((u (σ k)) : entireSubmodule) ∈
        Submodule.span ℂ (Set.range fun j : inceFrequencies p => cosE (j : ℕ)) := (u (σ k)).2
    obtain ⟨c, hc⟩ := exists_sum_of_mem_span (b := fun j : ℕ => cosE j) hm
    obtain ⟨F, ⟨A, hA⟩, hF, hs⟩ := exists_real_solution (φ := fun k z => Complex.cos (k * z))
      (fun k z => by simp only [← Complex.cos_conj, map_mul, map_natCast, Complex.conj_conj])
      (u := ((u (σ k) : entireSubmodule) : ℂ → ℂ)) (fun z => by rw [hc z]; rfl)
      (hu (σ k)).1 (hu (σ k)).2
    exact ⟨F, ⟨A, hA⟩, hF, hs⟩
  choose F hF using key
  exact ⟨fun k => μ (σ k), hμ.comp σ.injective, F, hF⟩

/-- **Enough eigenvalues (sine case).** For real `ξ` there are `|{k ∈ inceFrequencies p | 1 ≤ k}|`
distinct real `η` with nontrivial sine Ince polynomial solutions. -/
theorem sin_eigen (p : ℕ) (ξ : ℝ) :
    ∃ η : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℝ, Function.Injective η ∧
      ∃ F : ((inceFrequencies p).filter (fun k => 1 ≤ k)) → ℂ → ℂ,
        ∀ k, IsInceSinPoly p (F k) ∧ (∃ z, F k z ≠ 0) ∧ IsInceSolution ξ (η k) p (F k) := by
  have : FiniteDimensional ℂ (sinSpan p) := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hn : Module.finrank ℂ (sinSpan p) =
      Fintype.card ((inceFrequencies p).filter (fun k => 1 ≤ k)) :=
    finrank_span_eq_card (linearIndependent_sinE p)
  obtain ⟨μ, hμ, u, hu⟩ := exists_eigen_of_submodule ξ p (sinSpan p)
    (fun f hf => inceOp_mem_sinSpan ξ p hf) (sinSpan_le_periodic p)
    (fun η f g hf hne hg => ⟨_, eq_mul_of_odd hf hne (sinSpan_le_odd p f.2) hg
      (sinSpan_le_odd p g.2)⟩) hn
  set σ := Fintype.equivFin ((inceFrequencies p).filter (fun k => 1 ≤ k))
  have key : ∀ k : (inceFrequencies p).filter (fun k => 1 ≤ k), ∃ F : ℂ → ℂ,
      IsInceSinPoly p F ∧ (∃ z, F z ≠ 0) ∧ IsInceSolution ξ (μ (σ k)) p F := fun k => by
    have hm : ((u (σ k)) : entireSubmodule) ∈ Submodule.span ℂ
        (Set.range fun j : (inceFrequencies p).filter (fun k => 1 ≤ k) => sinE (j : ℕ)) :=
      (u (σ k)).2
    obtain ⟨c, hc⟩ := exists_sum_of_mem_span (b := fun j : ℕ => sinE j) hm
    obtain ⟨F, ⟨A, hA⟩, hF, hs⟩ := exists_real_solution (φ := fun k z => Complex.sin (k * z))
      (fun k z => by simp only [← Complex.sin_conj, map_mul, map_natCast, Complex.conj_conj])
      (u := ((u (σ k) : entireSubmodule) : ℂ → ℂ)) (fun z => by rw [hc z]; rfl)
      (hu (σ k)).1 (hu (σ k)).2
    refine ⟨F, ⟨fun j => if 1 ≤ j then A j else 0, fun z => ?_⟩, hF, hs⟩
    rw [hA z, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  choose F hF using key
  exact ⟨fun k => μ (σ k), hμ.comp σ.injective, F, hF⟩

/-- **Ince polynomials `C_p^m` and eigenvalues `a_p^m`** (DLMF §28.31(ii), 28.31.10, 28.31.12):
the statement of `inceC_spec`. -/
theorem inceC_spec_aux {p m : ℕ} (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceCosPoly p (fun z => inceC p m z ξ) ∧
      IsInceSolution ξ (inceA p m ξ) p (fun z => inceC p m z ξ) ∧
      zerosIco (fun z => inceC p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceC p m x ξ = 0 → deriv (fun z => inceC p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m x ξ ^ 2 = 1 ∧
      0 < (inceC p m 0 ξ).re ∧
      (∀ m' : ℕ, m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceA p m' ξ ≠ inceA p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceCosPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceA p m' ξ) :=
  inceC_spec_of_eigen (cos_eigen p ξ) hm hpm

/-- **Ince polynomials `S_p^m` and eigenvalues `b_p^m`** (DLMF §28.31(ii), 28.31.11, 28.31.12):
the statement of `inceS_spec`. -/
theorem inceS_spec_aux {p m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ p) (hpm : m % 2 = p % 2) (ξ : ℝ) :
    IsInceSinPoly p (fun z => inceS p m z ξ) ∧
      IsInceSolution ξ (inceB p m ξ) p (fun z => inceS p m z ξ) ∧
      zerosIco (fun z => inceS p m z ξ) = m ∧
      (∀ x : ℝ, x ∈ Ico 0 Real.pi → inceS p m x ξ = 0 → deriv (fun z => inceS p m z ξ) x ≠ 0) ∧
      (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m x ξ ^ 2 = 1 ∧
      0 < (deriv (fun z => inceS p m z ξ) 0).re ∧
      (∀ m' : ℕ, 1 ≤ m' → m' ≤ p → m' % 2 = p % 2 → m' ≠ m → inceB p m' ξ ≠ inceB p m ξ) ∧
      (∀ η : ℂ, (∃ f, IsInceSinPoly p f ∧ (∃ z, f z ≠ 0) ∧ IsInceSolution ξ η p f) →
        ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ p ∧ m' % 2 = p % 2 ∧ η = inceB p m' ξ) :=
  inceS_spec_of_eigen (sin_eigen p ξ) hm1 hm hpm

end DLMF.Mathieu
