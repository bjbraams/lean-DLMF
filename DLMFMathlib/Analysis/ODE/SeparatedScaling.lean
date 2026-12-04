/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Meromorphic equations admitting a separated scaling

An open family and a nonconstant scaling are essential: one fixed solution of
one fixed equation supplies no classification. The potential formulation retains
the quotient `P''/P`, avoiding a demand that the canonical solution itself be
meromorphic at an irregular singularity. Source: Olver, *Asymptotics and Special
Functions*, Chapter 12, Theorem 14.1, pp. 475–476.
-/

public noncomputable section

open Set Filter
open scoped Topology

namespace Complex

/-- A function `a * u ^ 2 + b` vanishing near a point has `a = 0` and `b = 0`. -/
theorem eq_zero_of_eventually_mul_sq_add_eq_zero {a b u₀ : ℂ}
    (h : ∀ᶠ u in 𝓝 u₀, a * u ^ 2 + b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  set δ : ℂ := ((ε / 3 : ℝ) : ℂ)
  have hδ : δ ≠ 0 := by simp [δ, hε.ne']
  have hδn : ‖δ‖ = ε / 3 := by simp [δ, abs_of_pos hε]
  have h0 := hball (y := u₀) (by simpa using hε)
  have h1 := hball (y := u₀ + δ) (by rw [dist_eq_norm]; simp [hδn]; linarith)
  have h2 := hball (y := u₀ + 2 * δ) (by
    rw [dist_eq_norm]; simp [hδn]; linarith)
  have ha : a * δ ^ 2 = 0 := by linear_combination (h2 - 2 * h1 + h0) / 2
  have ha' : a = 0 := by simpa [hδ] using ha
  exact ⟨ha', by simpa [ha'] using h0⟩

/-- Logarithmic differentiation of `ω ^ e = α * u ^ 2 + β`. -/
theorem eventually_zpow_deriv_relation {ω : ℂ → ℂ} {u₀ α β : ℂ} {e : ℤ}
    (hω : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℂ ω u) (hne : ∀ᶠ u in 𝓝 u₀, ω u ≠ 0)
    (h : ∀ᶠ u in 𝓝 u₀, ω u ^ e = α * u ^ 2 + β) :
    ∀ᶠ u in 𝓝 u₀, e * deriv ω u * (α * u ^ 2 + β) = 2 * α * u * ω u := by
  filter_upwards [hω, hne, h, h.eventually_nhds] with u hdu hu hu' hloc
  have hd1 : HasDerivAt (fun v => ω v ^ e) (e * ω u ^ (e - 1) * deriv ω u) u :=
    (hasDerivAt_zpow e (ω u) (Or.inl hu)).comp u hdu.hasDerivAt
  have hd2 : HasDerivAt (fun v : ℂ => α * v ^ 2 + β) (α * (2 * u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul α).add_const β
  have heq : e * ω u ^ (e - 1) * deriv ω u = α * (2 * u) := by
    rw [← hd1.deriv, ← hd2.deriv]
    exact Filter.EventuallyEq.deriv_eq hloc
  rw [← hu', zpow_sub_one₀ hu] at *
  calc (e : ℂ) * deriv ω u * ω u ^ e = (e * (ω u ^ e * (ω u)⁻¹) * deriv ω u) * ω u := by
        field_simp
    _ = _ := by rw [heq]; ring

/-- A nonconstant analytic function does not have identically vanishing derivative near a
point. -/
theorem not_eventually_deriv_eq_zero {ω : ℂ → ℂ} {U : Set ℂ} {u₀ : ℂ}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U) (hω : AnalyticOnNhd ℂ ω U)
    (hnonconstant : ¬ ω =ᶠ[𝓝 u₀] fun _ => ω u₀) :
    ¬ ∀ᶠ u in 𝓝 u₀, deriv ω u = 0 := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.and (hU.mem_nhds hu₀))
  apply hnonconstant
  have hb : Metric.ball u₀ ε ∈ 𝓝 u₀ := Metric.ball_mem_nhds u₀ hε
  have hsub : ∀ y ∈ Metric.ball u₀ ε, deriv ω y = 0 ∧ y ∈ U := fun y hy => hball hy
  have := (Metric.isOpen_ball).eqOn_of_deriv_eq (convex_ball u₀ ε).isPreconnected
    (f := ω) (g := fun _ => ω u₀)
    (fun y hy => ((hω y (hsub y hy).2).differentiableAt).differentiableWithinAt)
    (differentiableOn_const _)
    (fun y hy => by simp [(hsub y hy).1]) (Metric.mem_ball_self hε) rfl
  exact Filter.eventuallyEq_of_mem hb this


section CoefficientComparison

variable {ω : ℂ → ℂ} {U : Set ℂ} {u₀ : ℂ} {F H K : ℕ → ℂ} {N : ℕ}

/-- A coefficient identity with exponent zero forces `F n = 0` and `H n = K n`. -/
theorem coefficient_of_exponent_eq_zero (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hrel : ∀ u ∈ U, ∀ n, u ^ 2 * F n + H n = ω u ^ ((n : ℤ) + 2 - N) * K n)
    {n : ℕ} (he : (n : ℤ) + 2 - N = 0) : F n = 0 ∧ H n = K n := by
  have h := eq_zero_of_eventually_mul_sq_add_eq_zero (a := F n) (b := H n - K n) (u₀ := u₀)
    (by
      filter_upwards [hU.mem_nhds hu₀] with u hu
      have := hrel u hu n
      rw [he, zpow_zero, one_mul] at this
      linear_combination this)
  exact ⟨h.1, sub_eq_zero.1 h.2⟩

/-- A nonzero `F n` forces a nonzero `K n`. -/
theorem coefficient_ne_zero_of_ne_zero (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hrel : ∀ u ∈ U, ∀ n, u ^ 2 * F n + H n = ω u ^ ((n : ℤ) + 2 - N) * K n)
    {n : ℕ} (hF : F n ≠ 0) : K n ≠ 0 := by
  intro hK
  apply hF
  refine (eq_zero_of_eventually_mul_sq_add_eq_zero (b := H n) (u₀ := u₀) ?_).1
  filter_upwards [hU.mem_nhds hu₀] with u hu
  simpa [hK, mul_comm] using hrel u hu n

/-- A nonzero `K n` makes `ω ^ e` affine in `u ^ 2`, and logarithmic differentiation applies. -/
theorem eventually_coefficient_deriv_relation (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hω : AnalyticOnNhd ℂ ω U) (hωne : ∀ u ∈ U, ω u ≠ 0)
    (hrel : ∀ u ∈ U, ∀ n, u ^ 2 * F n + H n = ω u ^ ((n : ℤ) + 2 - N) * K n)
    {n : ℕ} (hK : K n ≠ 0) :
    ∀ᶠ u in 𝓝 u₀, ((n : ℤ) + 2 - N : ℤ) * deriv ω u * (F n / K n * u ^ 2 + H n / K n) =
      2 * (F n / K n) * u * ω u := by
  have hUn := hU.mem_nhds hu₀
  refine eventually_zpow_deriv_relation ?_ ?_ ?_
  · filter_upwards [hUn] with u hu using (hω u hu).differentiableAt
  · filter_upwards [hUn] with u hu using hωne u hu
  · filter_upwards [hUn] with u hu
    have := hrel u hu n
    field_simp
    linear_combination -this

/-- With nonzero exponent, a vanishing `F n` forces `K n = 0` and `H n = 0`, since otherwise
`ω ^ e` would be constant. -/
theorem coefficient_eq_zero_of_exponent_ne_zero (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hω : AnalyticOnNhd ℂ ω U) (hωne : ∀ u ∈ U, ω u ≠ 0)
    (hnonconstant : ¬ ω =ᶠ[𝓝 u₀] fun _ => ω u₀)
    (hrel : ∀ u ∈ U, ∀ n, u ^ 2 * F n + H n = ω u ^ ((n : ℤ) + 2 - N) * K n)
    {n : ℕ} (he : (n : ℤ) + 2 - N ≠ 0) (hF : F n = 0) : K n = 0 ∧ H n = 0 := by
  have hK : K n = 0 := by
    by_contra hK
    have h0 := hrel u₀ hu₀ n
    have hHK : H n / K n ≠ 0 := by
      rw [hF, mul_zero, zero_add] at h0
      rw [h0, mul_div_cancel_right₀ _ hK]
      exact zpow_ne_zero _ (hωne u₀ hu₀)
    apply not_eventually_deriv_eq_zero hU hu₀ hω hnonconstant
    filter_upwards [eventually_coefficient_deriv_relation hU hu₀ hω hωne hrel hK] with u hu
    rw [hF, zero_div, zero_mul, zero_add, mul_zero, zero_mul, zero_mul] at hu
    have he' : ((((n : ℤ) + 2 - N : ℤ)) : ℂ) ≠ 0 := by exact_mod_cast he
    rcases mul_eq_zero.1 hu with h | h
    · exact (mul_eq_zero.1 h).resolve_left he'
    · exact absurd h hHK
  refine ⟨hK, ?_⟩
  simpa [hF, hK] using hrel u₀ hu₀ n

/-- Two indices with nonzero `F` coincide. -/
theorem coefficient_index_unique (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hω : AnalyticOnNhd ℂ ω U) (hωne : ∀ u ∈ U, ω u ≠ 0)
    (hnonconstant : ¬ ω =ᶠ[𝓝 u₀] fun _ => ω u₀)
    (hrel : ∀ u ∈ U, ∀ n, u ^ 2 * F n + H n = ω u ^ ((n : ℤ) + 2 - N) * K n)
    {n₁ n₂ : ℕ} (hF₁ : F n₁ ≠ 0) (hF₂ : F n₂ ≠ 0) : n₁ = n₂ := by
  by_contra hne
  have hK₁ := coefficient_ne_zero_of_ne_zero hU hu₀ hrel hF₁
  have hK₂ := coefficient_ne_zero_of_ne_zero hU hu₀ hrel hF₂
  set e₁ : ℂ := (((n₁ : ℤ) + 2 - N : ℤ) : ℂ)
  set e₂ : ℂ := (((n₂ : ℤ) + 2 - N : ℤ) : ℂ)
  set α₁ := F n₁ / K n₁
  set α₂ := F n₂ / K n₂
  set β₁ := H n₁ / K n₁
  set β₂ := H n₂ / K n₂
  have hα₁ : α₁ ≠ 0 := div_ne_zero hF₁ hK₁
  have hα₂ : α₂ ≠ 0 := div_ne_zero hF₂ hK₂
  have he : e₁ - e₂ ≠ 0 := by
    simp only [e₁, e₂, sub_ne_zero]
    intro h
    have h' : ((n₁ : ℤ) + 2 - N : ℤ) = (n₂ : ℤ) + 2 - N := by exact_mod_cast h
    omega
  have hprod : ∀ᶠ u in 𝓝 u₀, deriv ω u *
      ((α₂ * e₁ * α₁ - α₁ * e₂ * α₂) * u ^ 2 + (α₂ * e₁ * β₁ - α₁ * e₂ * β₂)) = 0 := by
    filter_upwards [eventually_coefficient_deriv_relation hU hu₀ hω hωne hrel hK₁,
      eventually_coefficient_deriv_relation hU hu₀ hω hωne hrel hK₂] with u h₁ h₂
    linear_combination α₂ * h₁ - α₁ * h₂
  have hda : AnalyticAt ℂ (deriv ω) u₀ := (hω u₀ hu₀).deriv
  have hpa : AnalyticAt ℂ (fun u : ℂ =>
      (α₂ * e₁ * α₁ - α₁ * e₂ * α₂) * u ^ 2 + (α₂ * e₁ * β₁ - α₁ * e₂ * β₂)) u₀ := by
    fun_prop
  rcases hda.eventually_eq_zero_or_eventually_ne_zero with hd | hd
  · exact not_eventually_deriv_eq_zero hU hu₀ hω hnonconstant hd
  rcases hpa.eventually_eq_zero_or_eventually_ne_zero with hp | hp
  · have := (eq_zero_of_eventually_mul_sq_add_eq_zero hp).1
    have h' : α₁ * α₂ * (e₁ - e₂) = 0 := by linear_combination this
    simp [hα₁, hα₂, he] at h'
  obtain ⟨u, hu, hd', hp'⟩ :=
    ((hprod.filter_mono nhdsWithin_le_nhds).and (hd.and hp)).exists
  exact mul_ne_zero hd' hp' hu

end CoefficientComparison

section LaurentCoefficients

/-- Multiplying a meromorphic function by a sufficiently high power of `z` makes it analytic
at the origin. -/
theorem eventually_analyticAt_pow_mul {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    ∀ᶠ N in atTop, AnalyticAt ℂ (fun z => z ^ N * f z) 0 := by
  obtain ⟨n, hn⟩ := hf
  filter_upwards [eventually_ge_atTop n] with N hN
  have he : (fun z => z ^ N * f z) = fun z => z ^ (N - n) * ((z - 0) ^ n • f z) := by
    funext z
    rw [sub_zero, smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]
  rw [he]
  exact (analyticAt_id.pow _).mul hn

/-- The coefficients of a scalar series composed with a dilation. -/
theorem coeff_compContinuousLinearMap_smul_id (p : FormalMultilinearSeries ℂ ℂ ℂ) (c : ℂ)
    (n : ℕ) :
    (p.compContinuousLinearMap (c • ContinuousLinearMap.id ℂ ℂ)).coeff n =
      c ^ n * p.coeff n := by
  have hfun : ((c • ContinuousLinearMap.id ℂ ℂ) ∘ (1 : Fin n → ℂ)) = fun _ => c := by
    funext
    simp
  rw [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply, hfun,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]

/-- A function with a power series supported on two indices is the corresponding binomial. -/
theorem eventuallyEq_of_coeff_eq_zero {G : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt G p 0) {i j : ℕ} (hij : i ≠ j)
    (hzero : ∀ n, n ≠ i → n ≠ j → p.coeff n = 0) :
    G =ᶠ[𝓝 0] fun z => z ^ i * p.coeff i + z ^ j * p.coeff j := by
  filter_upwards [hasFPowerSeriesAt_iff.1 hp] with z hz
  rw [zero_add] at hz
  have hs : HasSum (fun n => z ^ n • p.coeff n)
      (∑ n ∈ ({i, j} : Finset ℕ), z ^ n • p.coeff n) := hasSum_sum_of_ne_finset_zero (by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hzero n hn.1 hn.2])
  rw [hz.unique hs, Finset.sum_pair hij, smul_eq_mul, smul_eq_mul]

/-- Dividing a binomial identity for `z ^ N * g z` by `z ^ N` off the origin. -/
theorem eventuallyEq_zpow_of_pow_mul {g : ℂ → ℂ} {N i j : ℕ} {A B : ℂ}
    (h : (fun z => z ^ N * g z) =ᶠ[𝓝 0] fun z => z ^ i * A + z ^ j * B) :
    g =ᶠ[𝓝[≠] 0] fun z => A * z ^ ((i : ℤ) - N) + B * z ^ ((j : ℤ) - N) := by
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
  have hz0 : z ≠ 0 := hz0
  rw [zpow_sub₀ hz0, zpow_sub₀ hz0]
  simp only [zpow_natCast]
  field_simp
  linear_combination hz

end LaurentCoefficients

/-- Comparison of power-series coefficients in the separated-scaling identity. -/
theorem separated_scaling_coeff_relation {f h Q ω : ℂ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    {pF pH pK : FormalMultilinearSeries ℂ ℂ ℂ}
    (hpF : HasFPowerSeriesAt (fun z => z ^ N * f z) pF 0)
    (hpH : HasFPowerSeriesAt (fun z => z ^ N * h z) pH 0)
    (hpK : HasFPowerSeriesAt (fun z => z ^ N * Q z) pK 0) {u : ℂ} (hω : ω u ≠ 0)
    (hscaled : (fun z => u ^ 2 * f z + h z) =ᶠ[𝓝[≠] 0]
        (fun z => ω u ^ 2 * Q (z * ω u))) (n : ℕ) :
    u ^ 2 * pF.coeff n + pH.coeff n = ω u ^ ((n : ℤ) + 2 - N) * pK.coeff n := by
  set L := ω u • ContinuousLinearMap.id ℂ ℂ
  have hL : HasFPowerSeriesAt (fun z => u ^ 2 * (z ^ N * f z) + z ^ N * h z)
      (u ^ 2 • pF + pH) 0 := (hpF.const_smul (c := u ^ 2)).add hpH
  have hK0 : HasFPowerSeriesAt (fun z => z ^ N * Q z) pK (L 0) := by simpa using hpK
  have hR : HasFPowerSeriesAt (fun z => ω u ^ ((2 : ℤ) - N) * ((ω u * z) ^ N * Q (ω u * z)))
      (ω u ^ ((2 : ℤ) - N) • pK.compContinuousLinearMap L) 0 :=
    (hK0.compContinuousLinearMap.const_smul).congr
      (Filter.Eventually.of_forall fun z => by simp [L])
  have hpunct : (fun z => u ^ 2 * (z ^ N * f z) + z ^ N * h z) =ᶠ[𝓝[≠] 0]
      (fun z => ω u ^ ((2 : ℤ) - N) * ((ω u * z) ^ N * Q (ω u * z))) := by
    filter_upwards [hscaled] with z hz
    rw [mul_comm z (ω u)] at hz
    rw [mul_pow, zpow_sub₀ hω, zpow_natCast]
    field_simp
    linear_combination z ^ N * hz
  have heq := hL.eq_formalMultilinearSeries_of_eventually hR
    (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hpunct (by simp [zero_pow (by omega : N ≠ 0)]))
  have hc : u ^ 2 * pF.coeff n + pH.coeff n =
      ω u ^ ((2 : ℤ) - N) * (pK.compContinuousLinearMap L).coeff n :=
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) heq
  rw [hc, coeff_compContinuousLinearMap_smul_id,
    show (n : ℤ) + 2 - N = (2 - N : ℤ) + n by ring, zpow_add₀ hω, zpow_natCast]
  ring

/-- A meromorphic potential admitting a nonconstant separated analytic scaling
on an open parameter family consists of one monomial and the Euler inverse-square
term. The normalization of the fixed canonical potential is retained as `alpha`.
Olver, Chapter 12, Theorem 14.1, pp. 475–476. -/
theorem exists_monomial_of_separated_scaling
    {f h Q ω : ℂ → ℂ} {U : Set ℂ} {u₀ : ℂ}
    (hU : IsOpen U) (hu₀ : u₀ ∈ U)
    (hf : MeromorphicAt f 0) (hh : MeromorphicAt h 0) (hQ : MeromorphicAt Q 0)
    (hfne : ¬ f =ᶠ[𝓝[≠] 0] 0)
    (hω : AnalyticOnNhd ℂ ω U) (hωne : ∀ u ∈ U, ω u ≠ 0)
    (hnonconstant : ¬ ω =ᶠ[𝓝 u₀] fun _ => ω u₀)
    (hscaled : ∀ u ∈ U,
      (fun z => u ^ 2 * f z + h z) =ᶠ[𝓝[≠] 0]
        (fun z => ω u ^ 2 * Q (z * ω u))) :
    ∃ (m : ℤ) (a b c α : ℂ), m ≠ -2 ∧ a ≠ 0 ∧ α ≠ 0 ∧
      f =ᶠ[𝓝[≠] 0] (fun z => a * z ^ m) ∧
      h =ᶠ[𝓝[≠] 0] (fun z => b * z ^ m + c / z ^ 2) ∧
      Q =ᶠ[𝓝[≠] 0] (fun z => α * z ^ m + c / z ^ 2) ∧
      ∀ᶠ u in 𝓝 u₀, α * ω u ^ (m + 2) = a * u ^ 2 + b := by
  obtain ⟨N, hN2, ⟨pF, hpF⟩, ⟨pH, hpH⟩, ⟨pK, hpK⟩⟩ := ((eventually_ge_atTop 2).and
    ((eventually_analyticAt_pow_mul hf).and ((eventually_analyticAt_pow_mul hh).and
      (eventually_analyticAt_pow_mul hQ)))).exists
  have hrel : ∀ u ∈ U, ∀ n, u ^ 2 * pF.coeff n + pH.coeff n =
      ω u ^ ((n : ℤ) + 2 - N) * pK.coeff n := fun u hu =>
    separated_scaling_coeff_relation (by omega) hpF hpH hpK (hωne u hu) (hscaled u hu)
  obtain ⟨n₀, hn₀⟩ : ∃ n, pF.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hfne
    filter_upwards [eventuallyEq_zpow_of_pow_mul (eventuallyEq_of_coeff_eq_zero hpF zero_ne_one
      fun n _ _ => hall n)] with z hz
    simp [hz, hall]
  set j := N - 2
  have hK₀ := coefficient_ne_zero_of_ne_zero hU hu₀ hrel hn₀
  have he₀ : (n₀ : ℤ) + 2 - N ≠ 0 := fun he =>
    hn₀ (coefficient_of_exponent_eq_zero hU hu₀ hrel he).1
  have hn₀j : n₀ ≠ j := by omega
  have hjN : (j : ℤ) - N = -2 := by omega
  have hjrel := coefficient_of_exponent_eq_zero hU hu₀ hrel (n := j) (by omega)
  have hFz : ∀ n, n ≠ n₀ → pF.coeff n = 0 := fun n hn => by
    by_contra hne
    exact hn (coefficient_index_unique hU hu₀ hω hωne hnonconstant hrel hne hn₀)
  have hHKz : ∀ n, n ≠ n₀ → n ≠ j → pK.coeff n = 0 ∧ pH.coeff n = 0 := fun n hn hnj =>
    coefficient_eq_zero_of_exponent_ne_zero hU hu₀ hω hωne hnonconstant hrel (by omega)
      (hFz n hn)
  have hfe := eventuallyEq_zpow_of_pow_mul
    (eventuallyEq_of_coeff_eq_zero hpF hn₀j fun n hn _ => hFz n hn)
  have hhe := eventuallyEq_zpow_of_pow_mul
    (eventuallyEq_of_coeff_eq_zero hpH hn₀j fun n hn hnj => (hHKz n hn hnj).2)
  have hQe := eventuallyEq_zpow_of_pow_mul
    (eventuallyEq_of_coeff_eq_zero hpK hn₀j fun n hn hnj => (hHKz n hn hnj).1)
  refine ⟨(n₀ : ℤ) - N, pF.coeff n₀, pH.coeff n₀, pK.coeff j, pK.coeff n₀, by omega, hn₀, hK₀,
    ?_, ?_, ?_, ?_⟩
  · filter_upwards [hfe] with z hz
    rw [hz, hFz j hn₀j.symm]
    ring
  · filter_upwards [hhe] with z hz
    rw [hz, hjN, hjrel.2, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  · filter_upwards [hQe] with z hz
    rw [hz, hjN, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  · filter_upwards [hU.mem_nhds hu₀] with u hu
    rw [show (n₀ : ℤ) - N + 2 = n₀ + 2 - N by ring]
    linear_combination -(hrel u hu n₀)

/-- Conversely the monomial/inverse-square family separates on any nonzero
scaling branch. This is the exact differential substitution, so zeros of the
canonical solution cause no quotient problem. Olver, Chapter 12,
(14.05)–(14.07), p. 475. -/
theorem monomial_scaled_solution {P : ℂ → ℂ} {z u a b c α ω : ℂ} {m : ℤ}
    (hz : z ≠ 0) (hω : ω ≠ 0) (hP : AnalyticAt ℂ P (z * ω))
    (heq : deriv (deriv P) (z * ω) =
      (α * (z * ω) ^ m + c / (z * ω) ^ 2) * P (z * ω))
    (hscale : α * ω ^ (m + 2) = a * u ^ 2 + b) :
    deriv (deriv (fun t : ℂ => P (t * ω))) z =
      (u ^ 2 * (a * z ^ m) + b * z ^ m + c / z ^ 2) * P (z * ω) := by
  let S := fun t : ℂ => t * ω
  have hS : AnalyticAt ℂ S z := analyticAt_id.mul analyticAt_const
  have hfirst : deriv S z = ω := by
    simpa only [S, id_eq, one_mul] using ((hasDerivAt_id z).mul_const ω).deriv
  have hsecond : deriv (deriv S) z = 0 := by
    have he : deriv S = fun _ => ω := by
      funext t
      simpa only [S, id_eq, one_mul] using ((hasDerivAt_id t).mul_const ω).deriv
    rw [he, deriv_const]
  have hd := iteratedDeriv_comp_two (f := S) (g := P) hP.contDiffAt hS.contDiffAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, Function.comp_def] at hd
  rw [hfirst, hsecond, heq] at hd
  simp only [mul_zero, add_zero, S] at hd
  rw [hd, mul_zpow]
  have hωpow : ω ^ m * ω ^ 2 = ω ^ (m + 2) := by
    rw [← zpow_ofNat ω 2, ← zpow_add₀ hω]
  calc
    (α * (z ^ m * ω ^ m) + c / (z * ω) ^ 2) * P (z * ω) * ω ^ 2 =
        (α * (ω ^ m * ω ^ 2) * z ^ m + c / z ^ 2) * P (z * ω) := by
          field_simp
    _ = _ := by rw [hωpow, hscale]; ring

end Complex
