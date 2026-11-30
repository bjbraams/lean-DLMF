/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# Analytic normal coordinates and level arcs at critical points

Let `p` be analytic at `a` with `p^{(k)}(a) = 0` for `0 < k < m` and
`c = p^{(m)}(a) / m! ≠ 0`. Then there is a biholomorphic coordinate `h` near `0` with
`h 0 = a`, prescribed derivative `h'(0) = d` for any `d` with `c d^m = 1`, and
`p (h u) = p a + u^m`. Consequently the level set `Im (p z - p a) = 0` near `a` consists of
the `2m` rays `t ↦ h (t exp (i k π / m))`, `0 ≤ t < R`. The normal form handles arbitrary
finite critical multiplicity, not only simple saddles.

Olver, *Asymptotics and Special Functions*, Chapter 4, §10, pp. 135–137..

The coordinate comes from TauCeti's local power normal form
`AnalyticAt.exists_openPartialHomeomorph_sub_eq_pow`, rotated so that its derivative is `d`.

## Main results

* `Complex.exists_sub_eq_pow_mul_of_iteratedDeriv`: Taylor's formula at a critical point.
* `Complex.exists_analytic_critical_normalForm`: the normal coordinate.
* `Complex.exists_critical_level_arcs`: the `2m` level rays.
-/

public noncomputable section

open Complex Filter Set
open scoped Topology

namespace Complex

/-- Taylor's formula at an order-`m` critical point: `p (a + w) - p a = w ^ m (c + w F w)`
near `w = 0`, with `F` analytic at `0`. -/
theorem exists_sub_eq_pow_mul_of_iteratedDeriv {p : ℂ → ℂ} {a c : ℂ} {m : ℕ}
    (hp : AnalyticAt ℂ p a) (hm : 0 < m)
    (hvanish : ∀ k : ℕ, 0 < k → k < m → iteratedDeriv k p a = 0)
    (hc : iteratedDeriv m p a / (m.factorial : ℂ) = c) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ᶠ w in 𝓝 0, p (a + w) - p a = w ^ m * (c + w * F w) := by
  have hp0 : AnalyticAt ℂ (fun w => p (a + w)) 0 := by
    have : AnalyticAt ℂ (fun w : ℂ => a + w) 0 := by fun_prop
    exact (by simpa using hp : AnalyticAt ℂ p (a + 0)).comp this
  obtain ⟨F, hF, hFeq⟩ := hp0.exists_eventuallyEq_sum_add_pow_mul (m + 1)
  refine ⟨F, hF, hFeq.mono fun w hw => ?_⟩
  simp only [iteratedDeriv_comp_const_add, add_zero] at hw
  have hsum : ∑ i ∈ Finset.range m, (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i p a = p a := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hi0
      rw [hvanish i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi), smul_zero]
    · exact fun h => absurd (Finset.mem_range.mpr hm) h
  rw [hw, Finset.sum_range_succ, hsum, smul_eq_mul, smul_eq_mul, ← hc]
  ring

/-- At an order-`m` critical point the increment has order exactly `m`. -/
private theorem analyticOrderAt_sub_eq_of_iteratedDeriv {p : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hp : AnalyticAt ℂ p a)
    (hvanish : ∀ k : ℕ, 0 < k → k < m → iteratedDeriv k p a = 0)
    (hm : iteratedDeriv m p a ≠ 0) (hm0 : 0 < m) :
    analyticOrderAt (fun z => p z - p a) a = m := by
  have hq : AnalyticAt ℂ (fun z => p z - p a) a := hp.sub analyticAt_const
  have hder (i : ℕ) (hi : 0 < i) :
      iteratedDeriv i (fun z => p z - p a) a = iteratedDeriv i p a := by
    have : (fun z => p z - p a) = fun z => -p a + p z := funext fun z => by ring
    rw [this, iteratedDeriv_const_add hi]
  refine le_antisymm ?_ ?_
  · by_contra hlt
    have h := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := m + 1) hq).mp
      (Order.add_one_le_of_lt (not_le.mp hlt)) m (Nat.lt_succ_self m)
    exact hm (by rwa [hder m hm0] at h)
  · refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hq).mpr fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · rw [hder i hi0]; exact hvanish i hi0 hi

/-- An analytic function of finite order `m` at `a` has an injective analytic local coordinate
`h` with `h 0 = a` in which its increment is exactly `u^m`. The chosen tangent `d`, with
`c d^m = 1`, fixes the root normalization: `h'(0) = d`. Olver, Chapter 4, §10, pp. 135–137. -/
theorem exists_analytic_critical_normalForm {p : ℂ → ℂ} {a c d : ℂ} {m : ℕ}
    (hp : AnalyticAt ℂ p a) (hm : 0 < m)
    (hvanish : ∀ k : ℕ, 0 < k → k < m → iteratedDeriv k p a = 0)
    (hc : iteratedDeriv m p a / (m.factorial : ℂ) = c) (hc₀ : c ≠ 0)
    (hd : c * d ^ m = 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧ h 0 = a ∧ HasDerivAt h d 0 ∧
      Set.InjOn h (Metric.ball 0 R) ∧ h '' Metric.ball 0 R ∈ 𝓝 a ∧
      ∀ u ∈ Metric.ball (0 : ℂ) R, p (h u) = p a + u ^ m := by
  have hc' : iteratedDeriv m p a ≠ 0 := fun h => hc₀ (by rw [← hc, h, zero_div])
  obtain ⟨e, hae, hea, -, hean, hesymm, heq⟩ := hp.exists_openPartialHomeomorph_sub_eq_pow hm
    (analyticOrderAt_sub_eq_of_iteratedDeriv hp hvanish hc' hm) univ_mem
  have hed : HasDerivAt e (deriv e a) a := (hean a hae).differentiableAt.hasDerivAt
  obtain ⟨F, hF, hFeq⟩ := exists_sub_eq_pow_mul_of_iteratedDeriv hp hm hvanish hc
  -- The derivative of the coordinate is an `m`-th root of `c`.
  have hlim1 : Tendsto (fun w => (w⁻¹ * e (a + w)) ^ m) (𝓝[≠] 0) (𝓝 (deriv e a ^ m)) := by
    have := hasDerivAt_iff_tendsto_slope_zero.mp hed
    simp only [hea, sub_zero, smul_eq_mul] at this
    exact this.pow m
  have hlim2 : Tendsto (fun w => (w⁻¹ * e (a + w)) ^ m) (𝓝[≠] 0) (𝓝 c) := by
    have hcont : ContinuousAt (fun w => c + w * F w) 0 :=
      continuousAt_const.add (continuousAt_id.mul hF.continuousAt)
    have hsrc : ∀ᶠ w in 𝓝 (0 : ℂ), a + w ∈ e.source :=
      (continuous_const_add a).continuousAt.preimage_mem_nhds
        (by simpa using e.open_source.mem_nhds hae)
    refine (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun w => c + w * F w) (𝓝[≠] 0) (𝓝 c)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hFeq, nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin]
      with w hw hws hw0
    rw [mul_pow, ← heq _ hws, hw, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hw0), one_mul]
  have hem : deriv e a ^ m = c := tendsto_nhds_unique hlim1 hlim2
  have he0 : deriv e a ≠ 0 := by
    rintro h; rw [h, zero_pow hm.ne'] at hem; exact hc₀ hem.symm
  set l := d * deriv e a with hl_def
  have hl : l ^ m = 1 := by rw [mul_pow, hem, mul_comm, hd]
  have hlnorm : ‖l‖ = 1 := by
    have := congrArg norm hl
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp this
  have hl0 : l ≠ 0 := norm_ne_zero_iff.mp (by rw [hlnorm]; exact one_ne_zero)
  have h0 : (0 : ℂ) ∈ e.target := by rw [← hea]; exact e.map_source hae
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 h0
  have hmem : ∀ u ∈ Metric.ball (0 : ℂ) R, l * u ∈ e.target := fun u hu =>
    hball (by simpa [norm_mul, hlnorm] using hu)
  refine ⟨R, hR, fun u => e.symm (l * u), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (hesymm _ (hmem u hu)).comp (analyticAt_const.mul analyticAt_id)
  · simp only [mul_zero]
    rw [← hea, e.left_inv hae]
  · have hsymm : HasDerivAt e.symm (deriv e a)⁻¹ (l * 0) := by
      rw [mul_zero]
      refine e.hasDerivAt_symm h0 he0 ?_
      rw [← hea, e.left_inv hae]
      exact hed
    have hlin : HasDerivAt (fun u : ℂ => l * u) l 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul l
    have hcomp := hsymm.comp 0 hlin
    rw [show (deriv e a)⁻¹ * l = d by rw [hl_def]; field_simp] at hcomp
    exact hcomp
  · intro u hu v hv huv
    have := e.symm.injOn (by simpa using hmem u hu) (by simpa using hmem v hv) huv
    exact mul_left_cancel₀ hl0 this
  · have himage : (fun u => e.symm (l * u)) '' Metric.ball 0 R =
        e.symm '' ((fun u => l * u) '' Metric.ball 0 R) := by
      rw [Set.image_image]
    rw [himage]
    refine IsOpen.mem_nhds (e.isOpen_image_symm_of_subset_target
      ((Homeomorph.mulLeft₀ l hl0).isOpenMap _ Metric.isOpen_ball) ?_) ?_
    · rintro _ ⟨u, hu, rfl⟩; exact hmem u hu
    · exact ⟨0, ⟨0, Metric.mem_ball_self hR, mul_zero l⟩, by rw [← hea, e.left_inv hae]⟩
  · intro u hu
    have hs := heq _ (e.map_target (hmem u hu))
    rw [e.right_inv (hmem u hu), mul_pow, hl, one_mul] at hs
    linear_combination hs

/-- The tangent factor `exp (i k π / m)` of the `k`-th level ray, as an exponential of a real
multiple of `i`. -/
private theorem exp_I_mul_div_eq (k : ℕ) (m : ℕ) :
    exp (I * ((k : ℝ) : ℂ) * Real.pi / m) = exp (((k * Real.pi / m : ℝ) : ℂ) * I) := by
  congr 1
  push_cast
  ring

/-- The real-level set through an order-`m` critical point consists locally of `2m` regular
outgoing rays `t ↦ h (t exp (i k π / m))`, `0 ≤ t < R`, with tangents `d exp (i k π / m)`;
on the `k`-th ray `p - p a = (-1)^k t^m`. Adjacent tangent directions differ by `π/m`, and
opposite rays join into `m` arcs. Olver, Chapter 4, §10, pp. 135–137. -/
theorem exists_critical_level_arcs {p : ℂ → ℂ} {a c d : ℂ} {m : ℕ}
    (hp : AnalyticAt ℂ p a) (hm : 0 < m)
    (hvanish : ∀ k : ℕ, 0 < k → k < m → iteratedDeriv k p a = 0)
    (hc : iteratedDeriv m p a / (m.factorial : ℂ) = c) (hc₀ : c ≠ 0)
    (hd : c * d ^ m = 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.ball 0 R) ∧ h 0 = a ∧
      Set.InjOn h (Metric.ball 0 R) ∧ h '' Metric.ball 0 R ∈ 𝓝 a ∧
      (∀ k : Fin (2 * m),
        HasDerivAt (fun t : ℝ => h (t * exp (I * ((k : ℕ) : ℝ) * Real.pi / m)))
          (d * exp (I * ((k : ℕ) : ℝ) * Real.pi / m)) 0 ∧
        ∀ t ∈ Ico (0 : ℝ) R,
          p (h (t * exp (I * ((k : ℕ) : ℝ) * Real.pi / m))) =
            p a + (-1 : ℂ) ^ (k : ℕ) * (t : ℂ) ^ m) ∧
      ∀ z ∈ h '' Metric.ball (0 : ℂ) R, (p z - p a).im = 0 ↔
        ∃ k : Fin (2 * m), ∃ t ∈ Ico (0 : ℝ) R,
          z = h (t * exp (I * ((k : ℕ) : ℝ) * Real.pi / m)) := by
  obtain ⟨R, hR, h, han, h0, hder, hinj, himg, hval⟩ :=
    exists_analytic_critical_normalForm hp hm hvanish hc hc₀ hd
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  -- The `m`-th power of the `k`-th tangent factor is `(-1) ^ k`.
  have hpow (k : ℕ) : exp (I * ((k : ℝ) : ℂ) * Real.pi / m) ^ m = (-1 : ℂ) ^ k := by
    rw [← exp_nat_mul, ← exp_pi_mul_I, ← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hnorm (k : ℕ) : ‖exp (I * ((k : ℝ) : ℂ) * Real.pi / m)‖ = 1 := by
    rw [exp_I_mul_div_eq, norm_exp_ofReal_mul_I]
  have hray (k : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) R) :
      (t : ℂ) * exp (I * ((k : ℝ) : ℂ) * Real.pi / m) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hnorm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact ht.2
  refine ⟨R, hR, h, han, h0, hinj, himg, fun k => ⟨?_, fun t ht => ?_⟩, ?_⟩
  · have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * exp (I * ((k : ℕ) : ℝ) * Real.pi / m))
        (exp (I * ((k : ℕ) : ℝ) * Real.pi / m)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
        (exp (I * ((k : ℕ) : ℝ) * Real.pi / m))
    have hder' : HasDerivAt h d (((0 : ℝ) : ℂ) * exp (I * ((k : ℕ) : ℝ) * Real.pi / m)) := by
      simpa using hder
    exact hder'.comp (0 : ℝ) hlin
  · rw [hval _ (hray k ht), mul_pow, hpow, mul_comm]
  · rintro z ⟨u, hu, rfl⟩
    rw [hval u hu, add_sub_cancel_left]
    constructor
    · intro him
      set θ := arg u
      have hu_eq : (‖u‖ : ℂ) * exp ((θ : ℂ) * I) = u := norm_mul_exp_arg_mul_I u
      rcases eq_or_ne u 0 with rfl | hu0
      · refine ⟨⟨0, by omega⟩, 0, ⟨le_refl _, hR⟩, by simp⟩
      have hpowu : u ^ m = ((‖u‖ ^ m : ℝ) : ℂ) * exp (((m * θ : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← hu_eq]
        rw [mul_pow, ← exp_nat_mul]
        push_cast
        ring_nf
      have hsin : Real.sin (m * θ) = 0 := by
        rw [hpowu, im_ofReal_mul, exp_ofReal_mul_I_im] at him
        exact (mul_eq_zero.mp him).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr hu0))
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin
      have h2m : (0 : ℤ) < 2 * m := by omega
      set q := j / (2 * m)
      have hk0 : 0 ≤ j % (2 * m) := Int.emod_nonneg _ h2m.ne'
      have hk1 : j % (2 * m) < 2 * m := Int.emod_lt_of_pos _ h2m
      have hkdef : j % (2 * m) = j - 2 * m * q := Int.emod_def _ _
      refine ⟨⟨(j % (2 * m)).toNat, by omega⟩, ‖u‖, ⟨norm_nonneg _, by simpa using hu⟩, ?_⟩
      conv_lhs => rw [← hu_eq]
      congr 2
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨q, ?_⟩
      have hkR : (((j % (2 * m)).toNat : ℕ) : ℝ) = j - 2 * m * q := by
        have : (((j % (2 * m)).toNat : ℕ) : ℤ) = j - 2 * m * q := by
          rw [Int.toNat_of_nonneg hk0, hkdef]
        exact_mod_cast this
      have hθ : (θ : ℂ) = j * Real.pi / m := by
        have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        rw [show θ = j * Real.pi / m by field_simp; linarith]
        push_cast
        ring
      rw [show ((((j % (2 * m)).toNat : ℕ) : ℝ) : ℂ) = ((j - 2 * m * q : ℝ) : ℂ) by rw [hkR], hθ]
      push_cast
      field_simp
      ring
    · rintro ⟨k, t, ht, hz⟩
      have hut : u = (t : ℂ) * exp (I * ((k : ℕ) : ℝ) * Real.pi / m) :=
        hinj hu (hray k ht) hz
      rw [hut, mul_pow, hpow, show (t : ℂ) ^ m = ((t ^ m : ℝ) : ℂ) by push_cast; rfl]
      rcases neg_one_pow_eq_or ℂ (k : ℕ) with h1 | h1 <;> rw [h1]
      · rw [mul_one, ofReal_im]
      · rw [mul_neg_one, neg_im, ofReal_im, neg_zero]

end Complex
