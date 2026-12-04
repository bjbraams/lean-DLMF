/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Laplace integrals with a parameter-dependent perturbation

Olver, *Asymptotics and Special Functions*, Chapter 9, Theorems 2.1 and 4.1,
pp. 326–333: subcritical perturbations retain a Gamma leading term, whereas at the
critical scaling the leading coefficient is a convergent Faxen integral. The
hypotheses and the explicit power of the error are retained.

The phase is bounded below by `c t^μ` on the whole interval, so every error term is dominated by
a Gamma-type integral `∫ t^(γ-1) exp (-c x t^μ)`; a complex perturbation with `α < 1` is absorbed
by half of this decay.
-/

public noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real Asymptotics

namespace Asymptotics

namespace PerturbedLaplace

/-- A power times a Gamma-type integral, bounded by a power of `x ≥ 1`. -/
theorem rpow_mul_integral_le {a γ μ s e x : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hμ : 0 < μ)
    (hx : 1 ≤ x) (hse : s - γ / μ ≤ e) :
    x ^ s * ∫ t in Ioi 0, t ^ (γ - 1) * Real.exp (-(a * x) * t ^ μ) ≤
      a ^ (-γ / μ) * (1 / μ) * Real.Gamma (γ / μ) * x ^ e := by
  have hx0 : 0 < x := one_pos.trans_le hx
  rw [integral_rpow_mul_exp_neg_mul_rpow hμ (by linarith) (by positivity),
    show γ - 1 + 1 = γ by ring, Real.mul_rpow ha.le hx0.le]
  have hpow : x ^ s * x ^ (-γ / μ) ≤ x ^ e := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by rw [neg_div]; linarith)
  calc x ^ s * (a ^ (-γ / μ) * x ^ (-γ / μ) * (1 / μ) * Real.Gamma (γ / μ))
      = a ^ (-γ / μ) * (1 / μ) * Real.Gamma (γ / μ) * (x ^ s * x ^ (-γ / μ)) := by ring
    _ ≤ _ := by gcongr

/-- The phase lies between `c t^μ` and `P t^μ + C t^μ₁` on the whole interval. -/
theorem exists_phase_bounds {k P μ μ₁ : ℝ} {p p' : ℝ → ℝ} (hk : 0 < k) (hP : 0 < P)
    (hμ : 0 < μ) (hμ₁ : μ < μ₁) (hp : ContinuousOn p (Icc 0 k))
    (hd : ∀ t ∈ Ioc 0 k, HasDerivAt p (p' t) t) (hpos : ∀ t ∈ Ioc 0 k, 0 < p' t)
    (hphase : (fun t => p t - p 0 - P * t ^ μ) =O[𝓝[>] 0] (fun t => t ^ μ₁)) :
    ∃ c, 0 < c ∧ ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioc 0 k,
      c * t ^ μ ≤ p t - p 0 ∧ |p t - p 0 - P * t ^ μ| ≤ C * t ^ μ₁ := by
  have hmono : StrictMonoOn p (Icc 0 k) := strictMonoOn_of_deriv_pos (convex_Icc 0 k) hp
    fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1, ht.2.le⟩).deriv]; exact hpos t ⟨ht.1, ht.2.le⟩
  obtain ⟨C₀, hC₀⟩ := hphase.bound
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC₀
  have hu0 : (0 : ℝ) < u := hu
  -- a point ε where the near bound gives `p - p 0 ≥ P/2 t^μ` below ε
  set C := max C₀ 1
  set ε := min (min (u / 2) k) ((P / (2 * C)) ^ (1 / (μ₁ - μ)))
  have hC : 0 < C := lt_max_of_lt_right one_pos
  have hε : 0 < ε := lt_min (lt_min (by linarith) hk) (by positivity)
  have hεk : ε ≤ k := (min_le_left _ _).trans (min_le_right _ _)
  have hnear : ∀ t ∈ Ioc 0 ε, |p t - p 0 - P * t ^ μ| ≤ C * t ^ μ₁ := fun t ht => by
    have h := hsub ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith)))⟩
    simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _))
  have hlow : ∀ t ∈ Ioc 0 ε, P / 2 * t ^ μ ≤ p t - p 0 := fun t ht => by
    have h1 := hnear t ht
    have ht1 : t ^ (μ₁ - μ) ≤ P / (2 * C) := by
      have := (Real.rpow_le_rpow ht.1.le (ht.2.trans (min_le_right _ _))
        (by linarith : 0 ≤ μ₁ - μ))
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
        Real.rpow_one] at this
    have h2 : C * t ^ μ₁ ≤ P / 2 * t ^ μ := by
      rw [show μ₁ = (μ₁ - μ) + μ by ring, Real.rpow_add ht.1, ← mul_assoc]
      have htμ := Real.rpow_nonneg ht.1.le μ
      have h3 : C * t ^ (μ₁ - μ) ≤ P / 2 := by
        rw [le_div_iff₀ (by positivity)] at ht1
        linarith
      exact mul_le_mul_of_nonneg_right h3 htμ
    linarith [(abs_le.mp h1).1]
  -- the far bound
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc ε k)
    (f := fun t => p t - p 0 - P * t ^ μ) (((hp.mono (Icc_subset_Icc_left hε.le)).sub
      continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ _ => Or.inr hμ.le)))
  have hηε := hlow ε ⟨hε, le_rfl⟩
  set c := P / 2 * (ε / k) ^ μ
  refine ⟨c, by positivity, max C (B / ε ^ μ₁), hC.le.trans (le_max_left _ _),
    fun t ht => ⟨?_, ?_⟩⟩
  · rcases le_or_gt t ε with htε | htε
    · refine le_trans ?_ (hlow t ⟨ht.1, htε⟩)
      have h1 : (ε / k) ^ μ ≤ 1 := Real.rpow_le_one (by positivity)
        ((div_le_one hk).2 hεk) hμ.le
      have h2 : c ≤ P / 2 := mul_le_of_le_one_right (by linarith) h1
      exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht.1.le μ)
    · have hpm := hmono.monotoneOn ⟨hε.le, hεk⟩ ⟨ht.1.le, ht.2⟩ htε.le
      calc c * t ^ μ = P / 2 * ε ^ μ * (t / k) ^ μ := by
            simp only [c]
            rw [Real.div_rpow hε.le hk.le, Real.div_rpow ht.1.le hk.le]; ring
        _ ≤ P / 2 * ε ^ μ * 1 := by
            gcongr
            exact Real.rpow_le_one (div_nonneg ht.1.le hk.le) ((div_le_one hk).2 ht.2) hμ.le
        _ ≤ p t - p 0 := by linarith
  · rcases le_or_gt t ε with htε | htε
    · exact (hnear t ⟨ht.1, htε⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg ht.1.le _))
    · have h1 : |p t - p 0 - P * t ^ μ| ≤ B := by
        have := hB t ⟨htε.le, ht.2⟩; rwa [Real.norm_eq_abs] at this
      have hεpos : 0 < ε ^ μ₁ := Real.rpow_pos_of_pos hε _
      have h2 : ε ^ μ₁ ≤ t ^ μ₁ := Real.rpow_le_rpow hε.le htε.le (by linarith)
      calc |p t - p 0 - P * t ^ μ| ≤ B / ε ^ μ₁ * ε ^ μ₁ := by
            rw [div_mul_cancel₀ _ hεpos.ne']; exact h1
        _ ≤ max C (B / ε ^ μ₁) * t ^ μ₁ := by
            gcongr
            exact le_max_right _ _


/-- `exp (-·)` is `exp (-L)`-Lipschitz on `[L, ∞)`, ordered case. -/
theorem exp_neg_sub_exp_neg_le {a b L : ℝ} (ha : L ≤ a) (h : a ≤ b) :
    Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-L) := by
  have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -a + -(b - a) = -b by ring]
  have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  rw [h1, mul_comm (b - a)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2
    (by rw [sub_nonneg]; exact Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le

/-- `exp (-·)` is `exp (-L)`-Lipschitz on `[L, ∞)`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b L : ℝ} (ha : L ≤ a) (hb : L ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-L) := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 (neg_le_neg h)]),
      abs_of_nonpos (by linarith), neg_sub]
    exact exp_neg_sub_exp_neg_le ha h
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 (neg_le_neg h)]),
      abs_of_nonneg (by linarith), neg_sub]
    exact exp_neg_sub_exp_neg_le hb h

/-- The exponent bookkeeping `s - γ/μ ≤ -(lam + m)/μ`. -/
theorem sub_div_le_neg_div {s γ μ lam m : ℝ} (hμ : 0 < μ) (h : μ * s - γ ≤ -(lam + m)) :
    s - γ / μ ≤ -(lam + m) / μ := by
  have : s - γ / μ = (μ * s - γ) / μ := by field_simp
  rw [this]
  exact div_le_div_of_nonneg_right h hμ.le

/-- A sub-linear perturbation is absorbed by half of the decay: for large `x`,
`R x^α t^ν ≤ c/2 · x t^μ + B` on `(0, k]`. -/
theorem exists_perturbation_le {R α ν μ k c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hα1 : α < 1) (hαν : α < ν / μ) :
    ∃ x₀ B, 1 ≤ x₀ ∧ ∀ x, x₀ ≤ x → ∀ t ∈ Ioc 0 k,
      R * x ^ α * t ^ ν ≤ c / 2 * x * t ^ μ + B := by
  rcases le_or_gt μ ν with hνμ | hνμ
  · have hlim : Tendsto (fun x : ℝ => R * k ^ (ν - μ) * x ^ (α - 1)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul (R * k ^ (ν - μ))
      simpa only [neg_sub, mul_zero] using h
    obtain ⟨x₁, hx₁⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (half_pos hc)))
    refine ⟨max x₁ 1, 0, le_max_right _ _, fun x hx t ht => ?_⟩
    have hx0 : 0 < x := one_pos.trans_le ((le_max_right _ _).trans hx)
    have h1 := hx₁ x ((le_max_left _ _).trans hx)
    have ht0 : 0 < t := ht.1
    have h2 : t ^ ν ≤ k ^ (ν - μ) * t ^ μ := by
      rw [show ν = (ν - μ) + μ by ring, Real.rpow_add ht0, show ν - μ + μ - μ = ν - μ by ring]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0.le ht.2 (by linarith))
        (Real.rpow_nonneg ht0.le _)
    have h3 : x ^ α = x ^ (α - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
    calc R * x ^ α * t ^ ν ≤ R * x ^ α * (k ^ (ν - μ) * t ^ μ) := by gcongr
      _ = (R * k ^ (ν - μ) * x ^ (α - 1)) * x * t ^ μ := by rw [h3]; ring
      _ ≤ c / 2 * x * t ^ μ := by gcongr
      _ = _ := by ring
  · set u₀ := (2 * R / c) ^ (1 / (μ - ν))
    have hu₀ : 0 ≤ u₀ := Real.rpow_nonneg (by positivity) _
    refine ⟨1, R * u₀ ^ ν, le_rfl, fun x hx t ht => ?_⟩
    have hx0 : 0 < x := one_pos.trans_le hx
    have ht0 : 0 < t := ht.1
    set u := x ^ (1 / μ) * t
    have hu : 0 ≤ u := by positivity
    have hxν : x ^ α * t ^ ν ≤ u ^ ν := by
      rw [Real.mul_rpow (by positivity) ht0.le, ← Real.rpow_mul hx0.le]
      gcongr
      rw [one_div_mul_eq_div]; exact hαν.le
    have hxμ : x * t ^ μ = u ^ μ := by
      rw [Real.mul_rpow (by positivity) ht0.le, ← Real.rpow_mul hx0.le, one_div_mul_cancel hμ.ne',
        Real.rpow_one]
    have hkey : R * u ^ ν ≤ c / 2 * u ^ μ + R * u₀ ^ ν := by
      rcases le_or_gt u u₀ with h | h
      · have := Real.rpow_le_rpow hu h hν
        have := Real.rpow_nonneg hu μ
        nlinarith
      · have h1 : 2 * R / c ≤ u ^ (μ - ν) := by
          have := Real.rpow_le_rpow hu₀ h.le (by linarith : 0 ≤ μ - ν)
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
            Real.rpow_one] at this
        have h2 : u ^ μ = u ^ (μ - ν) * u ^ ν := by
          rw [← Real.rpow_add (hu₀.trans_lt h)]; congr 1; ring
        rw [div_le_iff₀ hc] at h1
        have := Real.rpow_nonneg hu ν
        have := Real.rpow_nonneg hu₀ ν
        nlinarith
    calc R * x ^ α * t ^ ν = R * (x ^ α * t ^ ν) := by ring
      _ ≤ R * u ^ ν := by gcongr
      _ ≤ c / 2 * u ^ μ + R * u₀ ^ ν := hkey
      _ = _ := by rw [← hxμ]; ring

/-- The common estimate behind both subcritical theorems: a pointwise bound of the scaled
integrand against Gamma-type majorants gives the relative error `x^(-m/μ)`. -/
theorem isBigO_of_pointwise {k X P μ μ₁ lam lam₁ ν α β R Q₁ C K c p₀ : ℝ} {Q : ℂ}
    {F : ℝ → ℝ → ℂ} (hk : 0 < k) (hP : 0 < P) (hμ : 0 < μ) (hμ₁ : μ < μ₁)
    (hlam : 0 < lam) (hlam₁ : 0 < lam₁) (hν : 0 ≤ ν) (hQ : Q ≠ 0) (hνα : 0 < ν - μ * α)
    (hR : 0 ≤ R) (hQ₁ : 0 ≤ Q₁) (hC : 0 ≤ C) (hK : 0 ≤ K) (hc : 0 < c)
    (hF : ∀ x, X ≤ x → ContinuousOn (F x) (Ioc 0 k))
    (hpt : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k,
      ‖((Real.exp (x * p₀) : ℝ) : ℂ) * F x t -
          Q * ((t ^ (lam - 1) * Real.exp (-(P * x) * t ^ μ) : ℝ) : ℂ)‖ ≤
        R * ‖Q‖ * K * x ^ α * (t ^ (ν + lam - 1) * Real.exp (-(c * x) * t ^ μ)) +
          R * Q₁ * K * x ^ (α + β) * (t ^ (ν + lam₁ - 1) * Real.exp (-(c * x) * t ^ μ)) +
          Q₁ * x ^ β * (t ^ (lam₁ - 1) * Real.exp (-(c * x) * t ^ μ)) +
          ‖Q‖ * C * x * (t ^ (μ₁ + lam - 1) * Real.exp (-(c * x) * t ^ μ))) :
    (fun x =>
      (∫ t in (0 : ℝ)..k, F x t) /
        (Q * (Real.Gamma (lam / μ) * Real.exp (-x * p₀) /
          (μ * (P * x) ^ (lam / μ)) : ℝ)) - 1)
      =O[atTop] (fun x => x ^ (-min (μ₁ - μ) (min (ν - μ * α)
        (lam₁ - lam - μ * β)) / μ)) := by
  set m := min (μ₁ - μ) (min (ν - μ * α) (lam₁ - lam - μ * β))
  have hm1 : m ≤ μ₁ - μ := min_le_left _ _
  have hm2 : m ≤ ν - μ * α := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : m ≤ lam₁ - lam - μ * β := (min_le_right _ _).trans (min_le_right _ _)
  set G := Real.Gamma (lam / μ)
  have hG : 0 < G := Real.Gamma_pos_of_pos (div_pos hlam hμ)
  set Kc : ℝ → ℝ := fun γ => c ^ (-γ / μ) * (1 / μ) * Real.Gamma (γ / μ)
  set KP : ℝ → ℝ := fun γ => P ^ (-γ / μ) * (1 / μ) * Real.Gamma (γ / μ)
  set Ktot := R * ‖Q‖ * K * Kc (ν + lam) + R * Q₁ * K * Kc (ν + lam₁) + Q₁ * Kc lam₁ +
    ‖Q‖ * C * Kc (μ₁ + lam) + ‖Q‖ * k ^ (-μ₁) * KP (lam + μ₁)
  set e := -(lam + m) / μ
  refine IsBigO.of_bound (Ktot * μ * P ^ (lam / μ) / (‖Q‖ * G)) ?_
  filter_upwards [eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := one_pos.trans_le hx1
  have hcx : 0 < c * x := mul_pos hc hx0
  have hPx : 0 < P * x := mul_pos hP hx0
  set f1 : ℝ → ℂ := fun t => ((Real.exp (x * p₀) : ℝ) : ℂ) * F x t
  set f2 : ℝ → ℂ := fun t => Q * ((t ^ (lam - 1) * Real.exp (-(P * x) * t ^ μ) : ℝ) : ℂ)
  set w : ℝ → ℝ → ℝ := fun γ t => t ^ (γ - 1) * Real.exp (-(c * x) * t ^ μ)
  have hwint : ∀ γ, 0 < γ → IntegrableOn (w γ) (Ioi 0) := fun γ hγ =>
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hμ hcx
  set g : ℝ → ℝ := fun t => R * ‖Q‖ * K * x ^ α * w (ν + lam) t +
    R * Q₁ * K * x ^ (α + β) * w (ν + lam₁) t + Q₁ * x ^ β * w lam₁ t +
      ‖Q‖ * C * x * w (μ₁ + lam) t
  have hi1 := hwint (ν + lam) (by linarith)
  have hi2 := hwint (ν + lam₁) (by linarith)
  have hi3 := hwint lam₁ hlam₁
  have hi4 := hwint (μ₁ + lam) (by linarith)
  have hgint : IntegrableOn g (Ioi 0) :=
    (((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)).add (hi4.const_mul _)
  have hg0 : ∀ t, 0 < t → 0 ≤ g t := fun t ht => by
    simp only [g]
    positivity
  have hpt' : ∀ t ∈ Ioc 0 k, ‖f1 t - f2 t‖ ≤ g t := hpt x hxX
  -- integrability
  have hf2int : IntegrableOn f2 (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < lam - 1) hμ hPx).ofReal
      (𝕜 := ℂ)).const_mul Q
  have hf1c : ContinuousOn f1 (Ioc 0 k) := continuousOn_const.mul (hF x hxX)
  have hf1int : IntegrableOn f1 (Ioc 0 k) := by
    refine Integrable.mono' ((hgint.mono_set Ioc_subset_Ioi_self).add
      (hf2int.mono_set Ioc_subset_Ioi_self).norm) (hf1c.aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
    have := hpt' t ht
    have := norm_le_insert' (f1 t) (f2 t)
    simp only [Pi.add_apply]
    linarith
  -- the two estimates
  have hb1 : ‖∫ t in Ioc 0 k, (f1 t - f2 t)‖ ≤ ∫ t in Ioi 0, g t :=
    (norm_integral_le_of_norm_le (hgint.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt'))).trans
      (setIntegral_mono_set hgint ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t ht => hg0 t ht))
        (Eventually.of_forall fun t (ht : t ∈ Ioc 0 k) => Ioc_subset_Ioi_self ht))
  set h5 : ℝ → ℝ := fun t => t ^ (lam + μ₁ - 1) * Real.exp (-(P * x) * t ^ μ)
  have hi5 : IntegrableOn h5 (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hμ hPx
  have hb2 : ‖∫ t in Ioi k, f2 t‖ ≤ ‖Q‖ * k ^ (-μ₁) * ∫ t in Ioi 0, h5 t := by
    have hmaj : IntegrableOn (fun t => ‖Q‖ * k ^ (-μ₁) * h5 t) (Ioi k) :=
      (hi5.mono_set (Ioi_subset_Ioi hk.le)).const_mul _
    refine (norm_integral_le_of_norm_le hmaj ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t (ht : k < t) => ?_))).trans ?_
    · have ht0 : 0 < t := hk.trans ht
      simp only [f2, h5]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsplit : t ^ (lam - 1) = t ^ (lam + μ₁ - 1) * t ^ (-μ₁) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have hk' : t ^ (-μ₁) ≤ k ^ (-μ₁) :=
        Real.rpow_le_rpow_of_nonpos hk ht.le (by linarith)
      rw [hsplit]
      have := Real.rpow_nonneg ht0.le (lam + μ₁ - 1)
      have := (Real.exp_pos (-(P * x) * t ^ μ)).le
      calc ‖Q‖ * (t ^ (lam + μ₁ - 1) * t ^ (-μ₁) * Real.exp (-(P * x) * t ^ μ))
          = ‖Q‖ * t ^ (-μ₁) * (t ^ (lam + μ₁ - 1) * Real.exp (-(P * x) * t ^ μ)) := by ring
        _ ≤ _ := by gcongr
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact setIntegral_mono_set hi5 ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun t (ht : 0 < t) => by positivity))
        (Eventually.of_forall fun t (ht : t ∈ Ioi k) => Ioi_subset_Ioi hk.le ht)
  -- Gamma bounds
  have hg_eq : ∫ t in Ioi 0, g t = R * ‖Q‖ * K * x ^ α * (∫ t in Ioi 0, w (ν + lam) t) +
      R * Q₁ * K * x ^ (α + β) * (∫ t in Ioi 0, w (ν + lam₁) t) +
      Q₁ * x ^ β * (∫ t in Ioi 0, w lam₁ t) + ‖Q‖ * C * x * (∫ t in Ioi 0, w (μ₁ + lam) t) := by
    simp only [g]
    rw [integral_add (f := fun t => R * ‖Q‖ * K * x ^ α * w (ν + lam) t +
        R * Q₁ * K * x ^ (α + β) * w (ν + lam₁) t + Q₁ * x ^ β * w lam₁ t)
        (g := fun t => ‖Q‖ * C * x * w (μ₁ + lam) t)
        (((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)) (hi4.const_mul _),
      integral_add (f := fun t => R * ‖Q‖ * K * x ^ α * w (ν + lam) t +
        R * Q₁ * K * x ^ (α + β) * w (ν + lam₁) t) (g := fun t => Q₁ * x ^ β * w lam₁ t)
        ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _),
      integral_add (f := fun t => R * ‖Q‖ * K * x ^ α * w (ν + lam) t)
        (g := fun t => R * Q₁ * K * x ^ (α + β) * w (ν + lam₁) t) (hi1.const_mul _)
        (hi2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hαβ : μ * (α + β) = μ * α + μ * β := by ring
  have hG1 : x ^ α * ∫ t in Ioi 0, w (ν + lam) t ≤ Kc (ν + lam) * x ^ e :=
    rpow_mul_integral_le hc (by linarith) hμ hx1 (sub_div_le_neg_div hμ (by linarith))
  have hG2 : x ^ (α + β) * ∫ t in Ioi 0, w (ν + lam₁) t ≤ Kc (ν + lam₁) * x ^ e :=
    rpow_mul_integral_le hc (by linarith) hμ hx1 (sub_div_le_neg_div hμ (by linarith))
  have hG3 : x ^ β * ∫ t in Ioi 0, w lam₁ t ≤ Kc lam₁ * x ^ e :=
    rpow_mul_integral_le hc hlam₁ hμ hx1 (sub_div_le_neg_div hμ (by linarith))
  have hG4 : x ^ (1 : ℝ) * ∫ t in Ioi 0, w (μ₁ + lam) t ≤ Kc (μ₁ + lam) * x ^ e :=
    rpow_mul_integral_le hc (by linarith) hμ hx1 (sub_div_le_neg_div hμ (by linarith))
  have hG5 : x ^ (0 : ℝ) * ∫ t in Ioi 0, h5 t ≤ KP (lam + μ₁) * x ^ e :=
    rpow_mul_integral_le hP (by linarith) hμ hx1 (sub_div_le_neg_div hμ (by linarith))
  rw [Real.rpow_one] at hG4
  rw [Real.rpow_zero, one_mul] at hG5
  rw [hg_eq] at hb1
  have habs : ‖(∫ t in Ioc 0 k, (f1 t - f2 t)) - ∫ t in Ioi k, f2 t‖ ≤ Ktot * x ^ e := by
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ _ := add_le_add hb1 hb2
      _ = R * ‖Q‖ * K * (x ^ α * ∫ t in Ioi 0, w (ν + lam) t) +
          R * Q₁ * K * (x ^ (α + β) * ∫ t in Ioi 0, w (ν + lam₁) t) +
          Q₁ * (x ^ β * ∫ t in Ioi 0, w lam₁ t) + ‖Q‖ * C * (x * ∫ t in Ioi 0, w (μ₁ + lam) t) +
          ‖Q‖ * k ^ (-μ₁) * ∫ t in Ioi 0, h5 t := by ring
      _ ≤ R * ‖Q‖ * K * (Kc (ν + lam) * x ^ e) + R * Q₁ * K * (Kc (ν + lam₁) * x ^ e) +
          Q₁ * (Kc lam₁ * x ^ e) + ‖Q‖ * C * (Kc (μ₁ + lam) * x ^ e) +
          ‖Q‖ * k ^ (-μ₁) * (KP (lam + μ₁) * x ^ e) := by gcongr
      _ = Ktot * x ^ e := by simp only [Ktot]; ring
  -- the identities
  have hJ : (∫ t in (0 : ℝ)..k, F x t) *
      ((Real.exp (x * p₀) : ℝ) : ℂ) = ∫ t in Ioc 0 k, f1 t := by
    rw [intervalIntegral.integral_of_le hk.le, ← integral_mul_const]
    congr 1; ext t; simp only [f1]; ring
  have hI : ∫ t in Ioi 0, f2 t = Q * ((G / (μ * (P * x) ^ (lam / μ)) : ℝ) : ℂ) := by
    simp only [f2]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_rpow_mul_exp_neg_mul_rpow hμ (by linarith) hPx, show lam - 1 + 1 = lam by ring,
      neg_div, Real.rpow_neg hPx.le]
    congr 2
    simp only [G]
    field_simp
  have hsplit : ∫ t in Ioi 0, f2 t = (∫ t in Ioc 0 k, f2 t) + ∫ t in Ioi k, f2 t := by
    rw [← Ioc_union_Ioi_eq_Ioi hk.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hf2int.mono_set Ioc_subset_Ioi_self)
      (hf2int.mono_set (Ioi_subset_Ioi hk.le))]
  have hdiff : (∫ t in Ioc 0 k, f1 t) - Q * ((G / (μ * (P * x) ^ (lam / μ)) : ℝ) : ℂ) =
      (∫ t in Ioc 0 k, (f1 t - f2 t)) - ∫ t in Ioi k, f2 t := by
    rw [← hI, hsplit, integral_sub hf1int (hf2int.mono_set Ioc_subset_Ioi_self)]; ring
  -- the relative error
  set D0 : ℂ := Q * ((G / (μ * (P * x) ^ (lam / μ)) : ℝ) : ℂ)
  have hD : Q * ((G * Real.exp (-x * p₀) / (μ * (P * x) ^ (lam / μ)) : ℝ) : ℂ) =
      D0 / ((Real.exp (x * p₀) : ℝ) : ℂ) := by
    have h : G * Real.exp (-x * p₀) / (μ * (P * x) ^ (lam / μ)) =
        G / (μ * (P * x) ^ (lam / μ)) / Real.exp (x * p₀) := by
      rw [neg_mul, Real.exp_neg]; field_simp
    rw [h, Complex.ofReal_div, mul_div_assoc]
  have hD0 : D0 ≠ 0 := mul_ne_zero hQ (Complex.ofReal_ne_zero.2 (by positivity))
  rw [hD, show ∀ J : ℂ, J / (D0 / ((Real.exp (x * p₀) : ℝ) : ℂ)) - 1 =
      (J * ((Real.exp (x * p₀) : ℝ) : ℂ) - D0) / D0 from fun J => by field_simp,
    hJ, hdiff, norm_div]
  have hnD0 : ‖D0‖ = ‖Q‖ * G / (μ * P ^ (lam / μ)) * x ^ (-(lam / μ)) := by
    simp only [D0]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow hP.le hx0.le, Real.rpow_neg hx0.le]
    field_simp
  rw [div_le_iff₀ (norm_pos_iff.2 hD0), hnD0,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  refine habs.trans (le_of_eq ?_)
  have hxe : x ^ e = x ^ (-m / μ) * x ^ (-(lam / μ)) := by
    rw [← Real.rpow_add hx0]; congr 1; simp only [e]; ring
  rw [hxe]
  field_simp

end PerturbedLaplace

open PerturbedLaplace

/-- A subcritical parameter perturbation of an endpoint Laplace integral preserves
its leading Gamma term with an explicit relative error power. Olver, Chapter 9,
Theorem 2.1, pp. 326–328. This is the finite-interval theorem; independent tails
are not included in the conclusion. -/
theorem isBigO_perturbed_laplace_endpoint
    {k X P μ μ₁ lam lam₁ ν α β R Q₁ : ℝ} {Q : ℂ}
    {p p' : ℝ → ℝ} {q r : ℝ → ℝ → ℂ}
    (hk : 0 < k) (hX : 0 < X) (hP : 0 < P) (hμ : 0 < μ) (hμ₁ : μ < μ₁)
    (hlam : 0 < lam) (hlam₁ : 0 < lam₁) (hν : 0 ≤ ν) (hQ : Q ≠ 0)
    (hα : α < min 1 (ν / μ)) (hβ : β < (lam₁ - lam) / μ)
    (hR : 0 ≤ R) (hQ₁ : 0 ≤ Q₁) (hp : ContinuousOn p (Icc 0 k))
    (hd : ∀ t ∈ Ioc 0 k, HasDerivAt p (p' t) t)
    (hpos : ∀ t ∈ Ioc 0 k, 0 < p' t)
    (hphase : (fun t => p t - p 0 - P * t ^ μ) =O[𝓝[>] 0] (fun t => t ^ μ₁))
    (hphase' : (fun t => p' t - μ * P * t ^ (μ - 1))
      =O[𝓝[>] 0] (fun t => t ^ (μ₁ - 1)))
    (hq : ∀ x, X ≤ x → ContinuousOn (q x) (Ioc 0 k))
    (hr : ∀ x, X ≤ x → ContinuousOn (r x) (Ioc 0 k))
    (hrbound : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k, ‖r x t‖ ≤ R * x ^ α * t ^ ν)
    (hqbound : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k,
      ‖q x t - Q * (t ^ (lam - 1) : ℝ)‖ ≤ Q₁ * x ^ β * t ^ (lam₁ - 1)) :
    (fun x =>
      (∫ t in (0 : ℝ)..k, Complex.exp (-(x * p t : ℝ) + r x t) * q x t) /
        (Q * (Real.Gamma (lam / μ) * Real.exp (-x * p 0) /
          (μ * (P * x) ^ (lam / μ)) : ℝ)) - 1)
      =O[atTop] (fun x => x ^ (-min (μ₁ - μ) (min (ν - μ * α)
        (lam₁ - lam - μ * β)) / μ)) := by
  clear hphase' hβ
  obtain ⟨c₀, hc₀, C, hC, hph⟩ := exists_phase_bounds hk hP hμ hμ₁ hp hd hpos hphase
  set c := min c₀ P
  have hc : 0 < c := lt_min hc₀ hP
  have hcP : c ≤ P := min_le_right _ _
  have hlow : ∀ t ∈ Ioc 0 k, c * t ^ μ ≤ p t - p 0 := fun t ht =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht.1.le _)).trans (hph t ht).1
  have hα' : α < ν / μ := hα.trans_le (min_le_right _ _)
  have hνα : 0 < ν - μ * α := by have := (lt_div_iff₀ hμ).1 hα'; linarith
  obtain ⟨x₀, B, -, hB⟩ := exists_perturbation_le hR hc hμ hν
    (hα.trans_le (min_le_left _ _)) hα'
  set c2 := c / 2
  have hc2 : 0 < c2 := half_pos hc
  set K := Real.exp B
  refine isBigO_of_pointwise (X := max X x₀) (K := K) (c := c2) (C := C)
    (F := fun x t => Complex.exp (-(x * p t : ℝ) + r x t) * q x t) (p₀ := p 0)
    hk hP hμ hμ₁ hlam hlam₁ hν hQ hνα hR hQ₁ hC (Real.exp_pos _).le hc2 (fun x hx => ?_) ?_
  · have hX' : X ≤ x := (le_max_left _ _).trans hx
    have hpc : ContinuousOn p (Ioc 0 k) := hp.mono Ioc_subset_Icc_self
    have hqc := hq x hX'
    have hrc := hr x hX'
    fun_prop
  · intro x hxX' t ht
    have hxX : X ≤ x := (le_max_left _ _).trans hxX'
    have hxx₀ : x₀ ≤ x := (le_max_right _ _).trans hxX'
    have hx0 : 0 < x := hX.trans_le hxX
    set f1 : ℝ → ℂ := fun t => ((Real.exp (x * p 0) : ℝ) : ℂ) *
      (Complex.exp (-(x * p t : ℝ) + r x t) * q x t)
    set f2 : ℝ → ℂ := fun t => Q * ((t ^ (lam - 1) * Real.exp (-(P * x) * t ^ μ) : ℝ) : ℂ)
    show ‖f1 t - f2 t‖ ≤ _
    have ht0 : 0 < t := ht.1
    set ρ := r x t with hρdef
    set A := x * (p t - p 0)
    set F := Real.exp (-(P * x) * t ^ μ)
    set L := c * x * t ^ μ
    set L2 := c2 * x * t ^ μ
    have htμ := Real.rpow_nonneg ht0.le μ
    have hL : L ≤ A := by
      have := mul_le_mul_of_nonneg_left (hlow t ht) hx0.le
      simp only [L, A]; linarith
    have hLF : L ≤ P * x * t ^ μ := by
      simp only [L]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcP hx0.le) htμ
    have hLL : L = 2 * L2 := by simp only [L, L2, c2]; ring
    have hL20 : 0 ≤ L2 := by positivity
    have hE2 : Real.exp (-A) ≤ Real.exp (-L2) := Real.exp_le_exp.2 (by linarith)
    have hρb : ‖ρ‖ ≤ R * x ^ α * t ^ ν := hrbound x hxX t ht
    have hBt : R * x ^ α * t ^ ν ≤ L2 + B := by
      have := hB x hxx₀ t ht; simp only [L2, c2]; linarith
    have hqb := hqbound x hxX t ht
    have hqn : ‖q x t‖ ≤ ‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1) := by
      refine (norm_le_insert' _ (Q * ((t ^ (lam - 1) : ℝ) : ℂ))).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      linarith
    have hf1 : f1 t = ((Real.exp (-A) : ℝ) : ℂ) * Complex.exp ρ * q x t := by
      simp only [f1]
      rw [hρdef, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        show ((Real.exp (-A) : ℝ) : ℂ) = ((Real.exp (x * p 0) : ℝ) : ℂ) *
          ((Real.exp (-(x * p t)) : ℝ) : ℂ) by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; simp only [A]; ring]
      push_cast
      ring
    have hdec : f1 t - f2 t =
        ((Real.exp (-A) : ℝ) : ℂ) * (Complex.exp ρ - 1) * q x t +
          ((Real.exp (-A) : ℝ) : ℂ) * (q x t - Q * ((t ^ (lam - 1) : ℝ) : ℂ)) +
          Q * ((t ^ (lam - 1) * (Real.exp (-A) - F) : ℝ) : ℂ) := by
      rw [hf1]; simp only [f2, Complex.ofReal_mul, Complex.ofReal_sub]; ring
    have hexpρ : ‖Complex.exp ρ - 1‖ ≤ R * x ^ α * t ^ ν * Real.exp ‖ρ‖ := by
      have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ρ 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right hρb (Real.exp_pos _).le)
    have hdecay : Real.exp (-A) * Real.exp ‖ρ‖ ≤ K * Real.exp (-L2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hEF : |Real.exp (-A) - F| ≤ x * (C * t ^ μ₁) * Real.exp (-L2) := by
      have h := abs_exp_neg_sub_exp_neg_le hL hLF
      rw [show -(P * x * t ^ μ) = -(P * x) * t ^ μ by ring] at h
      refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (by positivity))
      rw [show A - P * x * t ^ μ = x * (p t - p 0 - P * t ^ μ) by simp only [A]; ring, abs_mul,
        abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left (hph t ht).2 hx0.le
    have hE0 : 0 ≤ Real.exp (-A) := (Real.exp_pos _).le
    have hpow0 := Real.rpow_nonneg ht0.le (lam - 1)
    have hT1 : ‖((Real.exp (-A) : ℝ) : ℂ) * (Complex.exp ρ - 1) * q x t‖ ≤
        K * Real.exp (-L2) * (R * x ^ α * t ^ ν) *
          (‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0]
      calc Real.exp (-A) * ‖Complex.exp ρ - 1‖ * ‖q x t‖
          ≤ Real.exp (-A) * (R * x ^ α * t ^ ν * Real.exp ‖ρ‖) *
              (‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1)) := by gcongr
        _ = (Real.exp (-A) * Real.exp ‖ρ‖) * (R * x ^ α * t ^ ν) *
              (‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1)) := by ring
        _ ≤ _ := by gcongr
    have hT2 : ‖((Real.exp (-A) : ℝ) : ℂ) * (q x t - Q * ((t ^ (lam - 1) : ℝ) : ℂ))‖ ≤
        Real.exp (-L2) * (Q₁ * x ^ β * t ^ (lam₁ - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0]
      gcongr
    have hT3 : ‖Q * ((t ^ (lam - 1) * (Real.exp (-A) - F) : ℝ) : ℂ)‖ ≤
        ‖Q‖ * (t ^ (lam - 1) * (x * (C * t ^ μ₁) * Real.exp (-L2))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow0]
      gcongr
    have e1 : t ^ (ν + lam - 1) = t ^ ν * t ^ (lam - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e2 : t ^ (ν + lam₁ - 1) = t ^ ν * t ^ (lam₁ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e3 : t ^ (μ₁ + lam - 1) = t ^ μ₁ * t ^ (lam - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e4 : x ^ (α + β) = x ^ α * x ^ β := Real.rpow_add hx0 α β
    have eL : Real.exp (-(c2 * x) * t ^ μ) = Real.exp (-L2) := by
      congr 1; simp only [L2]; ring
    rw [hdec]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ _ := add_le_add (add_le_add hT1 hT2) hT3
      _ = _ := by
        rw [e1, e2, e3, e4, eL]
        ring

/-- A nonpositive real perturbation has no positive exponential tail, so the
subcritical endpoint estimate does not need the additional restriction `alpha < 1`.
Olver, Chapter 9, Theorem 2.1, p. 328. -/
theorem isBigO_perturbed_laplace_endpoint_of_nonpos
    {k X P μ μ₁ lam lam₁ ν α β R Q₁ : ℝ} {Q : ℂ}
    {p p' : ℝ → ℝ} {q : ℝ → ℝ → ℂ} {r : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hX : 0 < X) (hP : 0 < P) (hμ : 0 < μ) (hμ₁ : μ < μ₁)
    (hlam : 0 < lam) (hlam₁ : 0 < lam₁) (hν : 0 ≤ ν) (hQ : Q ≠ 0)
    (hα : α < ν / μ) (hβ : β < (lam₁ - lam) / μ)
    (hR : 0 ≤ R) (hQ₁ : 0 ≤ Q₁) (hp : ContinuousOn p (Icc 0 k))
    (hd : ∀ t ∈ Ioc 0 k, HasDerivAt p (p' t) t)
    (hpos : ∀ t ∈ Ioc 0 k, 0 < p' t)
    (hphase : (fun t => p t - p 0 - P * t ^ μ) =O[𝓝[>] 0] (fun t => t ^ μ₁))
    (hphase' : (fun t => p' t - μ * P * t ^ (μ - 1))
      =O[𝓝[>] 0] (fun t => t ^ (μ₁ - 1)))
    (hq : ∀ x, X ≤ x → ContinuousOn (q x) (Ioc 0 k))
    (hr : ∀ x, X ≤ x → ContinuousOn (r x) (Ioc 0 k))
    (hrnonpos : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k, r x t ≤ 0)
    (hrbound : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k, |r x t| ≤ R * x ^ α * t ^ ν)
    (hqbound : ∀ x, X ≤ x → ∀ t ∈ Ioc 0 k,
      ‖q x t - Q * (t ^ (lam - 1) : ℝ)‖ ≤ Q₁ * x ^ β * t ^ (lam₁ - 1)) :
    (fun x =>
      (∫ t in (0 : ℝ)..k, Complex.exp (-x * p t + r x t : ℝ) * q x t) /
        (Q * (Real.Gamma (lam / μ) * Real.exp (-x * p 0) /
          (μ * (P * x) ^ (lam / μ)) : ℝ)) - 1)
      =O[atTop] (fun x => x ^ (-min (μ₁ - μ) (min (ν - μ * α)
        (lam₁ - lam - μ * β)) / μ)) := by
  clear hphase' hβ
  obtain ⟨c₀, hc₀, C, hC, hph⟩ := exists_phase_bounds hk hP hμ hμ₁ hp hd hpos hphase
  set c := min c₀ P
  have hc : 0 < c := lt_min hc₀ hP
  have hcP : c ≤ P := min_le_right _ _
  have hlow : ∀ t ∈ Ioc 0 k, c * t ^ μ ≤ p t - p 0 := fun t ht =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht.1.le _)).trans (hph t ht).1
  have hνα : 0 < ν - μ * α := by have := (lt_div_iff₀ hμ).1 hα; linarith
  refine isBigO_of_pointwise (X := X) (K := 1) (c := c) (C := C)
    (F := fun x t => Complex.exp (-x * p t + r x t : ℝ) * q x t) (p₀ := p 0)
    hk hP hμ hμ₁ hlam hlam₁ hν hQ hνα hR hQ₁ hC zero_le_one hc (fun x hx => ?_) ?_
  · have hpc : ContinuousOn p (Ioc 0 k) := hp.mono Ioc_subset_Icc_self
    have hqc := hq x hx
    have hrc := hr x hx
    fun_prop
  · intro x hxX t ht
    have hx0 : 0 < x := hX.trans_le hxX
    set f1 : ℝ → ℂ := fun t => ((Real.exp (x * p 0) : ℝ) : ℂ) *
      (Complex.exp (-x * p t + r x t : ℝ) * q x t)
    set f2 : ℝ → ℂ := fun t => Q * ((t ^ (lam - 1) * Real.exp (-(P * x) * t ^ μ) : ℝ) : ℂ)
    show ‖f1 t - f2 t‖ ≤ _
    have ht0 : 0 < t := ht.1
    set ρ := r x t
    set A := x * (p t - p 0)
    set F := Real.exp (-(P * x) * t ^ μ)
    set L := c * x * t ^ μ
    have htμ := Real.rpow_nonneg ht0.le μ
    have hL : L ≤ A := by
      have := mul_le_mul_of_nonneg_left (hlow t ht) hx0.le
      simp only [L, A]; linarith
    have hLF : L ≤ P * x * t ^ μ := by
      simp only [L]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcP hx0.le) htμ
    have hE : Real.exp (-A) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
    have hρ0 : ρ ≤ 0 := hrnonpos x hxX t ht
    have hρb : |ρ| ≤ R * x ^ α * t ^ ν := hrbound x hxX t ht
    have hqb := hqbound x hxX t ht
    have hqn : ‖q x t‖ ≤ ‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1) := by
      refine (norm_le_insert' _ (Q * ((t ^ (lam - 1) : ℝ) : ℂ))).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      linarith
    have hf1 : f1 t = ((Real.exp (-A) * Real.exp ρ : ℝ) : ℂ) * q x t := by
      simp only [f1]
      rw [← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        ← Real.exp_add]
      congr 3
      simp only [A, ρ]
      ring
    have hdec : f1 t - f2 t =
        ((Real.exp (-A) * (Real.exp ρ - 1) : ℝ) : ℂ) * q x t +
          ((Real.exp (-A) : ℝ) : ℂ) * (q x t - Q * ((t ^ (lam - 1) : ℝ) : ℂ)) +
          Q * ((t ^ (lam - 1) * (Real.exp (-A) - F) : ℝ) : ℂ) := by
      rw [hf1]; simp only [f2, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hexpρ : |Real.exp ρ - 1| ≤ R * x ^ α * t ^ ν := by
      rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 hρ0])]
      have := Real.add_one_le_exp ρ
      rw [abs_of_nonpos hρ0] at hρb
      linarith
    have hEF : |Real.exp (-A) - F| ≤ x * (C * t ^ μ₁) * Real.exp (-L) := by
      have h := abs_exp_neg_sub_exp_neg_le hL hLF
      rw [show -(P * x * t ^ μ) = -(P * x) * t ^ μ by ring] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [show A - P * x * t ^ μ = x * (p t - p 0 - P * t ^ μ) by simp only [A]; ring, abs_mul,
        abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_left (hph t ht).2 hx0.le
    have hE0 : 0 ≤ Real.exp (-A) := (Real.exp_pos _).le
    have hpow0 := Real.rpow_nonneg ht0.le (lam - 1)
    have hT1 : ‖((Real.exp (-A) * (Real.exp ρ - 1) : ℝ) : ℂ) * q x t‖ ≤
        Real.exp (-L) * (R * x ^ α * t ^ ν) *
          (‖Q‖ * t ^ (lam - 1) + Q₁ * x ^ β * t ^ (lam₁ - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hE0]
      gcongr
    have hT2 : ‖((Real.exp (-A) : ℝ) : ℂ) * (q x t - Q * ((t ^ (lam - 1) : ℝ) : ℂ))‖ ≤
        Real.exp (-L) * (Q₁ * x ^ β * t ^ (lam₁ - 1)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0]
      gcongr
    have hT3 : ‖Q * ((t ^ (lam - 1) * (Real.exp (-A) - F) : ℝ) : ℂ)‖ ≤
        ‖Q‖ * (t ^ (lam - 1) * (x * (C * t ^ μ₁) * Real.exp (-L))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow0]
      gcongr
    have e1 : t ^ (ν + lam - 1) = t ^ ν * t ^ (lam - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e2 : t ^ (ν + lam₁ - 1) = t ^ ν * t ^ (lam₁ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e3 : t ^ (μ₁ + lam - 1) = t ^ μ₁ * t ^ (lam - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have e4 : x ^ (α + β) = x ^ α * x ^ β := Real.rpow_add hx0 α β
    have eL : Real.exp (-(c * x) * t ^ μ) = Real.exp (-L) := by congr 1; simp only [L]; ring
    rw [hdec]
    calc _ ≤ _ := norm_add₃_le
      _ ≤ _ := add_le_add (add_le_add hT1 hT2) hT3
      _ = _ := by
        rw [e1, e2, e3, e4, eL]
        ring

/-- At the critical perturbation scale the leading coefficient is a Faxen integral.
The error remains an absolute error after division by the common Laplace prefactor;
the Faxen coefficient is allowed to vanish. Olver, Chapter 9, Theorem 4.1, pp. 332–333. -/
theorem isBigO_critical_perturbed_laplace_endpoint
    {k P μ μ₁ lam lam₁ ν ν₁ : ℝ} {Q R : ℂ}
    {p p' : ℝ → ℝ} {q r : ℝ → ℂ}
    (hk : 0 < k) (hP : 0 < P) (hμ : 0 < μ) (hμ₁ : μ < μ₁)
    (hlam : 0 < lam) (hlam₁ : lam < lam₁) (hν : 0 ≤ ν) (hνμ : ν < μ)
    (hν₁ : ν < ν₁) (hQ : Q ≠ 0)
    (hp : ContinuousOn p (Icc 0 k))
    (hd : ∀ t ∈ Ioc 0 k, HasDerivAt p (p' t) t)
    (hpos : ∀ t ∈ Ioc 0 k, 0 < p' t)
    (hphase : (fun t => p t - p 0 - P * t ^ μ) =O[𝓝[>] 0] (fun t => t ^ μ₁))
    (hphase' : (fun t => p' t - μ * P * t ^ (μ - 1))
      =O[𝓝[>] 0] (fun t => t ^ (μ₁ - 1)))
    (hq : ContinuousOn q (Ioc 0 k)) (hr : ContinuousOn r (Ioc 0 k))
    (hqexp : (fun t => q t - Q * (t ^ (lam - 1) : ℝ))
      =O[𝓝[>] 0] (fun t => (t ^ (lam₁ - 1) : ℝ)))
    (hrexp : (fun t => r t - R * (t ^ ν : ℝ))
      =O[𝓝[>] 0] (fun t => (t ^ ν₁ : ℝ))) :
    (fun x =>
      (∫ t in (0 : ℝ)..k,
        Complex.exp (-(x * p t : ℝ) + (x ^ (ν / μ) : ℝ) * r t) * q t) /
        (Q * (Real.exp (-x * p 0) / (μ * (P * x) ^ (lam / μ)) : ℝ)) -
      ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(t : ℂ) + R / (P ^ (ν / μ) : ℝ) * (t ^ (ν / μ) : ℝ)) *
          (t ^ (lam / μ - 1) : ℝ))
      =O[atTop] (fun x => x ^ (-min (lam₁ - lam) (min (μ₁ - μ) (ν₁ - ν)) / μ)) := by
  sorry

end Asymptotics
