/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import DLMFMathlib.Analysis.Asymptotics.WatsonKernel
import all TauCeti.Analysis.Asymptotics.AsymptoticExpansion

/-!
# Watson kernels with a logarithmic singularity at zero

Olver, *Asymptotics and Special Functions*, Chapter 9, Lemma 6.1
and §6, pp. 337–339, synopses O-9.07–O-9.08. The logarithmic weight
admits the Macdonald kernel K_0, unlike a globally bounded-kernel hypothesis.
The proof multiplies the kernel by a small power `t^ε`, which makes it bounded by a
stretched exponential, and applies the bounded-kernel Watson lemma
`hasAsymptoticExpansion_integral_kernel_mul_rpow_seq` with shifted Mellin moments.
-/

public noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace Complex.LogSingularKernel

/-- A small positive power absorbs a logarithmic singularity at zero, and the logarithmic
growth at infinity is absorbed by a larger power. -/
theorem rpow_mul_one_add_abs_log_le {ε κ t : ℝ} (hε : 0 < ε) (hεκ : 2 * ε ≤ κ) (ht : 0 < t) :
    t ^ ε * (1 + |Real.log t|) ≤ (1 + 1 / ε) * (1 + t ^ κ) := by
  have hκ0 : 0 ≤ t ^ κ := Real.rpow_nonneg ht.le κ
  have hε1 : 0 ≤ 1 / ε := by positivity
  rcases le_or_gt t 1 with h1 | h1
  · have hle : t ^ ε ≤ 1 := Real.rpow_le_one ht.le h1 hε.le
    have hlog := Real.abs_log_mul_self_rpow_lt t ε ht h1 hε
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht ε)] at hlog
    nlinarith
  · have hlog : |Real.log t| ≤ t ^ ε / ε := by
      rw [abs_of_pos (Real.log_pos h1)]
      exact Real.log_le_rpow_div ht.le hε
    have h2 : t ^ ε * t ^ ε ≤ t ^ κ := by
      rw [← Real.rpow_add ht]
      exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have h3 : t ^ ε ≤ t ^ κ := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    calc t ^ ε * (1 + |Real.log t|) ≤ t ^ ε * (1 + t ^ ε / ε) := by gcongr
      _ = t ^ ε + (t ^ ε * t ^ ε) * (1 / ε) := by ring
      _ ≤ t ^ κ + t ^ κ * (1 / ε) := by gcongr
      _ ≤ (1 + 1 / ε) * (1 + t ^ κ) := by nlinarith

/-- A linear factor is absorbed by halving the rate of exponential decay. -/
theorem one_add_mul_exp_neg_le {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    (1 + y) * Real.exp (-b * y) ≤ (1 + 2 / b) * Real.exp (-(b / 2) * y) := by
  have hsplit : Real.exp (-b * y) = Real.exp (-(b / 2) * y) * Real.exp (-(b / 2) * y) := by
    rw [← Real.exp_add]; ring_nf
  have he1 : Real.exp (-(b / 2) * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 : 0 < Real.exp (-(b / 2) * y) := Real.exp_pos _
  have hy2 : y * Real.exp (-(b / 2) * y) ≤ 2 / b := by
    have h := Real.add_one_le_exp ((b / 2) * y)
    have hinv : Real.exp (-(b / 2) * y) * Real.exp ((b / 2) * y) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [le_div_iff₀ hb]
    nlinarith
  rw [hsplit, ← mul_assoc]
  gcongr
  nlinarith

/-- Multiplying a logarithmically singular kernel by a small power gives a kernel bounded by
a stretched exponential. -/
theorem norm_cpow_smul_le {g : ℝ → ℂ} {A b ε κ : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hε : 0 < ε) (hεκ : 2 * ε ≤ κ)
    (hg : ∀ t > 0, ‖g t‖ ≤ A * (1 + |Real.log t|) * Real.exp (-b * t ^ κ)) (t : ℝ)
    (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ (ε : ℂ) • g t‖ ≤
      A * (1 + 1 / ε) * (1 + 2 / b) * Real.exp (-(b / 2) * t ^ κ) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Complex.ofReal_zero, Complex.zero_cpow (by exact_mod_cast hε.ne'), zero_smul, norm_zero]
    positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re]
  have hκ0 : 0 ≤ t ^ κ := Real.rpow_nonneg ht.le κ
  calc t ^ ε * ‖g t‖ ≤ t ^ ε * (A * (1 + |Real.log t|) * Real.exp (-b * t ^ κ)) :=
        mul_le_mul_of_nonneg_left (hg t ht) (Real.rpow_nonneg ht.le ε)
    _ = A * ((t ^ ε * (1 + |Real.log t|)) * Real.exp (-b * t ^ κ)) := by ring
    _ ≤ A * (((1 + 1 / ε) * (1 + t ^ κ)) * Real.exp (-b * t ^ κ)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (rpow_mul_one_add_abs_log_le hε hεκ ht) (Real.exp_pos _).le) hA.le
    _ = A * (1 + 1 / ε) * ((1 + t ^ κ) * Real.exp (-b * t ^ κ)) := by ring
    _ ≤ A * (1 + 1 / ε) * ((1 + 2 / b) * Real.exp (-(b / 2) * t ^ κ)) := by
        exact mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_le hb hκ0) (by positivity)
    _ = _ := by ring

end Complex.LogSingularKernel

namespace Complex

open LogSingularKernel in

/-- A logarithmically singular, exponentially decaying kernel preserves ramified
power expansions. Olver, Chapter 9, Lemma 6.1 and §6, pp. 337–339. -/
theorem isBigO_integral_log_singular_kernel_sub_sum
    {g f : ℝ → ℂ} {a : ℕ → ℂ} {lam mu A b c κ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hA : 0 < A) (hb : 0 < b)
    (hc : 0 < c) (hκ : 0 < κ)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg : ∀ t > 0, ‖g t‖ ≤ A * (1 + |Real.log t|) * Real.exp (-b * t ^ κ))
    (hlocal : LocallyIntegrableOn f (Ioi 0))
    (hfar : f =O[atTop] (fun v : ℝ => Real.exp (c * v ^ κ)))
    (hexp : ∀ N : ℕ, (fun v => f v - ∑ s ∈ Finset.range N,
      (v : ℂ) ^ ((((s : ℝ) + lam) / mu - 1 : ℝ) : ℂ) * a s) =O[𝓝[>] 0]
        (fun v : ℝ => v ^ (((N : ℝ) + lam) / mu - 1))) (N : ℕ) :
    (fun x : ℝ => (∫ v in Ioi (0 : ℝ), g (x * v) * f v) -
      ∑ s ∈ Finset.range N,
        mellin g (((s : ℝ) + lam) / mu) * a s *
          (x : ℂ) ^ (-(((s : ℝ) + lam) / mu : ℝ) : ℂ)) =O[atTop]
      (fun x : ℝ => x ^ (-((N : ℝ) + lam) / mu)) := by
  set ε : ℝ := min (lam / mu) κ / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hεκ : 2 * ε ≤ κ := by rw [hεdef]; linarith [min_le_right (lam / mu) κ]
  have hεlam : 2 * ε ≤ lam / mu := by rw [hεdef]; linarith [min_le_left (lam / mu) κ]
  set h : ℝ → ℂ := fun t => (t : ℂ) ^ (ε : ℂ) • g t with hh
  set q : ℝ → ℂ := fun v => ((v ^ (-ε) : ℝ) : ℂ) * f v with hq
  set e : ℕ → ℝ := fun n => ((n : ℝ) + lam) / mu - ε with he
  have hepos (n : ℕ) : 0 < e n := by
    have : lam / mu ≤ ((n : ℝ) + lam) / mu := by gcongr; exact le_add_of_nonneg_left n.cast_nonneg
    simp only [he]; linarith
  have hhm : AEStronglyMeasurable h (volume.restrict (Ioi 0)) :=
    ((continuousOn_of_forall_continuousAt fun (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) =>
      Complex.continuousAt_ofReal_cpow_const t (ε : ℂ) (Or.inr ht.ne')).aestronglyMeasurable
        measurableSet_Ioi).smul hgm
  have hpowc : ContinuousOn (fun v : ℝ => ((v ^ (-ε) : ℝ) : ℂ)) (Ioi 0) := fun v hv =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const v (-ε) (Or.inl (ne_of_gt hv)))).continuousWithinAt
  have hqi : LocallyIntegrableOn q (Ioi 0) :=
    hlocal.continuousOn_mul hpowc isOpen_Ioi.isLocallyClosed
  have hqb : q =O[atTop] (fun v => Real.exp (c * v ^ κ)) := by
    have h1 : (fun v : ℝ => ((v ^ (-ε) : ℝ) : ℂ)) =O[atTop] (fun _ => (1 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop 1] with v hv
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), norm_one,
        one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith)
    simpa only [one_mul] using h1.mul hfar
  have hqexp (M : ℕ) : (fun t => q t - ∑ n ∈ Finset.range M, ((t ^ (e n - 1) : ℝ) : ℂ) * a n)
      =O[𝓝[>] 0] (fun t => t ^ (e M - 1)) := by
    have h1 := (isBigO_refl (fun v : ℝ => v ^ (-ε)) (𝓝[>] 0)).smul (hexp M)
    refine h1.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      simp only [hq, Complex.real_smul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.ofReal_cpow (le_of_lt hv), ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add hv]
      simp only [he]; ring_nf
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [smul_eq_mul, ← Real.rpow_add hv]
      simp only [he]; ring_nf
  have H := hasAsymptoticExpansion_integral_kernel_mul_rpow_seq hepos
    (by positivity : 0 ≤ A * (1 + 1 / ε) * (1 + 2 / b)) (by positivity : 0 < b / 2) hc hκ
    hhm (norm_cpow_smul_le hA hb hε hεκ hg) hqi hqb hqexp N
  have hM (n : ℕ) : mellin h (e n) = mellin g (((n : ℝ) + lam) / mu) := by
    rw [hh, mellin_cpow_smul]
    congr 1
    simp only [he]; push_cast; ring
  have hI {x : ℝ} (hx : 0 < x) : (∫ t in Ioi (0 : ℝ), h (x * t) * q t) =
      ((x ^ ε : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), g (x * t) * f t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [hh, hq, smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (le_of_lt ht),
      ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_cpow (le_of_lt ht)]
    have h1 : ((t ^ ε : ℝ) : ℂ) * ((t ^ (-ε) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    linear_combination ((x ^ ε : ℝ) : ℂ) * g (x * t) * f t * h1
  refine ((isBigO_refl (fun x : ℝ => x ^ (-ε)) atTop).smul H).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hxε : ((x ^ (-ε) : ℝ) : ℂ) * ((x ^ ε : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero,
        Complex.ofReal_one]
    simp only [hI hx, hM, Complex.real_smul, mul_sub, Finset.mul_sum]
    congr 1
    · rw [← mul_assoc, hxε, one_mul]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le]
      have hx2 : ((x ^ (-ε) : ℝ) : ℂ) * ((x ^ (-e n) : ℝ) : ℂ) =
          ((x ^ (-(((n : ℝ) + lam) / mu)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add hx]
        simp only [he]; ring_nf
      linear_combination mellin g (((n : ℝ) + lam) / mu) * a n * hx2
  · filter_upwards [eventually_gt_atTop 0] with x hx
    rw [smul_eq_mul, ← Real.rpow_add hx]
    simp only [he]; ring_nf


end Complex
