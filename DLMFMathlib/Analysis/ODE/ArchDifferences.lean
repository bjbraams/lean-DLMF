/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import DLMFMathlib.Analysis.ODE.SturmComparison

/-!
# Alternating differences of oscillation arches and zeros

Andrews, Askey and Roy, *Special Functions*, Theorem 4.15.1, pp. 229–230. The highest derivative
need only exist;
no extra continuity of that derivative is imposed.

The statements for infinite zero sequences follow from the finite-window statements applied
to shifted sequences; for corresponding zeros of two solutions the shift uses that consecutive
zeros keep their initial order (`ODE.lt_of_consecutive_zeros`, by Sturm separation, or by the
simplicity of zeros when the two solutions are dependent).

Sturm's strict comparison before the first zero (Theorem 4.14.2),
`ODE.abs_solution_lt_of_potential_lt`, is proved by the Wronskian argument: the Wronskian of
the two solutions vanishes at the initial point and increases while both are positive, which
first keeps the comparison solution positive and then makes the quotient `(u₂ - u₁) / u₁`
increasing (`ODE.lt_solution_of_potential_lt_of_pos`).
-/

public noncomputable section
open Set MeasureTheory Filter Topology
namespace ODE

/-- The finite-window Lorch–Szegő theorem on a possibly closed interval.
Andrews–Askey–Roy, Theorem 4.15.1. Only `n+2` consecutive zeros are required;
the highest amplitude derivative exists only in the interior. -/
theorem finite_arch_and_zero_forwardDifferences_pos {U : Set ℝ}
    (hconvex : Convex ℝ U) {q y₁ y₂ y : ℝ → ℝ} (n : ℕ)
    (hq : ContinuousOn q U)
    (hsol : ∀ f ∈ [y₁, y₂, y], ∀ t ∈ U,
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hynonzero : ∃ t ∈ U, y t ≠ 0)
    (hdiff : ∀ j < n, DifferentiableOn ℝ
      (iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2)) (interior U))
    (hcont : ∀ j < n, ContinuousOn
      (iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hpositive : ∀ j ≤ n, ∀ t ∈ interior U,
      0 < (-1 : ℝ) ^ j * iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2) t)
    {x : ℕ → ℝ} (hx : StrictMonoOn x (Iic (n + 1)))
    (hxU : ∀ k ≤ n + 1, x k ∈ U) (hzero : ∀ k ≤ n + 1, y (x k) = 0)
    (hnext : ∀ k ≤ n, ∀ t ∈ Ioo (x k) (x (k + 1)), y t ≠ 0)
    {lam : ℝ} (hlam : -1 < lam) :
    (∀ k ≤ n, IntervalIntegrable (fun t => |y t| ^ lam) volume (x k) (x (k + 1))) ∧
    0 < (-1 : ℝ) ^ n * (fwdDiff (1 : ℕ))^[n]
      (fun j => ∫ t in x j..x (j + 1), |y t| ^ lam) 0 ∧
    0 < (-1 : ℝ) ^ n * (fwdDiff (1 : ℕ))^[n + 1] x 0 := by
  sorry

/-- Lorch–Szegő arch and zero differences. Andrews–Askey–Roy, Theorem 4.15.1.
The sequences enumerate consecutive zeros inside an interval, without choosing an origin. -/
theorem arch_and_zero_forwardDifferences_pos {U : Set ℝ} (hU : IsOpen U)
    (hconvex : Convex ℝ U) {q y₁ y₂ y : ℝ → ℝ} {N : ℕ}
    (hq : ContinuousOn q U)
    (hsol : ∀ f ∈ [y₁, y₂, y], ∀ t ∈ U,
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hynonzero : ∃ t ∈ U, y t ≠ 0)
    (hdiff : ∀ n < N, DifferentiableOn ℝ
      (iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hcont : ∀ n < N, ContinuousOn
      (iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hpositive : ∀ n ≤ N, ∀ t ∈ U,
      0 < (-1 : ℝ) ^ n * iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2) t)
    {x : ℕ → ℝ} (hx : StrictMono x) (hxU : ∀ k, x k ∈ U)
    (hzero : ∀ k, y (x k) = 0)
    (hnext : ∀ k, ∀ t ∈ Ioo (x k) (x (k + 1)), y t ≠ 0)
    {lam : ℝ} (hlam : -1 < lam) :
    (∀ k, IntervalIntegrable (fun t => |y t| ^ lam) volume (x k) (x (k + 1))) ∧
    (∀ n ≤ N, ∀ k, 0 < (-1 : ℝ) ^ n *
      (fwdDiff (1 : ℕ))^[n]
        (fun j => ∫ t in x j..x (j + 1), |y t| ^ lam) k) ∧
    ∀ n, 1 ≤ n → n ≤ N + 1 → ∀ k,
      0 < (-1 : ℝ) ^ (n - 1) * (fwdDiff (1 : ℕ))^[n] x k := by
  have hfin : ∀ n ≤ N, ∀ k, _ := fun n hn k =>
    finite_arch_and_zero_forwardDifferences_pos hconvex n hq hsol hindep hynonzero
      (fun j hj => by rw [hU.interior_eq]; exact hdiff j (by omega))
      (fun j hj => hcont j (by omega))
      (fun j hj t ht => hpositive j (hj.trans hn) t (by rwa [hU.interior_eq] at ht))
      (x := fun j => x (j + k)) (fun i _ j _ hij => hx (by omega)) (fun j _ => hxU _)
      (fun j _ => hzero _)
      (fun j _ t ht => hnext (j + k) t (by rwa [show j + 1 + k = j + k + 1 by omega] at ht))
      hlam
  have hshift : ∀ k, (fun j => ∫ t in x (j + k)..x (j + 1 + k), |y t| ^ lam) =
      fun j => (fun i => ∫ t in x i..x (i + 1), |y t| ^ lam) (j + k) := fun k => by
    funext j
    rw [Nat.add_right_comm]
  refine ⟨fun k => by simpa [add_comm] using (hfin 0 (Nat.zero_le _) k).1 0 le_rfl,
    fun n hn k => ?_, fun n hn₁ hn₂ k => ?_⟩
  · have h := (hfin n hn k).2.1
    rwa [hshift, fwdDiff_iter_comp_add (f := fun i => ∫ t in x i..x (i + 1), |y t| ^ lam),
      zero_add] at h
  · have h := (hfin (n - 1) (by omega) k).2.2
    rwa [Nat.sub_add_cancel hn₁, fwdDiff_iter_comp_add (f := x), zero_add] at h

/-- The finite-window alternating difference of corresponding solution zeros.
Andrews–Askey–Roy, Theorem 4.15.1, final assertion. Only `n+1` paired zeros
are used, so the result applies on finite closed regular intervals. -/
theorem finite_zero_offset_forwardDifferences_pos {U : Set ℝ}
    (hconvex : Convex ℝ U) {q y₁ y₂ y v : ℝ → ℝ} (n : ℕ)
    (hq : ContinuousOn q U)
    (hsol : ∀ f ∈ [y₁, y₂, y, v], ∀ t ∈ U,
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hynonzero : ∃ t ∈ U, y t ≠ 0) (hvnonzero : ∃ t ∈ U, v t ≠ 0)
    (hdiff : ∀ j < n, DifferentiableOn ℝ
      (iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2)) (interior U))
    (hcont : ∀ j < n, ContinuousOn
      (iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hpositive : ∀ j ≤ n, ∀ t ∈ interior U,
      0 < (-1 : ℝ) ^ j * iteratedDeriv j (fun t => y₁ t ^ 2 + y₂ t ^ 2) t)
    {x z : ℕ → ℝ} (hx : StrictMonoOn x (Iic n)) (hz : StrictMonoOn z (Iic n))
    (hxU : ∀ k ≤ n, x k ∈ U) (hzU : ∀ k ≤ n, z k ∈ U)
    (hzero : ∀ k ≤ n, y (x k) = 0 ∧ v (z k) = 0)
    (hnext : ∀ k < n, (∀ t ∈ Ioo (x k) (x (k + 1)), y t ≠ 0) ∧
      ∀ t ∈ Ioo (z k) (z (k + 1)), v t ≠ 0)
    (horder : x 0 < z 0) :
    0 < (-1 : ℝ) ^ n * (fwdDiff (1 : ℕ))^[n] (fun j => z j - x j) 0 := by
  sorry

/-- A function with zero derivative at every point of a convex set of reals is constant
there. -/
theorem eq_of_hasDerivAt_zero_of_convex {U : Set ℝ} (hconvex : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ∀ t ∈ U, HasDerivAt f 0 t) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) : f s = f t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  rcases hst.eq_or_lt with rfl | hlt
  · rfl
  have hsub : Icc s t ⊆ U := hconvex.ordConnected.out hs ht
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt
    (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (hsub (Ioo_subset_Icc_self hx)))
  rw [eq_div_iff (sub_pos.mpr hlt).ne', zero_mul] at hc
  linarith

/-- The Wronskian `f g' - f' g` of two solutions of `w'' = -q w` has zero derivative. -/
theorem hasDerivAt_wronskian_zero {q f g : ℝ → ℝ} {t : ℝ}
    (hf : HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hg : HasDerivAt g (deriv g t) t ∧ HasDerivAt (deriv g) (-q t * g t) t) :
    HasDerivAt (fun s => f s * deriv g s - deriv f s * g s) 0 t := by
  convert (hf.1.mul hg.2).sub (hf.2.mul hg.1) using 1
  ring

/-- If `y₁, y₂` are independent solutions of `w'' = -q w` on a convex set, a solution that is
somewhere nonzero has only simple zeros. -/
theorem deriv_ne_zero_of_eq_zero {U : Set ℝ} (hconvex : Convex ℝ U) {q y₁ y₂ f : ℝ → ℝ}
    (hsol : ∀ g ∈ [y₁, y₂, f], ∀ t ∈ U,
      HasDerivAt g (deriv g t) t ∧ HasDerivAt (deriv g) (-q t * g t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hnonzero : ∃ t ∈ U, f t ≠ 0) {t : ℝ} (ht : t ∈ U) (hft : f t = 0) : deriv f t ≠ 0 := by
  intro hd
  obtain ⟨t₀, ht₀, hW₀⟩ := hindep
  obtain ⟨s, hs, hfs⟩ := hnonzero
  have hc := fun (g h : ℝ → ℝ) (hg : g ∈ [y₁, y₂, f]) (hh : h ∈ [y₁, y₂, f]) {a b : ℝ}
      (ha : a ∈ U) (hb : b ∈ U) =>
    eq_of_hasDerivAt_zero_of_convex hconvex
      (fun r hr => hasDerivAt_wronskian_zero (hsol g hg r hr) (hsol h hh r hr)) ha hb
  have h1 := hc f y₁ (by simp) (by simp) hs ht
  have h2 := hc f y₂ (by simp) (by simp) hs ht
  have h3 := hc y₁ y₂ (by simp) (by simp) hs ht₀
  simp only [hft, hd, zero_mul, sub_zero] at h1 h2
  apply hW₀
  rw [← h3]
  refine (mul_eq_zero.mp ?_).resolve_left hfs
  linear_combination y₁ s * h2 - y₂ s * h1

/-- Consecutive zeros of two nontrivial solutions of the same equation keep their initial
order: if `x 0 < z 0` then `x k < z k` for every `k`. -/
theorem lt_of_consecutive_zeros {U : Set ℝ} (hconvex : Convex ℝ U) {q y₁ y₂ y v : ℝ → ℝ}
    (hsol : ∀ f ∈ [y₁, y₂, y, v], ∀ t ∈ U,
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hvnonzero : ∃ t ∈ U, v t ≠ 0)
    {x z : ℕ → ℝ} (hz : StrictMono z) (hzU : ∀ k, z k ∈ U)
    (hzero : ∀ k, y (x k) = 0 ∧ v (z k) = 0)
    (hnext : ∀ k, (∀ t ∈ Ioo (x k) (x (k + 1)), y t ≠ 0) ∧
      ∀ t ∈ Ioo (z k) (z (k + 1)), v t ≠ 0)
    (horder : x 0 < z 0) : ∀ k, x k < z k := by
  intro k
  induction k with
  | zero => exact horder
  | succ k ih =>
    by_contra hle
    rw [not_lt] at hle
    have hzk : z k < z (k + 1) := hz (Nat.lt_succ_self k)
    have hsub : Icc (z k) (z (k + 1)) ⊆ U := hconvex.ordConnected.out (hzU k) (hzU (k + 1))
    have hsy := fun t (ht : t ∈ U) => hsol y (by simp) t ht
    have hsv := fun t (ht : t ∈ U) => hsol v (by simp) t ht
    by_cases hW : y (z k) * deriv v (z k) - deriv y (z k) * v (z k) = 0
    · have hd := deriv_ne_zero_of_eq_zero hconvex (f := v)
        (fun g hg t ht => hsol g (by simp at hg ⊢; tauto) t ht) hindep hvnonzero (hzU k)
        (hzero k).2
      rw [(hzero k).2, mul_zero, sub_zero] at hW
      exact (hnext k).1 (z k) ⟨ih, hzk.trans_le hle⟩ ((mul_eq_zero.mp hW).resolve_right hd)
    · obtain ⟨-, -, t, ht, hyt⟩ := sturm_separation (p := fun _ => 1) (q := q) hzk
        (fun t ht => (hsv t (hsub ht)).1)
        (fun t ht => by simpa only [one_mul, neg_mul] using (hsv t (hsub ht)).2)
        (fun t ht => (hsy t (hsub ht)).1)
        (fun t ht => by simpa only [one_mul, neg_mul] using (hsy t (hsub ht)).2)
        zero_le_one zero_le_one (hzero k).2 (hzero (k + 1)).2 (hnext k).2
        ⟨z k, left_mem_Icc.mpr hzk.le, fun h => hW (by
          simp only [sturmWronskian, one_mul] at h; linarith)⟩
      exact (hnext k).1 t ⟨ih.trans ht.1, ht.2.trans_le hle⟩ hyt

/-- Alternating differences of corresponding zeros of two solutions.
Andrews–Askey–Roy, Theorem 4.15.1, final assertion. A fixed shift of either
zero sequence is permitted; only their initial ordering is required. -/
theorem zero_offset_forwardDifferences_pos {U : Set ℝ} (hU : IsOpen U)
    (hconvex : Convex ℝ U) {q y₁ y₂ y v : ℝ → ℝ} {N : ℕ}
    (hq : ContinuousOn q U)
    (hsol : ∀ f ∈ [y₁, y₂, y, v], ∀ t ∈ U,
      HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (-q t * f t) t)
    (hindep : ∃ t ∈ U, y₁ t * deriv y₂ t - deriv y₁ t * y₂ t ≠ 0)
    (hynonzero : ∃ t ∈ U, y t ≠ 0) (hvnonzero : ∃ t ∈ U, v t ≠ 0)
    (hdiff : ∀ n < N, DifferentiableOn ℝ
      (iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hcont : ∀ n < N, ContinuousOn
      (iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2)) U)
    (hpositive : ∀ n ≤ N, ∀ t ∈ U,
      0 < (-1 : ℝ) ^ n * iteratedDeriv n (fun t => y₁ t ^ 2 + y₂ t ^ 2) t)
    {x z : ℕ → ℝ} (hx : StrictMono x) (hz : StrictMono z)
    (hxU : ∀ k, x k ∈ U) (hzU : ∀ k, z k ∈ U)
    (hzero : ∀ k, y (x k) = 0 ∧ v (z k) = 0)
    (hnext : ∀ k, (∀ t ∈ Ioo (x k) (x (k + 1)), y t ≠ 0) ∧
      ∀ t ∈ Ioo (z k) (z (k + 1)), v t ≠ 0)
    (horder : x 0 < z 0) :
    ∀ n ≤ N, ∀ k, 0 < (-1 : ℝ) ^ n *
      (fwdDiff (1 : ℕ))^[n] (fun j => z j - x j) k := by
  have hxz := lt_of_consecutive_zeros hconvex hsol hindep hvnonzero hz hzU hzero hnext horder
  intro n hn k
  have h := finite_zero_offset_forwardDifferences_pos hconvex n hq hsol hindep hynonzero
    hvnonzero (fun j hj => by rw [hU.interior_eq]; exact hdiff j (by omega))
    (fun j hj => hcont j (by omega))
    (fun j hj t ht => hpositive j (hj.trans hn) t (by rwa [hU.interior_eq] at ht))
    (x := fun j => x (j + k)) (z := fun j => z (j + k))
    (fun i _ j _ hij => hx (by omega)) (fun i _ j _ hij => hz (by omega))
    (fun j _ => hxU _) (fun j _ => hzU _) (fun j _ => hzero _)
    (fun j _ => by simpa only [Nat.add_right_comm j 1 k] using hnext (j + k))
    (by simpa using hxz k)
  rwa [fwdDiff_iter_comp_add (f := fun j => z j - x j), zero_add] at h

/-- A function that is `C¹` on `[a, b]` (derivative `f'` in the interior, `f'` continuous on
`[a, b]`) and either positive at `a`, or vanishes at `a` with `f' a > 0`, is positive just to
the right of `a`. -/
theorem eventually_pos_nhdsGT_of_pos_or_deriv_pos {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (h : 0 < f a ∨ (f a = 0 ∧ 0 < f' a)) : ∀ᶠ t in 𝓝[>] a, 0 < f t := by
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  rcases h with h | ⟨h0, h⟩
  · exact hle ((hf a ha).eventually (lt_mem_nhds h))
  · have hev : ∀ᶠ s in 𝓝[>] a, 0 < f' s ∧ s ∈ Ioo a b :=
      Filter.Eventually.and (hle ((hf' a ha).eventually (lt_mem_nhds h)))
        (Ioo_mem_nhdsGT hab)
    obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    have htb : t < b := (hsub ht).2.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht.1
      (hf.mono (Icc_subset_Icc_right htb.le))
      (fun x hx => hd x ⟨hx.1, hx.2.trans htb⟩)
    have hξpos : 0 < f' ξ := (hsub ⟨hξ.1, hξ.2.trans ht.2⟩).1
    rw [h0, sub_zero] at hslope
    have hta : 0 < t - a := sub_pos.mpr ht.1
    have := mul_pos hξpos hta
    rwa [hslope, div_mul_cancel₀ _ hta.ne'] at this

/-- A `C¹` function on `[a, b]` that is positive on `(a, b)` and does not vanish together with
its derivative at `a` is either positive at `a`, or vanishes there with positive derivative. -/
theorem pos_or_deriv_pos_of_pos_right {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ContinuousOn f' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < f t)
    (hnonzero : f a ≠ 0 ∨ f' a ≠ 0) : 0 < f a ∨ (f a = 0 ∧ 0 < f' a) := by
  have hle : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
  have hfa : 0 ≤ f a := ge_of_tendsto ((hf a ⟨le_rfl, hab.le⟩).tendsto.mono_left hle)
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) fun t ht => (hpos t ht).le)
  rcases hfa.lt_or_eq with h | h
  · exact Or.inl h
  refine Or.inr ⟨h.symm, ?_⟩
  rcases (hnonzero.resolve_left (not_not.mpr h.symm)).lt_or_gt with hn | hp
  · have hneg := eventually_pos_nhdsGT_of_pos_or_deriv_pos hab hf.neg hf'.neg
      (fun t ht => (hd t ht).neg) (Or.inr ⟨by rw [Pi.neg_apply, ← h, neg_zero], neg_pos.mpr hn⟩)
    obtain ⟨t, ht₁, ht₂⟩ := (hneg.and (Ioo_mem_nhdsGT hab)).exists
    exact absurd (hpos t ht₂) (not_lt.mpr (neg_pos.mp ht₁).le)
  · exact hp

/-- Sturm's Wronskian `u₁ u₂' - u₁' u₂` of two solutions with the same Cauchy data at `a`
is positive at `c ∈ (a, b]` when `q₂ < q₁` and both solutions are positive on `(a, c)`. -/
theorem wronskian_pos_of_potential_lt {a b c : ℝ} (hc : c ∈ Ioc a b)
    {q₁ q₂ u₁ u₂ u₁' u₂' : ℝ → ℝ}
    (hcont : ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₁' (Icc a b) ∧
      ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₂' (Icc a b))
    (hsol₁ : ∀ t ∈ Ioo a b, HasDerivAt u₁ (u₁' t) t ∧ HasDerivAt u₁' (-q₁ t * u₁ t) t)
    (hsol₂ : ∀ t ∈ Ioo a b, HasDerivAt u₂ (u₂' t) t ∧ HasDerivAt u₂' (-q₂ t * u₂ t) t)
    (hpotential : ∀ t ∈ Ioo a b, q₂ t < q₁ t) (hinit : u₁ a = u₂ a ∧ u₁' a = u₂' a)
    (hpos₁ : ∀ t ∈ Ioo a c, 0 < u₁ t) (hpos₂ : ∀ t ∈ Ioo a c, 0 < u₂ t) :
    0 < u₁ c * u₂' c - u₁' c * u₂ c := by
  set W := fun t => u₁ t * u₂' t - u₁' t * u₂ t
  have hWc : ContinuousOn W (Icc a c) :=
    ((hcont.1.mul hcont.2.2.2).sub (hcont.2.1.mul hcont.2.2.1)).mono
      (Icc_subset_Icc_right hc.2)
  have hmono : StrictMonoOn W (Icc a c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a c) hWc fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_le hc.2⟩
    have hd : HasDerivAt W ((q₁ x - q₂ x) * u₁ x * u₂ x) x := by
      have h := ((hsol₁ x hx').1.mul (hsol₂ x hx').2).sub ((hsol₁ x hx').2.mul (hsol₂ x hx').1)
      convert h using 1
      ring
    rw [hd.deriv]
    exact mul_pos (mul_pos (sub_pos.mpr (hpotential x hx')) (hpos₁ x hx)) (hpos₂ x hx)
  have h := hmono ⟨le_rfl, hc.1.le⟩ ⟨hc.1.le, le_rfl⟩ hc.1
  have hWa : W a = 0 := by simp only [W, hinit.1, hinit.2]; ring
  rwa [hWa] at h

/-- If `q₂ < q₁`, `u₁` is positive on `(a, b)` and `u₂` has the same nonzero Cauchy data at `a`,
then `u₂` is positive on `(a, b)` as well. -/
theorem pos_of_potential_lt {a b : ℝ} (hab : a < b) {q₁ q₂ u₁ u₂ u₁' u₂' : ℝ → ℝ}
    (hcont : ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₁' (Icc a b) ∧
      ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₂' (Icc a b))
    (hsol₁ : ∀ t ∈ Ioo a b, HasDerivAt u₁ (u₁' t) t ∧ HasDerivAt u₁' (-q₁ t * u₁ t) t)
    (hsol₂ : ∀ t ∈ Ioo a b, HasDerivAt u₂ (u₂' t) t ∧ HasDerivAt u₂' (-q₂ t * u₂ t) t)
    (hpotential : ∀ t ∈ Ioo a b, q₂ t < q₁ t) (hinit : u₁ a = u₂ a ∧ u₁' a = u₂' a)
    (hnonzero : u₁ a ≠ 0 ∨ u₁' a ≠ 0) (hpos : ∀ t ∈ Ioo a b, 0 < u₁ t) :
    ∀ t ∈ Ioo a b, 0 < u₂ t := by
  have hP := pos_or_deriv_pos_of_pos_right hab hcont.1 hcont.2.1 (fun t ht => (hsol₁ t ht).1)
    hpos hnonzero
  rw [hinit.1, hinit.2] at hP
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_pos_nhdsGT_of_pos_or_deriv_pos hab hcont.2.2.1 hcont.2.2.2
      (fun t ht => (hsol₂ t ht).1) hP)
  set c' := (a + min c b) / 2
  have hc' : c' ∈ Ioo a c ∧ c' < b := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [c'] <;>
      linarith [min_le_left c b, min_le_right c b, lt_min (mem_Ioi.mp hc) hab]
  have hlow : ∀ t ∈ Ioc a c', 0 < u₂ t := fun t ht =>
    hsub ⟨ht.1, ht.2.trans_lt hc'.1.2⟩
  have hne : ∀ t ∈ Ioo a b, u₂ t ≠ 0 := by
    intro t ht h0
    have hct : c' < t := lt_of_not_ge fun h => (hlow t ⟨ht.1, h⟩).ne' h0
    set S := Icc c' t ∩ u₂ ⁻¹' {0}
    have hS : IsClosed S := (hcont.2.2.1.mono (Icc_subset_Icc (hc'.1.1.le) ht.2.le))
      |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hzS : sInf S ∈ S := hS.csInf_mem ⟨t, ⟨hct.le, le_rfl⟩, h0⟩ ⟨c', fun s hs => hs.1.1⟩
    set z := sInf S
    have hz : z ∈ Ioo a b := ⟨hc'.1.1.trans_le hzS.1.1, hzS.1.2.trans_lt ht.2⟩
    have hbdd : BddBelow S := ⟨c', fun s hs => hs.1.1⟩
    have hne' : ∀ s ∈ Ioo a z, u₂ s ≠ 0 := by
      intro s hs h'
      rcases le_or_gt s c' with h | h
      · exact (hlow s ⟨hs.1, h⟩).ne' h'
      · exact (not_le.mpr hs.2) (csInf_le hbdd ⟨⟨h.le, hs.2.le.trans hzS.1.2⟩, h'⟩)
    have hcz : c' < z := lt_of_le_of_ne hzS.1.1 fun h => (hlow c' ⟨hc'.1.1, le_rfl⟩).ne'
      (h ▸ hzS.2)
    have hpos₂ : ∀ s ∈ Ioo a z, 0 < u₂ s :=
      (pos_or_neg_of_ne_zero (hcont.2.2.1.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_right hz.2.le))) hne').resolve_right fun h =>
          (h c' ⟨hc'.1.1, hcz⟩).not_gt (hlow c' ⟨hc'.1.1, le_rfl⟩)
    have hW := wronskian_pos_of_potential_lt ⟨hz.1, hz.2.le⟩ hcont hsol₁ hsol₂ hpotential hinit
      (fun s hs => hpos s ⟨hs.1, hs.2.trans hz.2⟩) hpos₂
    have hd := nonpos_of_hasDerivAt_of_eq_zero_right hz.1 (hsol₂ z hz).1 hzS.2
      fun x hx => (hpos₂ x hx).le
    have h2 : u₂ z = 0 := hzS.2
    rw [h2, mul_zero, sub_zero] at hW
    exact hW.not_ge (mul_nonpos_of_nonneg_of_nonpos (hpos z hz).le hd)
  exact (pos_or_neg_of_ne_zero (hcont.2.2.1.mono Ioo_subset_Icc_self) hne).resolve_right
    fun h => (h c' ⟨hc'.1.1, hc'.2⟩).not_gt (hlow c' ⟨hc'.1.1, le_rfl⟩)

/-- Sturm's comparison for a positive solution: if `q₂ < q₁` on `(a, b)`, `u₁` is positive on
`(a, b)` and `u₂` has the same nonzero Cauchy data at `a`, then `u₁ < u₂` on `(a, b)`, and `u₂`
does not vanish at a zero `b` of `u₁`. Andrews–Askey–Roy, Theorem 4.14.2. -/
theorem lt_solution_of_potential_lt_of_pos {a b : ℝ} (hab : a < b)
    {q₁ q₂ u₁ u₂ u₁' u₂' : ℝ → ℝ}
    (hcont : ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₁' (Icc a b) ∧
      ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₂' (Icc a b))
    (hsol₁ : ∀ t ∈ Ioo a b, HasDerivAt u₁ (u₁' t) t ∧ HasDerivAt u₁' (-q₁ t * u₁ t) t)
    (hsol₂ : ∀ t ∈ Ioo a b, HasDerivAt u₂ (u₂' t) t ∧ HasDerivAt u₂' (-q₂ t * u₂ t) t)
    (hpotential : ∀ t ∈ Ioo a b, q₂ t < q₁ t) (hinit : u₁ a = u₂ a ∧ u₁' a = u₂' a)
    (hnonzero : u₁ a ≠ 0 ∨ u₁' a ≠ 0) (hpos : ∀ t ∈ Ioo a b, 0 < u₁ t) :
    (∀ t ∈ Ioo a b, u₁ t < u₂ t) ∧ (u₁ b = 0 → u₂ b ≠ 0) := by
  have hpos₂ := pos_of_potential_lt hab hcont hsol₁ hsol₂ hpotential hinit hnonzero hpos
  have hW : ∀ c ∈ Ioc a b, 0 < u₁ c * u₂' c - u₁' c * u₂ c := fun c hc =>
    wronskian_pos_of_potential_lt hc hcont hsol₁ hsol₂ hpotential hinit
      (fun s hs => hpos s ⟨hs.1, hs.2.trans_le hc.2⟩)
      (fun s hs => hpos₂ s ⟨hs.1, hs.2.trans_le hc.2⟩)
  refine ⟨fun s hs => ?_, fun h1 h2 => by simpa [h1, h2] using hW b ⟨hab, le_rfl⟩⟩
  by_contra hle
  set R := fun t => (u₂ t - u₁ t) / u₁ t
  have hR : StrictMonoOn R (Ioo a b) := by
    have hd : ∀ x ∈ Ioo a b, HasDerivAt R
        ((u₁ x * u₂' x - u₁' x * u₂ x) / u₁ x ^ 2) x := fun x hx => by
      convert HasDerivAt.div (c := fun t => u₂ t - u₁ t) ((hsol₂ x hx).1.sub (hsol₁ x hx).1)
        (hsol₁ x hx).1 (hpos x hx).ne' using 1
      ring
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact div_pos (hW x ⟨hx.1, hx.2.le⟩) (pow_pos (hpos x hx) 2)
  set s₁ := (a + s) / 2
  have hs₁ : s₁ ∈ Ioo a b ∧ s₁ < s := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [s₁] <;> linarith [hs.1, hs.2]
  set m := R s₁
  have hm : m < 0 := (hR hs₁.1 hs hs₁.2).trans_le
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (hpos s hs).le)
  have hG := eventually_pos_nhdsGT_of_pos_or_deriv_pos hab
    (f := fun t => u₂ t - u₁ t - m * u₁ t) (f' := fun t => u₂' t - u₁' t - m * u₁' t)
    ((hcont.2.2.1.sub hcont.1).sub (hcont.1.const_smul m))
    ((hcont.2.2.2.sub hcont.2.1).sub (hcont.2.1.const_smul m))
    (fun t ht => ((hsol₂ t ht).1.sub (hsol₁ t ht).1).sub ((hsol₁ t ht).1.const_mul m))
    (by
      rcases pos_or_deriv_pos_of_pos_right hab hcont.1 hcont.2.1 (fun t ht => (hsol₁ t ht).1)
        hpos hnonzero with h | ⟨h0, h⟩
      · left; rw [← hinit.1]; nlinarith
      · right; rw [← hinit.1, ← hinit.2, h0]; constructor <;> nlinarith)
  obtain ⟨t, ht₁, ht₂⟩ := (hG.and (Ioo_mem_nhdsGT hs₁.1.1)).exists
  have ht : t ∈ Ioo a b := ⟨ht₂.1, ht₂.2.trans hs₁.1.2⟩
  have hRt : R t < m := hR ht hs₁.1 ht₂.2
  rw [div_lt_iff₀ (hpos t ht)] at hRt
  linarith

/-- The statements for infinite zero sequences follow from the finite-window statements applied
to shifted sequences; for corresponding zeros of two solutions the shift uses that consecutive
zeros keep their initial order (`ODE.lt_of_consecutive_zeros`, by Sturm separation, or by the
simplicity of zeros when the two solutions are dependent).

Sturm's strict comparison before the first zero for matching nonzero initial data.
Andrews–Askey–Roy, Theorem 4.14.2.
A zero at the initial endpoint is permitted, but is not counted as the first later zero. -/
theorem abs_solution_lt_of_potential_lt {a b : ℝ} (hab : a < b)
    {q₁ q₂ u₁ u₂ : ℝ → ℝ} (hq₁ : ContinuousOn q₁ (Ioo a b))
    (hq₂ : ContinuousOn q₂ (Ioo a b))
    (hcontinuous₁ : ContinuousOn u₁ (Icc a b) ∧ ContinuousOn (deriv u₁) (Icc a b))
    (hcontinuous₂ : ContinuousOn u₂ (Icc a b) ∧ ContinuousOn (deriv u₂) (Icc a b))
    (hsol₁ : ∀ t ∈ Ioo a b,
      HasDerivAt u₁ (deriv u₁ t) t ∧ HasDerivAt (deriv u₁) (-q₁ t * u₁ t) t)
    (hsol₂ : ∀ t ∈ Ioo a b,
      HasDerivAt u₂ (deriv u₂ t) t ∧ HasDerivAt (deriv u₂) (-q₂ t * u₂ t) t)
    (hpotential : ∀ t ∈ Ioo a b, q₂ t < q₁ t)
    (hinit : u₁ a = u₂ a ∧ deriv u₁ a = deriv u₂ a)
    (hnonzero : u₁ a ≠ 0 ∨ deriv u₁ a ≠ 0)
    (hnext : ∀ t ∈ Ioo a b, u₁ t ≠ 0) :
    (∀ t ∈ Ioo a b, |u₁ t| < |u₂ t|) ∧
      (u₁ b = 0 → u₂ b ≠ 0) := by
  have hcont := And.intro hcontinuous₁.1 (And.intro hcontinuous₁.2 hcontinuous₂)
  rcases pos_or_neg_of_ne_zero (hcontinuous₁.1.mono Ioo_subset_Icc_self) hnext with h | h
  · obtain ⟨hlt, hb⟩ := lt_solution_of_potential_lt_of_pos hab hcont hsol₁ hsol₂ hpotential
      hinit hnonzero h
    refine ⟨fun t ht => ?_, hb⟩
    rw [abs_of_pos (h t ht), abs_of_pos ((h t ht).trans (hlt t ht))]
    exact hlt t ht
  · have hneg : ∀ u u' q : ℝ → ℝ,
        (∀ t ∈ Ioo a b, HasDerivAt u (u' t) t ∧ HasDerivAt u' (-q t * u t) t) →
        ∀ t ∈ Ioo a b, HasDerivAt (-u) ((-u') t) t ∧ HasDerivAt (-u') (-q t * (-u) t) t :=
      fun u u' q hu t ht => ⟨(hu t ht).1.neg, by
        simpa only [Pi.neg_apply, mul_neg] using (hu t ht).2.neg⟩
    obtain ⟨hlt, hb⟩ := lt_solution_of_potential_lt_of_pos hab
      ⟨hcont.1.neg, hcont.2.1.neg, hcont.2.2.1.neg, hcont.2.2.2.neg⟩
      (hneg _ _ _ hsol₁) (hneg _ _ _ hsol₂) hpotential
      (by simp only [Pi.neg_apply, hinit, and_self])
      (by simpa only [Pi.neg_apply, ne_eq, neg_eq_zero] using hnonzero)
      (fun t ht => neg_pos.mpr (h t ht))
    refine ⟨fun t ht => ?_, fun h1 h2 => hb (by simp [h1]) (by simp [h2])⟩
    rw [abs_of_neg (h t ht)]
    exact (hlt t ht).trans_le (neg_le_abs _)

end ODE
