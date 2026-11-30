/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Confluent.Basic.Tricomi
import DLMF.Confluent.KummerProperties
import DLMF.Hypergeometric.Basic.RealPochhammer
import DLMF.Confluent.Basic.KummerContiguous
import DLMF.Confluent.Basic.KummerProperties
import DLMF.Hypergeometric.Basic.GaussSeries
import DLMFMathlib.Analysis.Analytic.OfScalarsDeriv

/-!
# Counts of positive real zeros of Kummer's function

The sets of positive real zeros of `M` and `U`, the signed zero patterns used to count them,
and the zero counts in the sign-definite cases (DLMF §13.9(i)).

## Main definitions

* `kummerMPosZeros`, `kummerUPosZeros`: the positive real zeros of `M(a,b,·)` and `U(a,b,·)`.
* `HasSignedZeroPattern`: sign-pattern data for counting positive zeros.

## Main results

* `kummerM_posZeros_nonneg`: no positive zeros for `a, b ≥ 0` (DLMF 13.9.2).
* `kummerM_posZeros_zero`: no positive zeros for `a = 0`.
* `KummerZeros.signedZeroPattern_encard`: under a signed zero pattern, the positive zeros are
  exactly the pattern points.
* `KummerZeros.hasSignedZeroPattern_succ`: the inductive step of the zero count.
-/

public section

open Complex Filter Set

open scoped Real Topology

open DLMF.Hypergeometric

noncomputable section

namespace DLMF.Confluent

/-- Positive real zeros of `M(a,b,·)`. -/
@[expose]
def kummerMPosZeros (a b : ℝ) : Set ℝ :=
  {x | 0 < x ∧ kummerM a b x = 0}

/-- Positive real zeros of `U(a,b,·)`. -/
@[expose]
def kummerUPosZeros (a b : ℝ) : Set ℝ :=
  {x | 0 < x ∧ kummerU a b x = 0}

/-- The boundary case omitted by the positive-zero formulas: `M(0,b,x) = 1`. -/
theorem kummerM_posZeros_zero (b : ℝ) : (kummerMPosZeros 0 b).encard = 0 := by
  simp [kummerMPosZeros, kummerM_of_zero_param]

/-- Kummer's series has positive real part for nonnegative real numerator and
positive real argument, including its totalized denominator value at zero. -/
theorem kummerM_re_pos_of_nonneg {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 < x) : 0 < (kummerM a b x).re := by
  rcases eq_or_lt_of_le hb with rfl | hb
  · have h : kummerM (a : ℂ) 0 x = 1 := by
      unfold kummerM
      rw [tsum_eq_single 0]
      · simp [pochhammer_zero]
      · intro n hn
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        simp only [Nat.succ_eq_add_one, pochhammer_zero_succ, zero_mul, div_zero]
    simp [h]
  · exact zero_lt_one.trans_le (one_le_re_kummerM_of_nonneg ha hb hx.le)

/-- `M(a,b,·)` has no positive zeros when `a ≥ 0` and `b ≥ 0` (DLMF 13.9.2). -/
@[dlmf 13.9.E2]
theorem kummerM_posZeros_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (kummerMPosZeros a b).encard = 0 := by
  rw [Set.encard_eq_zero]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hzero⟩
  have hp := kummerM_re_pos_of_nonneg ha hb hx
  rw [hzero] at hp
  simp at hp

/-- For real parameters with `b ∉ -ℕ`, Kummer's series at a real point is real: it is the
complexification of the real power series. -/
theorem kummerM_ofReal_hasSum {a b : ℝ} (hb : ∀ k : ℕ, (b : ℂ) ≠ -k) (x : ℝ) :
    HasSum (fun n => (ascPochhammer ℝ n).eval a /
        ((ascPochhammer ℝ n).eval b * n.factorial) * x ^ n) (kummerM a b x).re ∧
      kummerM a b x = ((kummerM a b x).re : ℂ) := by
  let t : ℕ → ℝ := fun n => (ascPochhammer ℝ n).eval a /
    ((ascPochhammer ℝ n).eval b * n.factorial) * x ^ n
  have hs := (hasFPowerSeriesOnBall_kummerM (a := (a : ℂ)) hb).hasSum_mul_pow
    (z := (x : ℂ)) (by simp)
  have ht : ∀ n : ℕ, kummerMCoeff (a : ℂ) b n * (x : ℂ) ^ n = (t n : ℂ) := by
    intro n
    simp [t, kummerMCoeff, pochhammer_ofReal]
  simp only [ht] at hs
  have hr : HasSum t (kummerM a b x).re := by
    simpa using Complex.hasSum_re hs
  refine ⟨hr, ?_⟩
  exact hs.unique (Complex.hasSum_ofReal.mpr hr)

/-! ### Counting positive real zeros (DLMF 13.9.1, 13.9.4–13.9.6)

The counts are proved by induction along `(a,b) ↦ (a+1,b+1)` using `M' = (a/b) M(a+1,b+1,·)`
and Kummer's equation, which at a zero `x` of `M(a+1,b+1,·)` gives
`M(a,b,x) = (x/b) M'(a+1,b+1,x)`. The invariant `HasSignedZeroPattern` records the zeros together
with the sign pattern between them and the eventual growth. -/

/-- Sign-pattern data for counting positive zeros: `f` has exactly `m` positive zeros
`y 1 < ⋯ < y m`, at which `(-1)^j f'` is positive, with `(-1)^j f > 0` between consecutive zeros,
`(-1)^m f > 0` beyond the last one, and eventually `(-1)^m f ≥ 1`. -/
@[expose]
def HasSignedZeroPattern (f f' : ℝ → ℝ) (m : ℕ) : Prop :=
  ∃ y : ℕ → ℝ, y 0 = 0 ∧ (∀ j < m, y j < y (j + 1)) ∧
    (∀ j, 1 ≤ j → j ≤ m → f (y j) = 0 ∧ 0 < (-1) ^ j * f' (y j)) ∧
    (∀ j < m, ∀ x ∈ Ioo (y j) (y (j + 1)), 0 < (-1) ^ j * f x) ∧
    (∀ x, y m < x → 0 < (-1) ^ m * f x) ∧
    (∃ X, ∀ x, X ≤ x → 1 ≤ (-1) ^ m * f x)

/-- The base case: a function bounded below by `1` on `[0, ∞)` has no positive zeros. -/
theorem KummerZeros.signedZeroPattern_zero {f f' : ℝ → ℝ} (h1 : ∀ x, 0 ≤ x → 1 ≤ f x) :
    HasSignedZeroPattern f f' 0 := by
  refine ⟨fun j => j, by simp, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj1 hj => by omega, fun j hj => absurd hj (Nat.not_lt_zero _), fun x hx => ?_,
    ⟨0, fun x hx => by simpa using h1 x hx⟩⟩
  have := h1 x (by simp at hx; linarith)
  simp only [pow_zero, one_mul]; linarith

/-- Under `HasSignedZeroPattern`, the positive zeros are exactly `y 1, …, y m`. -/
theorem KummerZeros.signedZeroPattern_encard {f f' : ℝ → ℝ} {m : ℕ}
    (hQ : HasSignedZeroPattern f f' m) :
    {x : ℝ | 0 < x ∧ f x = 0}.encard = m := by
  obtain ⟨y, hy0, hymono, hyz, hysign, hylast, -⟩ := hQ
  have hmono : StrictMonoOn y (Iic m) := strictMonoOn_Iic_of_lt_succ fun j hj => hymono j hj
  have hset : {x : ℝ | 0 < x ∧ f x = 0} = y '' Icc 1 m := by
    ext x
    constructor
    · rintro ⟨hx, hfx⟩
      have hxm : x ≤ y m := by
        by_contra h
        push Not at h
        have := hylast x h
        rw [hfx, mul_zero] at this
        exact lt_irrefl _ this
      have hex : ∃ j, x ≤ y j := ⟨m, hxm⟩
      classical
      let j := Nat.find hex
      have hj : x ≤ y j := Nat.find_spec hex
      have hjm : j ≤ m := Nat.find_min' hex hxm
      have hj1 : 1 ≤ j := by
        by_contra h
        have : j = 0 := by omega
        rw [this, hy0] at hj
        linarith
      have hprev : y (j - 1) < x := by
        have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        exact this
      rcases hj.lt_or_eq with hlt | heq
      · have := hysign (j - 1) (by omega) x ⟨hprev, by rwa [show j - 1 + 1 = j by omega]⟩
        rw [hfx, mul_zero] at this
        exact absurd this (lt_irrefl _)
      · exact ⟨j, ⟨hj1, hjm⟩, heq.symm⟩
    · rintro ⟨j, ⟨hj1, hjm⟩, rfl⟩
      refine ⟨?_, (hyz j hj1 hjm).1⟩
      have := hmono (show 0 ∈ Iic m from Nat.zero_le m) (show j ∈ Iic m from hjm)
        (by omega)
      rwa [hy0] at this
  rw [hset, (hmono.mono Icc_subset_Iic_self).injOn.encard_image]
  have : (Icc 1 m : Set ℕ) = ((Finset.Icc 1 m : Finset ℕ) : Set ℕ) := by simp
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  simp

/-- A strictly increasing continuous function on an order-connected set, negative at its least
point and positive somewhere, has exactly one zero there, with the expected signs. -/
theorem KummerZeros.unique_zero {h : ℝ → ℝ} {S : Set ℝ} {p : ℝ} (hS : S.OrdConnected) (hp : p ∈ S)
    (hc : ContinuousOn h S) (hm : StrictMonoOn h S) (hhp : h p < 0)
    (ht : ∃ t ∈ S, 0 < h t) :
    ∃ z ∈ S, p < z ∧ h z = 0 ∧ (∀ x ∈ S, x < z → h x < 0) ∧ (∀ x ∈ S, z < x → 0 < h x) := by
  obtain ⟨t, htS, ht0⟩ := ht
  have hpt : p ≤ t := by
    by_contra hlt
    push Not at hlt
    have := hm htS hp hlt
    linarith
  have hsub : Icc p t ⊆ S := hS.out hp htS
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hpt (hc.mono hsub) ⟨hhp, ht0⟩
  have hzS : z ∈ S := hsub (Ioo_subset_Icc_self hz)
  refine ⟨z, hzS, hz.1, hz0, fun x hx hxz => ?_, fun x hx hzx => ?_⟩
  · rw [← hz0]; exact hm hx hzS hxz
  · rw [← hz0]; exact hm hzS hx hzx

/-- The inductive step of the zero count: if `f' = (a/b) g` with `a < 0 < b`, `f 0 = 1`, and at
the positive zeros of `g` the value `f = (x/b) g'` (from the differential equation), then the
sign-pattern data for `g` with `k` zeros yields the data for `f` with `k + 1` zeros. -/
theorem KummerZeros.hasSignedZeroPattern_succ {f g g' : ℝ → ℝ} {a b : ℝ} {k : ℕ} (hab : a / b < 0)
    (hb : k = 0 ∨ 0 < b)
    (hf0 : f 0 = 1) (hfd : ∀ x, HasDerivAt f (a / b * g x) x)
    (hode : ∀ x, 0 < x → g x = 0 → f x = x / b * g' x)
    (hQ : HasSignedZeroPattern g g' k) : HasSignedZeroPattern f (fun x => a / b * g x) (k + 1) := by
  obtain ⟨y, hy0, hymono, hyz, hysign, hylast, X, hX⟩ := hQ
  set c : ℝ := -(a / b) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact neg_pos.mpr hab
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hdh (j : ℕ) (x : ℝ) :
      HasDerivAt (fun x => (-1 : ℝ) ^ (j + 1) * f x) (c * ((-1) ^ j * g x)) x := by
    have := (hfd x).const_mul ((-1 : ℝ) ^ (j + 1))
    convert this using 1
    rw [hcdef, pow_succ]; ring
  have hmonoy : StrictMonoOn y (Iic k) := strictMonoOn_Iic_of_lt_succ fun j hj => hymono j hj
  have hypos : ∀ j, 1 ≤ j → j ≤ k → 0 < y j := by
    intro j hj1 hjk
    have := hmonoy (show 0 ∈ Iic k from Nat.zero_le k) (show j ∈ Iic k from hjk) (by omega)
    rwa [hy0] at this
  have hfy : ∀ j ≤ k, 0 < (-1) ^ j * f (y j) := by
    intro j hjk
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hy0, hf0]
    · obtain ⟨hz, hd⟩ := hyz j hj hjk
      have hb0 : 0 < b := hb.resolve_left (by omega)
      rw [hode (y j) (hypos j hj hjk) hz]
      have := hypos j hj hjk
      have : (-1 : ℝ) ^ j * (y j / b * g' (y j)) = y j / b * ((-1) ^ j * g' (y j)) := by ring
      rw [this]
      positivity
  have hneg_at (j : ℕ) (hjk : j ≤ k) : (-1 : ℝ) ^ (j + 1) * f (y j) < 0 := by
    have := hfy j hjk
    rw [pow_succ]; linarith
  -- growth beyond the last zero of `g`
  set X1 : ℝ := max X (y k) with hX1
  set hk : ℝ → ℝ := fun x => (-1 : ℝ) ^ (k + 1) * f x with hhk
  have hgrow : ∀ x, X1 + |hk X1| / c + 1 / c ≤ x → 1 ≤ hk x := by
    intro x hx
    have hD := (convex_Ici X1).mul_sub_le_image_sub_of_le_deriv (f := hk)
      (continuous_const.mul hfc).continuousOn
      (fun x _ => (hdh k x).differentiableAt.differentiableWithinAt) (C := c)
      (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hdh k x).deriv]
        have := hX x (le_trans (le_max_left _ _) hx.le)
        nlinarith)
    have hX1x : X1 ≤ x := by
      have : 0 ≤ |hk X1| / c + 1 / c := by positivity
      linarith
    have := hD X1 (mem_Ici.mpr le_rfl) x hX1x hX1x
    have h2 : c * (|hk X1| / c + 1 / c) ≤ c * (x - X1) := by
      gcongr; linarith
    have h3 : c * (|hk X1| / c + 1 / c) = |hk X1| + 1 := by field_simp
    have h4 := neg_abs_le (hk X1)
    linarith
  have hall : ∀ j, ∃ w, j ≤ k → (y j < w ∧ (j < k → w < y (j + 1)) ∧ f w = 0 ∧
      0 < (-1) ^ j * g w ∧
      (∀ x, y j ≤ x → x < w → (-1) ^ (j + 1) * f x < 0) ∧
      (∀ x, w < x → (j < k → x ≤ y (j + 1)) → 0 < (-1) ^ (j + 1) * f x)) := by
    intro j
    by_cases hjk : j ≤ k
    swap
    · exact ⟨0, fun h => absurd h hjk⟩
    have hne : (-1 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases hjk.lt_or_eq with hlt | heq
    · -- an interior interval `[y j, y (j+1)]`
      have hm : StrictMonoOn (fun x => (-1 : ℝ) ^ (j + 1) * f x) (Icc (y j) (y (j + 1))) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdh j x).deriv]
          exact mul_pos hc (hysign j hlt x hx)
      obtain ⟨z, hzS, hyz', hz0, hlo, hhi⟩ := KummerZeros.unique_zero (S := Icc (y j) (y (j + 1)))
        ordConnected_Icc (left_mem_Icc.mpr (hymono j hlt).le) (by fun_prop) hm
        (hneg_at j hjk) ⟨y (j + 1), right_mem_Icc.mpr (hymono j hlt).le, hfy (j + 1) hlt⟩
      have hfz : f z = 0 := (mul_eq_zero.mp hz0).resolve_left hne
      have hzlt : z < y (j + 1) := by
        rcases hzS.2.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hfy (j + 1) hlt
          rw [← h, hfz, mul_zero] at this
          exact lt_irrefl _ this
      refine ⟨z, fun _ => ⟨hyz', fun _ => hzlt, hfz, hysign j hlt z ⟨hyz', hzlt⟩,
        fun x hx1 hx2 => hlo x ⟨hx1, hx2.le.trans hzS.2⟩ hx2,
        fun x hx1 hx2 => hhi x ⟨hyz'.le.trans hx1.le, hx2 hlt⟩ hx1⟩⟩
    · -- the last interval `[y k, ∞)`
      subst heq
      have hm : StrictMonoOn (fun x => (-1 : ℝ) ^ (j + 1) * f x) (Ici (y j)) :=
        strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) fun x hx => by
          rw [interior_Ici] at hx
          rw [(hdh j x).deriv]
          exact mul_pos hc (hylast x hx)
      set T : ℝ := X1 + |hk X1| / c + 1 / c with hT
      have hTy : y j ≤ T := by
        have : 0 ≤ |hk X1| / c + 1 / c := by positivity
        have : y j ≤ X1 := le_max_right _ _
        linarith
      obtain ⟨z, hzS, hyz', hz0, hlo, hhi⟩ := KummerZeros.unique_zero (S := Ici (y j))
        ordConnected_Ici (mem_Ici.mpr le_rfl) (by fun_prop) hm (hneg_at j le_rfl)
        ⟨T, hTy, by have := hgrow T le_rfl; simp only [hhk] at this; linarith⟩
      have hfz : f z = 0 := (mul_eq_zero.mp hz0).resolve_left hne
      refine ⟨z, fun _ => ⟨hyz', fun h => absurd h (lt_irrefl _), hfz, hylast z hyz',
        fun x hx1 hx2 => hlo x hx1 hx2, fun x hx1 _ => hhi x (hyz'.le.trans hx1.le) hx1⟩⟩
  choose w hw using hall
  refine ⟨fun j => if j = 0 then 0 else w (j - 1), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [hy0] using (hw 0 (Nat.zero_le k)).1
    · simp only [hj0.ne', ↓reduceIte]
      have h1 := (hw (j - 1) (by omega)).2.1 (by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h1.trans (hw j (by omega)).1
  · intro j hj1 hjk
    simp only [show j ≠ 0 by omega, ↓reduceIte]
    obtain ⟨-, -, hfz, hgs, -, -⟩ := hw (j - 1) (by omega)
    refine ⟨hfz, ?_⟩
    have : (-1 : ℝ) ^ j * (a / b * g (w (j - 1))) = c * ((-1) ^ (j - 1) * g (w (j - 1))) := by
      rw [hcdef, show j = j - 1 + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    rw [this]
    exact mul_pos hc hgs
  · intro j hj t ht
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ht
    by_cases hty : y j ≤ t
    · have := (hw j (by omega)).2.2.2.2.1 t hty ht.2
      rw [pow_succ] at this; linarith
    · push Not at hty
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp only [↓reduceIte] at ht
        rw [hy0] at hty
        linarith [ht.1]
      simp only [hj0, ↓reduceIte] at ht
      have := (hw (j - 1) (by omega)).2.2.2.2.2 t ht.1
        (fun _ => by rw [show j - 1 + 1 = j by omega]; exact hty.le)
      rwa [show j - 1 + 1 = j by omega] at this
  · intro t ht
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ht
    exact (hw k le_rfl).2.2.2.2.2 t ht (fun h => absurd h (lt_irrefl _))
  · exact ⟨_, fun x hx => hgrow x hx⟩

/-- Linear growth: if `h' ≥ c > 0` beyond `X`, then eventually `h ≥ 1`. -/
theorem KummerZeros.growth {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) {c X : ℝ} (hc : 0 < c)
    (hX : ∀ x, X ≤ x → c ≤ h' x) : ∃ T, ∀ x, T ≤ x → 1 ≤ h x := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine ⟨X + |h X| / c + 1 / c, fun x hx => ?_⟩
  have hD := (convex_Ici X).mul_sub_le_image_sub_of_le_deriv (f := h) hcont.continuousOn
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (C := c)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact hX x hx.le)
  have hXx : X ≤ x := by
    have : 0 ≤ |h X| / c + 1 / c := by positivity
    linarith
  have := hD X (mem_Ici.mpr le_rfl) x hXx hXx
  have h2 : c * (|h X| / c + 1 / c) ≤ c * (x - X) := by
    gcongr; linarith
  have h3 : c * (|h X| / c + 1 / c) = |h X| + 1 := by field_simp
  have h4 := neg_abs_le (h X)
  linarith

/-- The step `k = 1 ↦ 0` for `a / b < 0` and `b < 0`: the critical point of `f` is a positive
minimum. -/
theorem KummerZeros.step_down {f g g' : ℝ → ℝ} {a b : ℝ} (hab : a / b < 0) (hb : b < 0)
    (hfd : ∀ x, HasDerivAt f (a / b * g x) x)
    (hode : ∀ x, 0 < x → g x = 0 → f x = x / b * g' x)
    (hQ : HasSignedZeroPattern g g' 1) : HasSignedZeroPattern f (fun x => a / b * g x) 0 := by
  obtain ⟨y, hy0, hymono, hyz, hysign, hylast, X, hX⟩ := hQ
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hy1 : 0 < y 1 := by have := hymono 0 (by norm_num); rwa [hy0] at this
  obtain ⟨hg1, hg1'⟩ := hyz 1 le_rfl le_rfl
  have hfy1 : 0 < f (y 1) := by
    rw [hode (y 1) hy1 hg1]
    have : y 1 / b < 0 := div_neg_of_pos_of_neg hy1 hb
    simp only [pow_one, neg_one_mul] at hg1'
    nlinarith
  have hanti : StrictAntiOn f (Icc 0 (y 1)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [(hfd x).deriv]
      have := hysign 0 (by norm_num) x (by rwa [hy0])
      simp only [pow_zero, one_mul] at this
      exact mul_neg_of_neg_of_pos hab this
  have hmono : StrictMonoOn f (Ici (y 1)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hfc.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      rw [(hfd x).deriv]
      have := hylast x hx
      simp only [pow_one, neg_one_mul] at this
      nlinarith
  refine ⟨fun j => j, by simp, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun j hj1 hj => by omega, fun j hj => absurd hj (Nat.not_lt_zero _), fun x hx => ?_, ?_⟩
  · simp only [pow_zero, one_mul]
    simp only [CharP.cast_eq_zero] at hx
    rcases le_or_gt x (y 1) with h | h
    · rcases h.lt_or_eq with h | h
      · exact hfy1.trans (hanti ⟨hx.le, h.le⟩ ⟨hy1.le, le_rfl⟩ h)
      · rw [h]; exact hfy1
    · exact hfy1.trans (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h)
  · obtain ⟨T, hT⟩ := KummerZeros.growth hfd (c := -(a / b)) (X := X) (by linarith) fun x hx => by
      have := hX x hx
      simp only [pow_one, neg_one_mul] at this
      nlinarith
    exact ⟨T, fun x hx => by simpa using hT x hx⟩

/-- The step `k ↦ k` for `a / b > 0` and `b < 0`. -/
theorem KummerZeros.hasSignedZeroPattern_of_pos_div {f g g' : ℝ → ℝ} {a b : ℝ} {k : ℕ} (hab : 0 < a
    / b) (hb : b < 0)
    (hf0 : f 0 = 1) (hfd : ∀ x, HasDerivAt f (a / b * g x) x)
    (hode : ∀ x, 0 < x → g x = 0 → f x = x / b * g' x)
    (hQ : HasSignedZeroPattern g g' k) : HasSignedZeroPattern f (fun x => a / b * g x) k := by
  obtain ⟨y, hy0, hymono, hyz, hysign, hylast, X, hX⟩ := hQ
  set c : ℝ := a / b with hcdef
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hfd x).continuousAt
  have hdh (j : ℕ) (x : ℝ) :
      HasDerivAt (fun x => (-1 : ℝ) ^ j * f x) (c * ((-1) ^ j * g x)) x := by
    have := (hfd x).const_mul ((-1 : ℝ) ^ j)
    convert this using 1
    ring
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- no zeros: `f` increases from `1`
    have hmono : StrictMonoOn f (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici _) hfc.continuousOn fun x hx => by
        rw [interior_Ici] at hx
        rw [(hfd x).deriv]
        have := hylast x (by rwa [hy0])
        simp only [pow_zero, one_mul] at this
        exact mul_pos hab this
    refine KummerZeros.signedZeroPattern_zero fun x hx => ?_
    rcases hx.lt_or_eq with h | h
    · rw [← hf0]; exact (hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) h).le
    · rw [← h, hf0]
  have hmonoy : StrictMonoOn y (Iic k) := strictMonoOn_Iic_of_lt_succ fun j hj => hymono j hj
  have hypos : ∀ j, 1 ≤ j → j ≤ k → 0 < y j := by
    intro j hj1 hjk
    have := hmonoy (show 0 ∈ Iic k from Nat.zero_le k) (show j ∈ Iic k from hjk) (by omega)
    rwa [hy0] at this
  have hfy : ∀ j, 1 ≤ j → j ≤ k → (-1) ^ j * f (y j) < 0 := by
    intro j hj hjk
    obtain ⟨hz, hd⟩ := hyz j hj hjk
    rw [hode (y j) (hypos j hj hjk) hz]
    have : y j / b < 0 := div_neg_of_pos_of_neg (hypos j hj hjk) hb
    have : (-1 : ℝ) ^ j * (y j / b * g' (y j)) = y j / b * ((-1) ^ j * g' (y j)) := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos (by assumption) hd
  -- on `[0, y 1]` the function increases from `1`
  have h0mono : StrictMonoOn f (Icc 0 (y 1)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      rw [(hfd x).deriv]
      have := hysign 0 hk x (by rwa [hy0])
      simp only [pow_zero, one_mul] at this
      exact mul_pos hab this
  have hfirst : ∀ x, 0 ≤ x → x ≤ y 1 → 0 < f x := by
    intro x hx0 hx1
    rcases hx0.lt_or_eq with h | h
    · have := h0mono ⟨le_rfl, (hypos 1 le_rfl hk).le⟩ ⟨hx0, hx1⟩ h
      rw [hf0] at this; linarith
    · rw [← h, hf0]; norm_num
  have hall : ∀ j, ∃ w, 1 ≤ j → j ≤ k → (y j < w ∧ (j < k → w < y (j + 1)) ∧ f w = 0 ∧
      0 < (-1) ^ j * g w ∧
      (∀ x, y j ≤ x → x < w → (-1) ^ j * f x < 0) ∧
      (∀ x, w < x → (j < k → x ≤ y (j + 1)) → 0 < (-1) ^ j * f x)) := by
    intro j
    by_cases hjk : 1 ≤ j ∧ j ≤ k
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hjk⟩
    obtain ⟨hj1, hjk⟩ := hjk
    have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases hjk.lt_or_eq with hlt | heq
    · have hm : StrictMonoOn (fun x => (-1 : ℝ) ^ j * f x) (Icc (y j) (y (j + 1))) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdh j x).deriv]
          exact mul_pos hab (hysign j hlt x hx)
      have hright : 0 < (-1 : ℝ) ^ j * f (y (j + 1)) := by
        have := hfy (j + 1) (by omega) hlt
        rw [pow_succ] at this; linarith
      obtain ⟨z, hzS, hyz', hz0, hlo, hhi⟩ := KummerZeros.unique_zero (S := Icc (y j) (y (j + 1)))
        ordConnected_Icc (left_mem_Icc.mpr (hymono j hlt).le) (by fun_prop) hm
        (hfy j hj1 hjk) ⟨y (j + 1), right_mem_Icc.mpr (hymono j hlt).le, hright⟩
      have hfz : f z = 0 := (mul_eq_zero.mp hz0).resolve_left hne
      have hzlt : z < y (j + 1) := by
        rcases hzS.2.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [← h, hfz, mul_zero] at hright
          exact lt_irrefl _ hright
      exact ⟨z, fun _ _ => ⟨hyz', fun _ => hzlt, hfz, hysign j hlt z ⟨hyz', hzlt⟩,
        fun x hx1 hx2 => hlo x ⟨hx1, hx2.le.trans hzS.2⟩ hx2,
        fun x hx1 hx2 => hhi x ⟨hyz'.le.trans hx1.le, hx2 hlt⟩ hx1⟩⟩
    · subst heq
      have hm : StrictMonoOn (fun x => (-1 : ℝ) ^ j * f x) (Ici (y j)) :=
        strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) fun x hx => by
          rw [interior_Ici] at hx
          rw [(hdh j x).deriv]
          exact mul_pos hab (hylast x hx)
      obtain ⟨T, hT⟩ := KummerZeros.growth (hdh j) (c := c) (X := X) hab fun x hx => by
        have := hX x hx
        nlinarith
      obtain ⟨z, hzS, hyz', hz0, hlo, hhi⟩ := KummerZeros.unique_zero (S := Ici (y j))
        ordConnected_Ici (mem_Ici.mpr le_rfl) (by fun_prop) hm (hfy j hj1 le_rfl)
        ⟨max T (y j), mem_Ici.mpr (le_max_right _ _),
          by have := hT (max T (y j)) (le_max_left _ _); linarith⟩
      have hfz : f z = 0 := (mul_eq_zero.mp hz0).resolve_left hne
      exact ⟨z, fun _ _ => ⟨hyz', fun h => absurd h (lt_irrefl _), hfz, hylast z hyz',
        fun x hx1 hx2 => hlo x hx1 hx2, fun x hx1 _ => hhi x (hyz'.le.trans hx1.le) hx1⟩⟩
  choose w hw using hall
  refine ⟨fun j => if j = 0 then 0 else w j, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [↓reduceIte, zero_add]
      exact (hypos 1 le_rfl hk).trans (hw 1 le_rfl hk).1
    · simp only [hj0.ne', ↓reduceIte]
      exact ((hw j hj0 hj.le).2.1 hj).trans (hw (j + 1) (by omega) hj).1
  · intro j hj1 hjk
    simp only [show j ≠ 0 by omega, ↓reduceIte]
    obtain ⟨-, -, hfz, hgs, -, -⟩ := hw j hj1 hjk
    refine ⟨hfz, ?_⟩
    have : (-1 : ℝ) ^ j * (a / b * g (w j)) = c * ((-1) ^ j * g (w j)) := by
      rw [hcdef]; ring
    rw [this]
    exact mul_pos hab hgs
  · intro j hj t ht
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ht
    by_cases hty : t ≤ y (j + 1)
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [↓reduceIte] at ht
        simpa using hfirst t ht.1.le (by simpa using hty)
      · simp only [hj0.ne', ↓reduceIte] at ht
        exact (hw j hj0 hj.le).2.2.2.2.2 t ht.1 (fun _ => hty)
    · push Not at hty
      have := (hw (j + 1) (by omega) hj).2.2.2.2.1 t hty.le ht.2
      rw [pow_succ] at this; linarith
  · intro t ht
    simp only [hk.ne', ↓reduceIte] at ht
    exact (hw k hk le_rfl).2.2.2.2.2 t ht (fun h => absurd h (lt_irrefl _))
  · exact KummerZeros.growth (hdh k) (c := c) (X := X) hab fun x hx => by
      have := hX x hx
      nlinarith

end DLMF.Confluent
end
end
