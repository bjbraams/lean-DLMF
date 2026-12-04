/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
import DLMF.OrthogonalPolynomials.Wilson
import DLMF.Hypergeometric.Basic.Pochhammer

/-!
# Wilson and continuous Hahn three-term and imaginary-step equations

Andrews, Askey and Roy, *Special Functions*, §§3.8 and 6.10, pp. 155–160,
330–338. Cleared forms retain the identities at removable recurrence singularities.
Finite lower-parameter regularity is imposed only through the degrees occurring.
The imaginary-step operator is bidiagonal in the paired Pochhammer basis.
The hypergeometric coefficients telescope with its lowering term.
-/

public noncomputable section

open Complex DLMF.Hypergeometric Finset

namespace DLMF.OrthogonalPolynomials

/-- The basis of the Wilson and continuous dual Hahn polynomials in the imaginary argument. -/
private def wilsonBasis (a z : ℂ) (k : ℕ) : ℂ :=
  pochhammer (a + I * z) k * pochhammer (a - I * z) k

/-- The form of the Wilson basis used in the polynomial definitions. -/
private lemma wilsonBasis_eq_prod (a z : ℂ) (k : ℕ) :
    wilsonBasis a z k = ∏ j ∈ range k, ((a + ↑j) ^ 2 + z ^ 2) := by
  rw [wilsonBasis, pochhammer_mul_eq_prod]
  refine prod_congr rfl fun j _ => ?_
  linear_combination -(z ^ 2) * I_sq

/-- The forward imaginary difference of one basis element, multiplied by its linear factor. -/
private lemma wilsonBasis_add_I (a x : ℂ) (k : ℕ) :
    (a - I * x) * (wilsonBasis a (x + I) (k + 1) - wilsonBasis a x (k + 1)) =
      (k + 1 : ℂ) * (2 * I * x - 1) * (a - I * x + k) * wilsonBasis a x k := by
  let u := a + I * x
  let v := a - I * x
  have huv : u - v = 2 * I * x := by dsimp [u, v]; ring
  have h1 : a + I * (x + I) = u - 1 := by rw [mul_add, I_mul_I]; dsimp [u]; ring
  have h2 : a - I * (x + I) = v + 1 := by rw [mul_add, I_mul_I]; dsimp [v]; ring
  unfold wilsonBasis
  rw [h1, h2, ← huv]
  change v * (pochhammer (u - 1) (k + 1) * pochhammer (v + 1) (k + 1) -
      pochhammer u (k + 1) * pochhammer v (k + 1)) = _
  rw [pochhammer_succ_left (u - 1), sub_add_cancel,
    pochhammer_succ (v + 1), pochhammer_succ u]
  have h : v * pochhammer (v + 1) k = pochhammer v k * (v + k) := by
    rw [← pochhammer_succ_left, pochhammer_succ]
  calc
    _ = pochhammer u k * (v * pochhammer (v + 1) k) * (u - 1) * (v + 1 + k) -
        v * (pochhammer u k * (u + k) * pochhammer v (k + 1)) := by ring
    _ = _ := by
      rw [h, pochhammer_succ v]
      change _ = (k + 1 : ℂ) * (u - v - 1) * (v + k) *
        (pochhammer u k * pochhammer v k)
      ring

/-- The evenness of the Wilson basis interchanges the two imaginary differences. -/
private lemma wilsonBasis_sub_I (a x : ℂ) (k : ℕ) :
    (a + I * x) * (wilsonBasis a (x - I) (k + 1) - wilsonBasis a x (k + 1)) =
      -(k + 1 : ℂ) * (2 * I * x + 1) * (a + I * x + k) * wilsonBasis a x k := by
  have h := wilsonBasis_add_I a (-x) k
  have he (z : ℂ) (j : ℕ) : wilsonBasis a (-z) j = wilsonBasis a z j := by
    simp [wilsonBasis, sub_neg_eq_add, mul_comm, mul_neg, ← sub_eq_add_neg]
  rw [show -x + I = -(x - I) by ring, he, he, he] at h
  convert h using 1 <;> ring

/-- The cleared Wilson imaginary-step operator is bidiagonal on the product basis. -/
private lemma wilsonBasis_step (a b c d x : ℂ) (j : ℕ) :
    let t := 2 * I * x
    (a - I * x) * (b - I * x) * (c - I * x) * (d - I * x) * (t + 1) *
        (wilsonBasis a (x + I) (j + 1) - wilsonBasis a x (j + 1)) +
      (a + I * x) * (b + I * x) * (c + I * x) * (d + I * x) * (t - 1) *
        (wilsonBasis a (x - I) (j + 1) - wilsonBasis a x (j + 1)) =
      t * (t - 1) * (t + 1) *
        ((j + 1) * (j + a + b + c + d) * wilsonBasis a x (j + 1) -
          (j + 1) * (a + b + j) * (a + c + j) * (a + d + j) * wilsonBasis a x j) := by
  intro t
  have hp : wilsonBasis a x (j + 1) =
      wilsonBasis a x j * ((a + j) ^ 2 - (I * x) ^ 2) := by
    simp only [wilsonBasis, pochhammer_succ]
    ring
  have h1 := wilsonBasis_add_I a x j
  have h2 := wilsonBasis_sub_I a x j
  dsimp only [t]
  rw [hp] at h1 h2 ⊢
  linear_combination
    ((b - I * x) * (c - I * x) * (d - I * x) * (2 * I * x + 1)) * h1 +
      ((b + I * x) * (c + I * x) * (d + I * x) * (2 * I * x - 1)) * h2

/-- The cleared continuous dual Hahn imaginary-step operator on the same product basis. -/
private lemma continuousDualHahnBasis_step (a b c x : ℂ) (j : ℕ) :
    let t := 2 * I * x
    (a - I * x) * (b - I * x) * (c - I * x) * (t + 1) *
        (wilsonBasis a (x + I) (j + 1) - wilsonBasis a x (j + 1)) +
      (a + I * x) * (b + I * x) * (c + I * x) * (t - 1) *
        (wilsonBasis a (x - I) (j + 1) - wilsonBasis a x (j + 1)) =
      t * (t - 1) * (t + 1) *
        ((j + 1) * wilsonBasis a x (j + 1) -
          (j + 1) * (a + b + j) * (a + c + j) * wilsonBasis a x j) := by
  intro t
  have hp : wilsonBasis a x (j + 1) =
      wilsonBasis a x j * ((a + j) ^ 2 - (I * x) ^ 2) := by
    simp only [wilsonBasis, pochhammer_succ]
    ring
  have h1 := wilsonBasis_add_I a x j
  have h2 := wilsonBasis_sub_I a x j
  dsimp only [t]
  rw [hp] at h1 h2 ⊢
  linear_combination
    ((b - I * x) * (c - I * x) * (2 * I * x + 1)) * h1 +
    ((b + I * x) * (c + I * x) * (2 * I * x - 1)) * h2

/-- A coefficient recurrence cancels the lowered basis terms in the imaginary-step equations. -/
private lemma wilsonBasis_sum_step (a x : ℂ) (n : ℕ) {forward backward scale : ℂ}
    {coeff eigen lower : ℕ → ℂ}
    (hzero : eigen 0 = 0)
    (hstep : ∀ j : ℕ,
      forward * (wilsonBasis a (x + I) (j + 1) - wilsonBasis a x (j + 1)) +
        backward * (wilsonBasis a (x - I) (j + 1) - wilsonBasis a x (j + 1)) =
      scale * (eigen (j + 1) * wilsonBasis a x (j + 1) - lower j * wilsonBasis a x j))
    (hcoeff : ∀ j < n, coeff (j + 1) * lower j = coeff j * (eigen j - eigen n)) :
    let f := fun z => ∑ j ∈ range (n + 1), coeff j * wilsonBasis a z j
    scale * eigen n * f x =
      forward * (f (x + I) - f x) + backward * (f (x - I) - f x) := by
  let L := fun f : ℂ → ℂ => forward * (f (x + I) - f x) + backward * (f (x - I) - f x)
  let F := fun j => coeff j * (eigen j - eigen n) * wilsonBasis a x j
  let S := fun j => coeff j * (L (fun z => wilsonBasis a z j) -
    scale * eigen n * wilsonBasis a x j)
  have he (j : ℕ) (hj : j < n) : S (j + 1) = scale * F (j + 1) - scale * F j := by
    simp only [S, L, F, hstep]
    linear_combination -(scale * wilsonBasis a x j) * hcoeff j hj
  have h0 : S 0 = scale * F 0 := by
    simp only [S, L, F, wilsonBasis, pochhammer_zero, mul_one, sub_self, mul_zero,
      add_zero, zero_sub, hzero]
    ring
  have hsum : ∑ j ∈ range (n + 1), S j = 0 := by
    rw [sum_range_succ']
    calc
      _ = (∑ j ∈ range n, (scale * F (j + 1) - scale * F j)) + S 0 := by
        congr 1
        exact sum_congr rfl fun j hj => he j (mem_range.mp hj)
      _ = 0 := by
        rw [sum_range_sub (fun j => scale * F j), h0]
        simp only [F, sub_self, mul_zero, zero_mul, zero_sub, neg_add_cancel]
  dsimp only [S, L] at hsum
  simp only [mul_add, mul_sub, sum_sub_distrib, sum_add_distrib] at hsum
  intro f
  change _ = L f
  dsimp only [L, f]
  simp only [mul_sub]
  have hdistribute (b : ℂ) (z : ℂ) :
      ∑ j ∈ range (n + 1), coeff j * (b * wilsonBasis a z j) =
        b * ∑ j ∈ range (n + 1), coeff j * wilsonBasis a z j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [hdistribute] at hsum
  linear_combination -hsum

/-- The Wilson imaginary-step eigen-equation, cleared at `x = 0, ±i/2`.
Andrews–Askey–Roy, *Special Functions*, §6.10, pp. 330–338. These exceptional arguments require no
arbitrary square root. -/
theorem wilson_imaginary_step_equation (a b c d : ℂ) (n : ℕ)
    (hregular : ∀ k ≤ n,
      pochhammer (a + b) k ≠ 0 ∧ pochhammer (a + c) k ≠ 0 ∧ pochhammer (a + d) k ≠ 0)
    (x : ℂ) :
    let y := fun z : ℂ => wilson a b c d n (z ^ 2)
    let t := 2 * Complex.I * x
    n * (n + a + b + c + d - 1) * y x * t * (t - 1) * (t + 1) =
      (a - Complex.I * x) * (b - Complex.I * x) *
          (c - Complex.I * x) * (d - Complex.I * x) * (t + 1) *
          (y (x + Complex.I) - y x) +
        (a + Complex.I * x) * (b + Complex.I * x) *
          (c + Complex.I * x) * (d + Complex.I * x) * (t - 1) *
          (y (x - Complex.I) - y x) := by
  dsimp only
  let A := a + b + c + d
  let s := (n : ℂ) + A - 1
  let cf (j : ℕ) :=
    pochhammer (-(n : ℂ)) j * pochhammer s j /
      (pochhammer (a + b) j * pochhammer (a + c) j * pochhammer (a + d) j * j.factorial)
  let f (z : ℂ) := ∑ j ∈ range (n + 1), cf j * wilsonBasis a z j
  let pref := pochhammer (a + b) n * pochhammer (a + c) n * pochhammer (a + d) n
  let t := 2 * I * x
  have hstep := wilsonBasis_sum_step a x n
    (forward := (a - I * x) * (b - I * x) * (c - I * x) * (d - I * x) * (t + 1))
    (backward := (a + I * x) * (b + I * x) * (c + I * x) * (d + I * x) * (t - 1))
    (scale := t * (t - 1) * (t + 1)) (coeff := cf)
    (eigen := fun j => j * (j + A - 1))
    (lower := fun j => (j + 1) * (a + b + j) * (a + c + j) * (a + d + j))
    (by simp) (fun j => by
      have hA : (j : ℂ) + 1 + A - 1 = j + a + b + c + d := by dsimp [A]; ring
      simpa only [t, Nat.cast_add, Nat.cast_one, hA] using wilsonBasis_step a b c d x j)
  have hc : ∀ j < n, cf (j + 1) * ((j + 1) * (a + b + j) * (a + c + j) * (a + d + j)) =
      cf j * (j * (j + A - 1) - n * (n + A - 1)) := by
    intro j hj
    obtain ⟨hb, hc, hd⟩ := hregular j (Nat.le_of_lt hj)
    obtain ⟨hb', hc', hd'⟩ := hregular (j + 1) (Nat.succ_le_of_lt hj)
    simp only [pochhammer_succ, mul_ne_zero_iff] at hb' hc' hd'
    have hfact : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj0 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    simp only [cf, pochhammer_succ, Nat.factorial_succ]
    push_cast
    field_simp [hb, hc, hd, hb'.2, hc'.2, hd'.2, hfact, hj0]
    dsimp only [s]
    ring
  have h := hstep hc
  change _ * f x = _ at h
  have hf (z : ℂ) : wilson a b c d n (z ^ 2) = pref * f z := by
    rw [wilson_def]
    refine congrArg (fun w : ℂ => pref * w) ?_
    refine sum_congr rfl fun j _ => ?_
    rw [← wilsonBasis_eq_prod]
    have hs : s = (n : ℂ) + a + b + c + d - 1 := by dsimp [s, A]; ring
    simp only [cf, hs, div_mul_eq_mul_div]
  simp only [hf]
  dsimp only [t, A] at h
  linear_combination pref * h

/-- The continuous dual Hahn imaginary-step eigen-equation, with its rational
coefficient poles cleared. Andrews–Askey–Roy, *Special Functions*, §6.10,
pp. 330–338. -/
theorem continuousDualHahn_imaginary_step_equation (a b c : ℂ) (n : ℕ)
    (hregular : ∀ k ≤ n, pochhammer (a + b) k ≠ 0 ∧ pochhammer (a + c) k ≠ 0) (x : ℂ) :
    let y := fun z : ℂ => continuousDualHahn a b c n (z ^ 2)
    let t := 2 * Complex.I * x
    n * y x * t * (t - 1) * (t + 1) =
      (a - Complex.I * x) * (b - Complex.I * x) * (c - Complex.I * x) * (t + 1) *
          (y (x + Complex.I) - y x) +
        (a + Complex.I * x) * (b + Complex.I * x) * (c + Complex.I * x) * (t - 1) *
          (y (x - Complex.I) - y x) := by
  dsimp only
  let cf (j : ℕ) :=
    pochhammer (-(n : ℂ)) j /
      (pochhammer (a + b) j * pochhammer (a + c) j * j.factorial)
  let f (z : ℂ) := ∑ j ∈ range (n + 1), cf j * wilsonBasis a z j
  let pref := pochhammer (a + b) n * pochhammer (a + c) n
  let t := 2 * I * x
  have hstep := wilsonBasis_sum_step a x n
    (forward := (a - I * x) * (b - I * x) * (c - I * x) * (t + 1))
    (backward := (a + I * x) * (b + I * x) * (c + I * x) * (t - 1))
    (scale := t * (t - 1) * (t + 1)) (coeff := cf)
    (eigen := fun j => j) (lower := fun j => (j + 1) * (a + b + j) * (a + c + j))
    Nat.cast_zero (fun j => by
      simpa only [Nat.cast_add, Nat.cast_one] using continuousDualHahnBasis_step a b c x j)
  have hc : ∀ j < n, cf (j + 1) * ((j + 1) * (a + b + j) * (a + c + j)) =
      cf j * (j - n) := by
    intro j hj
    obtain ⟨hb, hc⟩ := hregular j (Nat.le_of_lt hj)
    obtain ⟨hb', hc'⟩ := hregular (j + 1) (Nat.succ_le_of_lt hj)
    simp only [pochhammer_succ, mul_ne_zero_iff] at hb' hc'
    have hfact : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hj0 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    simp only [cf, pochhammer_succ, Nat.factorial_succ]
    push_cast
    field_simp [hb, hc, hb'.2, hc'.2, hfact, hj0]
    ring
  have h := hstep hc
  change _ * f x = _ at h
  have hf (z : ℂ) : continuousDualHahn a b c n (z ^ 2) = pref * f z := by
    rw [continuousDualHahn_def]
    refine congrArg (fun w : ℂ => pref * w) ?_
    refine sum_congr rfl fun j _ => ?_
    rw [← wilsonBasis_eq_prod]
    simp only [cf, div_mul_eq_mul_div]
  simp only [hf]
  dsimp only [t] at h
  linear_combination pref * h

/-- A coefficient recurrence in a Pochhammer basis gives the three-term recurrence. The finite
series are extended by zeros to compare the coefficients at all three degrees. -/
private lemma threeTerm_of_basis_coeff (n : ℕ) (B r : ℕ → ℂ) (cf : ℕ → ℕ → ℂ)
    (Q scale forward backward : ℂ)
    (hB : ∀ j, Q * B j = B (j + 1) - r j * B j)
    (hr : r 0 = 0)
    (hzero : ∀ m k, m < k → cf m k = 0)
    (hconst : ∀ m, cf m 0 = 1)
    (hcoeff : ∀ j ≤ n + 1,
      scale * (cf (n + 1) j - r (j + 1) * cf (n + 1) (j + 1)) =
        forward * (cf (n + 2) (j + 1) - cf (n + 1) (j + 1)) +
        backward * (cf n (j + 1) - cf (n + 1) (j + 1))) :
    let R := fun m => ∑ j ∈ range (m + 1), cf m j * B j
    scale * Q * R (n + 1) =
      forward * (R (n + 2) - R (n + 1)) + backward * (R n - R (n + 1)) := by
  intro R
  let T (m : ℕ) := ∑ j ∈ range (n + 3), cf m j * B j
  have hmid : R (n + 1) = T (n + 1) := by
    dsimp only [R, T]
    rw [sum_range_succ _ (n + 2)]
    simp [hzero _ _ (by omega : n + 1 < n + 2)]
  have hlow : R n = T n := by
    dsimp only [R, T]
    rw [sum_range_succ _ (n + 2), sum_range_succ _ (n + 1)]
    simp [hzero _ _ (by omega : n < n + 1), hzero _ _ (by omega : n < n + 2)]
  have hhi : R (n + 2) = T (n + 2) := rfl
  have hL : scale * Q * R (n + 1) =
      ∑ j ∈ range (n + 2), scale * (cf (n + 1) j - r (j + 1) * cf (n + 1) (j + 1)) *
        B (j + 1) := by
    have hlower : ∑ j ∈ range (n + 2), scale * cf (n + 1) j * r j * B j =
        ∑ j ∈ range (n + 2), scale * cf (n + 1) (j + 1) * r (j + 1) * B (j + 1) := by
      calc
        _ = ∑ j ∈ range (n + 3), scale * cf (n + 1) j * r j * B j := by
          rw [sum_range_succ _ (n + 2)]
          simp [hzero _ _ (by omega : n + 1 < n + 2)]
        _ = _ := by
          conv_lhs => rw [sum_range_succ']
          simp [hr]
    have hQ : scale * Q * R (n + 1) =
        ∑ j ∈ range (n + 2), (scale * cf (n + 1) j * B (j + 1) -
          scale * cf (n + 1) j * r j * B j) := by
      dsimp only [R]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      calc
        _ = scale * cf (n + 1) j * (Q * B j) := by ring
        _ = _ := by rw [hB]; ring
    rw [hQ, sum_sub_distrib, hlower]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hR : forward * (T (n + 2) - T (n + 1)) + backward * (T n - T (n + 1)) =
      ∑ j ∈ range (n + 3), (forward * (cf (n + 2) j - cf (n + 1) j) +
        backward * (cf n j - cf (n + 1) j)) * B j := by
    simp only [T, mul_sub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [hL, hmid, hlow, hhi, hR]
  conv_rhs => rw [sum_range_succ']
  simp only [hconst, sub_self, mul_zero, add_zero, zero_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [hcoeff j (Nat.le_of_lt_succ (mem_range.mp hj))]

/-- Shifts of the negative degree parameter by one in a terminating coefficient. -/
private lemma terminating_degree_shifts (n j : ℕ) :
    let N : ℂ := n + 1
    let P := pochhammer (-N) j
    pochhammer (-(n + 2 : ℂ)) (j + 1) = -(N + 1) * P ∧
      pochhammer (-N) (j + 1) = P * (j - N) ∧
      N * pochhammer (-(n : ℂ)) (j + 1) = -P * (j - N) * (j + 1 - N) := by
  intro N P
  have hf : -(n + 2 : ℂ) + 1 = -N := by dsimp [N]; ring
  have hb : -N + 1 = -(n : ℂ) := by dsimp [N]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [pochhammer_succ_left, hf]
    dsimp only [P, N]
    ring
  · rw [pochhammer_succ]
    ring
  · have h := pochhammer_succ_left (-N) (j + 1)
    rw [hb, pochhammer_succ (-N) (j + 1), pochhammer_succ (-N) j, Nat.cast_add, Nat.cast_one] at h
    dsimp only [P]
    linear_combination h

/-- A common nonzero denominator in consecutive Pochhammer coefficients can be cleared. -/
private lemma degree_coeff_div {D D' factor scale rho p q pNext pPrev A C : ℂ}
    (hD : D ≠ 0) (hD' : D' ≠ 0) (hfactor : D' = D * factor)
    (h : scale * (p * factor - rho * q) = A * (pNext - q) + C * (pPrev - q)) :
    scale * (p / D - rho * (q / D')) =
      A * (pNext / D' - q / D') + C * (pPrev / D' - q / D') := by
  have hp : p / D = p * factor / D' := by
    symm
    apply (div_eq_iff hD').2
    rw [hfactor, ← mul_assoc, div_mul_cancel₀ _ hD]
  rw [hp]
  field_simp [hD']
  linear_combination h

/-- Multiplication by the polynomial argument raises the paired-product basis. -/
private lemma wilsonBasis_mul (a x : ℂ) (j : ℕ) :
    (a ^ 2 + x ^ 2) * wilsonBasis a x j =
      wilsonBasis a x (j + 1) - (2 * a * j + j ^ 2) * wilsonBasis a x j := by
  simp_rw [wilsonBasis_eq_prod]
  rw [prod_range_succ]
  ring

/-- The continuous dual Hahn three-term recurrence in normalized form.
Andrews–Askey–Roy, *Special Functions*, §6.10, pp. 330–338. -/
theorem continuousDualHahn_normalized_recurrence (a b c x : ℂ) (n : ℕ)
    (hregular : ∀ k ≤ n + 2, pochhammer (a + b) k ≠ 0 ∧ pochhammer (a + c) k ≠ 0) :
    let R := fun m : ℕ => continuousDualHahn a b c m (x ^ 2) /
      (pochhammer (a + b) m * pochhammer (a + c) m)
    let k : ℂ := n + 1
    (-(a ^ 2 + x ^ 2) * R (n + 1)) =
      (k + a + b) * (k + a + c) * (R (n + 2) - R (n + 1)) +
        k * (k + b + c - 1) * (R n - R (n + 1)) := by
  dsimp only
  let N : ℂ := n + 1
  let den (j : ℕ) := pochhammer (a + b) j * pochhammer (a + c) j * j.factorial
  let cf (m j : ℕ) := pochhammer (-(m : ℂ)) j / den j
  let R (m : ℕ) := ∑ j ∈ range (m + 1), cf m j * wilsonBasis a x j
  let rho (j : ℕ) : ℂ := 2 * a * j + j ^ 2
  let A := (N + a + b) * (N + a + c)
  let C := N * (N + b + c - 1)
  have hD (j : ℕ) (hj : j ≤ n + 2) : den j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hregular j hj).1 (hregular j hj).2)
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hDsucc (j : ℕ) : den (j + 1) =
      den j * ((j + 1) * (a + b + j) * (a + c + j)) := by
    simp only [den, pochhammer_succ, Nat.factorial_succ]
    push_cast
    ring
  have hc : ∀ j ≤ n + 1, (-1 : ℂ) * (cf (n + 1) j - rho (j + 1) * cf (n + 1) (j + 1)) =
      A * (cf (n + 2) (j + 1) - cf (n + 1) (j + 1)) +
        C * (cf n (j + 1) - cf (n + 1) (j + 1)) := by
    intro j hj
    have h := terminating_degree_shifts n j
    dsimp only at h
    obtain ⟨hf, hm, hb⟩ := h
    dsimp only [cf]
    apply degree_coeff_div (hD j (by omega)) (hD (j + 1) (by omega)) (hDsucc j)
    push_cast
    rw [hf, hm]
    dsimp only [A, C, rho, N]
    push_cast
    linear_combination -((n : ℂ) + 1 + b + c - 1) * hb
  have he := threeTerm_of_basis_coeff n (wilsonBasis a x) rho cf (a ^ 2 + x ^ 2) (-1) A C
    (wilsonBasis_mul a x) (by simp [rho])
    (fun m j hj => by simp [cf, pochhammer_neg_nat_eq_zero hj])
    (fun m => by simp only [cf, den, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]) hc
  change _ * R (n + 1) = _ at he
  have hR (m : ℕ) (hm : m ≤ n + 2) :
      continuousDualHahn a b c m (x ^ 2) / (pochhammer (a + b) m * pochhammer (a + c) m) = R m := by
    rw [continuousDualHahn_def]
    rw [mul_div_cancel_left₀ _ (mul_ne_zero (hregular m hm).1 (hregular m hm).2)]
    refine sum_congr rfl fun j _ => ?_
    simp only [cf, den, wilsonBasis_eq_prod, div_mul_eq_mul_div]
  have hR₀ := hR n (by omega)
  have hR₁ := hR (n + 1) (by omega)
  have hR₂ := hR (n + 2) (by omega)
  simp only [hR₀, hR₁, hR₂]
  simpa only [A, C, N, neg_one_mul] using he

/-- Shifting the second upper parameter of a Wilson or continuous Hahn coefficient. -/
private lemma terminating_upper_shifts (s : ℂ) (j : ℕ) :
    s * pochhammer (s + 1) (j + 1) = pochhammer s j * (s + j) * (s + j + 1) ∧
      pochhammer s (j + 1) = pochhammer s j * (s + j) ∧
      pochhammer (s - 1) (j + 1) = (s - 1) * pochhammer s j := by
  refine ⟨?_, pochhammer_succ s j, ?_⟩
  · rw [← pochhammer_succ_left, pochhammer_succ s (j + 1), pochhammer_succ s j]
    push_cast
    ring
  · rw [pochhammer_succ_left, sub_add_cancel]

/-- The Wilson degree recurrence after factoring the two central Pochhammer factors. -/
private lemma wilson_degree_coeff_polynomial (a b c d N j : ℂ) :
    let s := N + (a + b + c + d) - 1
    let da := (N + s) * (N + s + 1)
    let dc := (N + s - 1) * (N + s)
    let A := (N + a + b) * (N + a + c) * (N + a + d) * dc
    let C := (N + b + c - 1) * (N + b + d - 1) * (N + c + d - 1) * da
    (-(da * dc)) *
        ((j + 1) * (a + b + j) * (a + c + j) * (a + d + j) -
          (2 * a * (j + 1) + (j + 1) ^ 2) * (j - N) * (s + j)) =
      A * (-(N + 1) * (s + j) * (s + j + 1) - s * (j - N) * (s + j)) +
        C * (-(j - N) * (j + 1 - N) * (s - 1) - N * (j - N) * (s + j)) := by
  dsimp only
  ring

/-- The continuous Hahn degree recurrence after factoring its central Pochhammer factors. -/
private lemma hahn_degree_coeff_polynomial (a b c d N j : ℂ) :
    let s := N + (a + b + c + d) - 1
    let da := (N + s) * (N + s + 1)
    let dc := (N + s - 1) * (N + s)
    let A := -((N + a + c) * (N + a + d) * dc)
    let C := (N + b + c - 1) * (N + b + d - 1) * da
    (da * dc) * ((j + 1) * (a + c + j) * (a + d + j) - (j + 1) * (j - N) * (s + j)) =
      A * (-(N + 1) * (s + j) * (s + j + 1) - s * (j - N) * (s + j)) +
        C * (-(j - N) * (j + 1 - N) * (s - 1) - N * (j - N) * (s + j)) := by
  dsimp only
  ring

/-- Reinserting the Pochhammer factors into a Wilson or Hahn polynomial coefficient identity. -/
private lemma restore_degree_coeff_factors {N j s p q pb qf scale ρ M A C : ℂ}
    (hb : N * pb = -p * (j - N) * (j + 1 - N))
    (hf : s * qf = q * (s + j) * (s + j + 1))
    (h : scale * (M - ρ * (j - N) * (s + j)) =
      A * (-(N + 1) * (s + j) * (s + j + 1) - s * (j - N) * (s + j)) +
      C * (-(j - N) * (j + 1 - N) * (s - 1) - N * (j - N) * (s + j))) :
    scale * (p * q * M - ρ * (p * (j - N) * (q * (s + j)))) =
      (s * A) * (-(N + 1) * p * qf - p * (j - N) * (q * (s + j))) +
        (N * C) * (pb * ((s - 1) * q) - p * (j - N) * (q * (s + j))) := by
  linear_combination ((N + 1) * p * A) * hf - (C * ((s - 1) * q)) * hb + (p * q) * h

/-- The Wilson three-term recurrence with its coefficient denominators cleared.
Andrews–Askey–Roy, *Special Functions*, §3.8, pp. 155–160
(synopses AAR-3.6.1–3.8.2 and AAR-6.10–6.11). The normalized `R` is the
terminating hypergeometric polynomial, and no restriction on the coefficient sum is added. -/
theorem wilson_normalized_recurrence (a b c d x : ℂ) (n : ℕ)
    (hregular : ∀ k ≤ n + 2,
      pochhammer (a + b) k ≠ 0 ∧ pochhammer (a + c) k ≠ 0 ∧ pochhammer (a + d) k ≠ 0) :
    let R := fun m : ℕ => wilson a b c d m (x ^ 2) /
      (pochhammer (a + b) m * pochhammer (a + c) m * pochhammer (a + d) m)
    let k : ℂ := n + 1
    let A := a + b + c + d
    let da := (2 * k + A - 1) * (2 * k + A)
    let dc := (2 * k + A - 2) * (2 * k + A - 1)
    (-(a ^ 2 + x ^ 2) * R (n + 1) * da * dc) =
      (k + A - 1) * (k + a + b) * (k + a + c) * (k + a + d) * dc *
          (R (n + 2) - R (n + 1)) +
        k * (k + b + c - 1) * (k + b + d - 1) * (k + c + d - 1) * da *
          (R n - R (n + 1)) := by
  dsimp only
  let N : ℂ := n + 1
  let σ := a + b + c + d
  let s := N + σ - 1
  let da := (N + s) * (N + s + 1)
  let dc := (N + s - 1) * (N + s)
  let den (j : ℕ) :=
    pochhammer (a + b) j * pochhammer (a + c) j * pochhammer (a + d) j * j.factorial
  let cf (m j : ℕ) := pochhammer (-(m : ℂ)) j * pochhammer (m + σ - 1) j / den j
  let R (m : ℕ) := ∑ j ∈ range (m + 1), cf m j * wilsonBasis a x j
  let rho (j : ℕ) : ℂ := 2 * a * j + j ^ 2
  let A₀ := (N + a + b) * (N + a + c) * (N + a + d) * dc
  let C₀ := (N + b + c - 1) * (N + b + d - 1) * (N + c + d - 1) * da
  have hD (j : ℕ) (hj : j ≤ n + 2) : den j ≠ 0 := by
    obtain ⟨hb, hc, hd⟩ := hregular j hj
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hd)
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hDsucc (j : ℕ) : den (j + 1) =
      den j * ((j + 1) * (a + b + j) * (a + c + j) * (a + d + j)) := by
    simp only [den, pochhammer_succ, Nat.factorial_succ]
    push_cast
    ring
  have hc : ∀ j ≤ n + 1, -(da * dc) * (cf (n + 1) j - rho (j + 1) * cf (n + 1) (j + 1)) =
      (s * A₀) * (cf (n + 2) (j + 1) - cf (n + 1) (j + 1)) +
        (N * C₀) * (cf n (j + 1) - cf (n + 1) (j + 1)) := by
    intro j hj
    have h := terminating_degree_shifts n j
    dsimp only at h
    obtain ⟨hf, hm, hb⟩ := h
    obtain ⟨hplus, hmid, hback⟩ := terminating_upper_shifts s j
    have e₁ : (n : ℂ) + 2 + σ - 1 = s + 1 := by dsimp [s, N]; ring
    have e₂ : (n : ℂ) + 1 + σ - 1 = s := rfl
    have e₃ : (n : ℂ) + σ - 1 = s - 1 := by dsimp [s, N]; ring
    dsimp only [cf]
    apply degree_coeff_div (hD j (by omega)) (hD (j + 1) (by omega)) (hDsucc j)
    push_cast
    rw [e₁, e₂, e₃, hf, hm, hmid, hback]
    dsimp only [rho]
    push_cast
    exact restore_degree_coeff_factors hb hplus (wilson_degree_coeff_polynomial a b c d N j)
  have he := threeTerm_of_basis_coeff n (wilsonBasis a x) rho cf (a ^ 2 + x ^ 2)
    (-(da * dc)) (s * A₀) (N * C₀) (wilsonBasis_mul a x) (by simp [rho])
    (fun m j hj => by simp [cf, pochhammer_neg_nat_eq_zero hj])
    (fun m => by simp only [cf, den, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]) hc
  change _ * R (n + 1) = _ at he
  have hR (m : ℕ) (hm : m ≤ n + 2) :
      wilson a b c d m (x ^ 2) /
        (pochhammer (a + b) m * pochhammer (a + c) m * pochhammer (a + d) m) = R m := by
    obtain ⟨hb, hc, hd⟩ := hregular m hm
    rw [wilson_def, mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero hb hc) hd)]
    refine sum_congr rfl fun j _ => ?_
    have hσ : (m : ℂ) + σ - 1 = m + a + b + c + d - 1 := by dsimp [σ]; ring
    simp only [cf, hσ, den, wilsonBasis_eq_prod, div_mul_eq_mul_div]
  have hR₀ := hR n (by omega)
  have hR₁ := hR (n + 1) (by omega)
  have hR₂ := hR (n + 2) (by omega)
  simp only [hR₀, hR₁, hR₂]
  have hda : da = (2 * N + σ - 1) * (2 * N + σ) := by dsimp [da, s]; ring
  have hdc : dc = (2 * N + σ - 2) * (2 * N + σ - 1) := by dsimp [dc, s]; ring
  have heL : -(da * dc) * (a ^ 2 + x ^ 2) * R (n + 1) =
      -(a ^ 2 + x ^ 2) * R (n + 1) * da * dc := by ring
  rw [heL] at he
  simpa only [A₀, C₀, s, hda, hdc, N, σ, ← mul_assoc] using he

/-- The continuous Hahn recurrence with all coefficient denominators cleared.
Andrews–Askey–Roy, *Special Functions*, §6.10, pp. 330–338. The negative sign in the forward
coefficient matches
the source's `i^n/n!` normalization. -/
theorem continuousHahn_normalized_recurrence (a b c d x : ℂ) (n : ℕ)
    (hregular : ∀ k ≤ n + 2, pochhammer (a + c) k ≠ 0 ∧ pochhammer (a + d) k ≠ 0) :
    let R := fun m : ℕ => m.factorial * continuousHahn a b c d m x /
      (Complex.I ^ m * pochhammer (a + c) m * pochhammer (a + d) m)
    let k : ℂ := n + 1
    let A := a + b + c + d
    let da := (2 * k + A - 1) * (2 * k + A)
    let dc := (2 * k + A - 2) * (2 * k + A - 1)
    (a + Complex.I * x) * R (n + 1) * da * dc =
      -(k + A - 1) * (k + a + c) * (k + a + d) * dc * (R (n + 2) - R (n + 1)) +
        k * (k + b + c - 1) * (k + b + d - 1) * da * (R n - R (n + 1)) := by
  dsimp only
  let N : ℂ := n + 1
  let σ := a + b + c + d
  let s := N + σ - 1
  let da := (N + s) * (N + s + 1)
  let dc := (N + s - 1) * (N + s)
  let den (j : ℕ) := pochhammer (a + c) j * pochhammer (a + d) j * j.factorial
  let cf (m j : ℕ) := pochhammer (-(m : ℂ)) j * pochhammer (m + σ - 1) j / den j
  let B (j : ℕ) := pochhammer (a + I * x) j
  let R (m : ℕ) := ∑ j ∈ range (m + 1), cf m j * B j
  let rho (j : ℕ) : ℂ := j
  let A₀ := -((N + a + c) * (N + a + d) * dc)
  let C₀ := (N + b + c - 1) * (N + b + d - 1) * da
  have hB (j : ℕ) : (a + I * x) * B j = B (j + 1) - rho j * B j := by
    simp only [B, rho, pochhammer_succ]
    ring
  have hD (j : ℕ) (hj : j ≤ n + 2) : den j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hregular j hj).1 (hregular j hj).2)
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  have hDsucc (j : ℕ) : den (j + 1) =
      den j * ((j + 1) * (a + c + j) * (a + d + j)) := by
    simp only [den, pochhammer_succ, Nat.factorial_succ]
    push_cast
    ring
  have hc : ∀ j ≤ n + 1, (da * dc) * (cf (n + 1) j - rho (j + 1) * cf (n + 1) (j + 1)) =
      (s * A₀) * (cf (n + 2) (j + 1) - cf (n + 1) (j + 1)) +
        (N * C₀) * (cf n (j + 1) - cf (n + 1) (j + 1)) := by
    intro j hj
    have h := terminating_degree_shifts n j
    dsimp only at h
    obtain ⟨hf, hm, hb⟩ := h
    obtain ⟨hplus, hmid, hback⟩ := terminating_upper_shifts s j
    have e₁ : (n : ℂ) + 2 + σ - 1 = s + 1 := by dsimp [s, N]; ring
    have e₂ : (n : ℂ) + 1 + σ - 1 = s := rfl
    have e₃ : (n : ℂ) + σ - 1 = s - 1 := by dsimp [s, N]; ring
    dsimp only [cf]
    apply degree_coeff_div (hD j (by omega)) (hD (j + 1) (by omega)) (hDsucc j)
    push_cast
    rw [e₁, e₂, e₃, hf, hm, hmid, hback]
    dsimp only [rho]
    push_cast
    exact restore_degree_coeff_factors hb hplus (hahn_degree_coeff_polynomial a b c d N j)
  have he := threeTerm_of_basis_coeff n B rho cf (a + I * x) (da * dc) (s * A₀) (N * C₀)
    hB (by simp [rho]) (fun m j hj => by simp [cf, pochhammer_neg_nat_eq_zero hj])
    (fun m => by simp only [cf, den, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one]) hc
  change _ * R (n + 1) = _ at he
  have hR (m : ℕ) (hm : m ≤ n + 2) :
      m.factorial * continuousHahn a b c d m x /
        (I ^ m * pochhammer (a + c) m * pochhammer (a + d) m) = R m := by
    obtain ⟨hc, hd⟩ := hregular m hm
    have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hI : I ^ m ≠ 0 := pow_ne_zero m I_ne_zero
    rw [continuousHahn_def]
    have hcancel (w : ℂ) :
        m.factorial * (I ^ m * pochhammer (a + c) m * pochhammer (a + d) m / m.factorial * w) /
          (I ^ m * pochhammer (a + c) m * pochhammer (a + d) m) = w := by
      field_simp [hf, hI, hc, hd]
    rw [hcancel, terminatingHypergeometric_def]
    refine sum_congr rfl fun j _ => ?_
    have hσ : (m : ℂ) + σ - 1 = m + a + b + c + d - 1 := by dsimp [σ]; ring
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow,
      cf, hσ, den, B, div_mul_eq_mul_div, div_div]
    ring
  have hR₀ := hR n (by omega)
  have hR₁ := hR (n + 1) (by omega)
  have hR₂ := hR (n + 2) (by omega)
  simp only [hR₀, hR₁, hR₂]
  have hda : da = (2 * N + σ - 1) * (2 * N + σ) := by dsimp [da, s]; ring
  have hdc : dc = (2 * N + σ - 2) * (2 * N + σ - 1) := by dsimp [dc, s]; ring
  have heL : da * dc * (a + I * x) * R (n + 1) =
      (a + I * x) * R (n + 1) * da * dc := by ring
  rw [heL] at he
  simpa only [A₀, C₀, s, hda, hdc, N, σ, mul_neg, neg_mul, ← mul_assoc] using he

end DLMF.OrthogonalPolynomials
