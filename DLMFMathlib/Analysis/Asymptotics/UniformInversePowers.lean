/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Ring

/-!
# Division of inverse-power expansions with variable coefficients

The coefficients can depend on parameters and are eventually bounded along the
filter. Dividing by a uniformly invertible zeroth coefficient gives a residual
numerator at each step. The new numerator remains expanded to all orders, with
its remainder shifted by one inverse power. The ratio has the expansion obtained
by successively extracting the residual constant terms.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace Asymptotics

/-- The finite inverse-power sum with coefficients depending on the base point. -/
@[expose]
def truncatedInversePowers {α : Type*} (T : α → ℝ) (a : ℕ → α → ℝ) (N : ℕ)
    (x : α) : ℝ :=
  ∑ k ∈ Finset.range N, a k x * (T x)⁻¹ ^ k

/-- An inverse-power expansion with a uniform remainder on the given filter. -/
@[expose]
def UniformInversePowers {α : Type*} (l : Filter α) (T f : α → ℝ)
    (a : ℕ → α → ℝ) : Prop :=
  ∀ N : ℕ, (fun x => f x - truncatedInversePowers T a N x) =O[l] fun x => (T x)⁻¹ ^ N

private def quotientNumeratorRow {α : Type*} (a b : ℕ → α → ℝ) (n : ℕ) : ℕ → α → ℝ :=
  Nat.recOn n b (fun _ d j x => d (j + 1) x - d 0 x / a 0 x * a (j + 1) x)

/-- The formal quotient coefficient from successive division of residual rows. -/
def quotientInversePowerCoeff {α : Type*} (a b : ℕ → α → ℝ) (n : ℕ) (x : α) : ℝ :=
  quotientNumeratorRow a b n 0 x / a 0 x

private def quotientNumerator {α : Type*} (T A B : α → ℝ) (c : ℕ → α → ℝ) (n : ℕ) : α → ℝ :=
  Nat.recOn n B (fun j R x => T x * (R x - c j x * A x))

/-- The quotient coefficients are pointwise in the auxiliary parameters. -/
theorem quotientInversePowerCoeff_comp {α β : Type*} (a b : ℕ → β → ℝ)
    (v : α → β) (n : ℕ) (x : α) :
    quotientInversePowerCoeff (fun k => a k ∘ v) (fun k => b k ∘ v) n x =
      quotientInversePowerCoeff a b n (v x) := by
  have H (j : ℕ) : ∀ i, quotientNumeratorRow (fun k => a k ∘ v) (fun k => b k ∘ v) j i x =
      quotientNumeratorRow a b j i (v x) := by
    induction j with
    | zero => intro i; rfl
    | succ j ih =>
      intro i
      change quotientNumeratorRow (fun k => a k ∘ v) (fun k => b k ∘ v) j (i + 1) x -
          quotientNumeratorRow (fun k => a k ∘ v) (fun k => b k ∘ v) j 0 x /
            a 0 (v x) * a (i + 1) (v x) =
        quotientNumeratorRow a b j (i + 1) (v x) -
          quotientNumeratorRow a b j 0 (v x) / a 0 (v x) * a (i + 1) (v x)
      rw [ih, ih]
  exact congrArg (· / a 0 (v x)) (H n 0)

/-- Division of two expansions when both the denominator and its constant
coefficient have uniformly bounded reciprocals and the coefficients are uniformly bounded. -/
theorem div_uniformInversePowers {α : Type*} {l : Filter α}
    {T A B : α → ℝ} {a b : ℕ → α → ℝ}
    (hT : ∀ᶠ x in l, T x ≠ 0) (hA₀ : ∀ᶠ x in l, a 0 x ≠ 0)
    (hAnz : ∀ᶠ x in l, A x ≠ 0)
    (hAI₀ : (fun x => (a 0 x)⁻¹) =O[l] (fun _ => (1 : ℝ)))
    (hAI : (fun x => (A x)⁻¹) =O[l] (fun _ => (1 : ℝ)))
    (ha : ∀ n : ℕ, a n =O[l] (fun _ => (1 : ℝ)))
    (hb : ∀ n : ℕ, b n =O[l] (fun _ => (1 : ℝ)))
    (hA : UniformInversePowers l T A a) (hB : UniformInversePowers l T B b) :
    UniformInversePowers l T (fun x => B x / A x) (quotientInversePowerCoeff a b) := by
  let c := quotientInversePowerCoeff a b
  let d := quotientNumeratorRow a b
  let R := quotientNumerator T A B c
  have hD (n j : ℕ) (x : α) : d (n + 1) j x = d n (j + 1) x - c n x * a (j + 1) x := rfl
  have hR (n : ℕ) (x : α) : R (n + 1) x = T x * (R n x - c n x * A x) := rfl
  have hC (n : ℕ) (x : α) : c n x = d n 0 x / a 0 x := rfl
  have bdD (n : ℕ) : ∀ j, d n j =O[l] (fun _ => (1 : ℝ)) := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      intro j
      have bdC : c n =O[l] (fun _ => (1 : ℝ)) := by
        refine ((ih 0).mul hAI₀).congr (fun x => ?_) (fun _ => one_mul _)
        rw [hC, div_eq_mul_inv]
      exact ((ih (j + 1)).sub ((bdC.mul (ha (j + 1))).congr_right
        (fun _ => one_mul _))).congr_left (fun x => (hD n j x).symm)
  have bdC (n : ℕ) : c n =O[l] (fun _ => (1 : ℝ)) := by
    refine ((bdD n 0).mul hAI₀).congr (fun x => ?_) (fun _ => one_mul _)
    rw [hC, div_eq_mul_inv]
  have hExp (n : ℕ) : UniformInversePowers l T (R n) (d n) := by
    induction n with
    | zero => exact hB
    | succ n ih =>
      intro N
      have hb₁ := ih (N + 1)
      have ha₁ := (bdC n).mul (hA (N + 1))
      have h := (isBigO_refl T l).mul (hb₁.sub (ha₁.congr_right (fun _ => one_mul _)))
      apply h.congr'
      · filter_upwards [hT, hA₀] with x hx hxa
        have hSum :
            truncatedInversePowers T (d n) (N + 1) x -
              c n x * truncatedInversePowers T a (N + 1) x =
            (T x)⁻¹ * truncatedInversePowers T (d (n + 1)) N x := by
          unfold truncatedInversePowers
          rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, mul_one, mul_one,
            mul_add, add_sub_add_comm, hC, div_mul_cancel₀ _ hxa, sub_self, add_zero]
          rw [← hC, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [hD, pow_succ']
          ring
        rw [hR]
        calc
          _ = T x * ((R n x - c n x * A x) -
              (truncatedInversePowers T (d n) (N + 1) x -
                c n x * truncatedInversePowers T a (N + 1) x)) := by ring
          _ = _ := by rw [hSum, mul_sub, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      · filter_upwards [hT] with x hx
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hExact (N : ℕ) : (fun x => B x / A x - truncatedInversePowers T c N x) =ᶠ[l]
      (fun x => R N x / A x * (T x)⁻¹ ^ N) := by
    induction N with
    | zero =>
      exact Eventually.of_forall fun x => by
        have hR₀ : R 0 x = B x := rfl
        simp only [hR₀, truncatedInversePowers, Finset.range_zero, Finset.sum_empty,
          sub_zero, pow_zero, mul_one]
    | succ N ih =>
      filter_upwards [ih, hT, hAnz] with x hx ht hAnz
      have hSum : truncatedInversePowers T c (N + 1) x =
          truncatedInversePowers T c N x + c N x * (T x)⁻¹ ^ N := Finset.sum_range_succ _ _
      rw [hSum, ← sub_sub, hx, hR, pow_succ']
      field_simp [ht, hAnz]
  intro N
  have hO : R N =O[l] (fun _ => (1 : ℝ)) := by
    simpa only [truncatedInversePowers, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero]
      using hExp N 0
  have hh : (fun x => R N x / A x) =O[l] (fun _ => (1 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_one] using hO.mul hAI
  have h := hh.mul (isBigO_refl (fun x => (T x)⁻¹ ^ N) l)
  exact (h.congr_right (fun _ => one_mul _)).congr' (hExact N).symm EventuallyEq.rfl

end Asymptotics
