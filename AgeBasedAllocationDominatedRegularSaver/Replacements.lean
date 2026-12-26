/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Classification
public import AgeBasedAllocationDominatedRegularSaver.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacements for the glide path and for a constant share

The shift for the last two dates of the linear glide path and for the first two dates of a constant
share, for unit deposits, first path by path and then for exchangeable returns.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {R : ℕ → Ω → ℝ} {n m : ℕ} {s : ℝ}

/-- The gap of the linear glide path over `m + 2` dates at its second-to-last date. -/
theorem shiftGap_glide (ω : Ω) :
    shiftGap (fun _ => 1) R (glideShares (m + 2)) m ω =
      wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares (m + 2))) m ω / (m + 2 : ℕ) := by
  have h : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [shiftGap, glideShares, glideShares, balance_eq]
  field_simp
  push_cast
  ring

theorem shiftAmount_glide {ω : Ω}
    (h : 0 ≤ wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares (m + 2))) m ω) :
    shiftAmount (fun _ => 1) R (glideShares (m + 2)) m ω =
      wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares (m + 2))) m ω /
        (2 * (m + 2 : ℕ)) := by
  have h1 : 0 ≤ shiftGap (fun _ => 1) R (glideShares (m + 2)) m ω := by
    rw [shiftGap_glide]; positivity
  rw [shiftAmount]
  split_ifs
  rw [shiftGap_glide, div_div, mul_comm]

theorem shiftGap_const (ω : Ω) : shiftGap (fun _ => 1) R (fun _ => s) 0 ω = -s := by
  simp only [shiftGap, balance, wealth]
  ring

theorem shiftAmount_const (h : 0 < s) (ω : Ω) :
    shiftAmount (fun _ => 1) R (fun _ => s) 0 ω = -min (s / 2) (1 - s) := by
  have e : balance (fun _ => 1) R (ageRule (fun _ => 1) R (fun _ => s)) 0 ω = 1 := by
    simp [balance, wealth]
  rw [shiftAmount, shiftGap_const]
  split_ifs with h1
  · linarith
  · rw [e, neg_neg, mul_one]

variable [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {z : ℕ → ℝ}

/-- The first two returns differ with positive probability by assumption, and exchangeability gives
the same for any two consecutive returns among the first `n`. -/
theorem ExchangeableReturns.differ (hR : ExchangeableReturns P n R) {i : ℕ} (hi : i + 1 < n) :
    0 < P {ω | R i ω ≠ R (i + 1) ω} := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let i₀ : Fin n := ⟨i, by omega⟩
  let i₁ : Fin n := ⟨i + 1, hi⟩
  have hab : a ≠ b := fun h => absurd (congrArg Fin.val h) (by simp [a, b])
  have hii : i₀ ≠ i₁ := fun h => absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  let τ := Equiv.swap a i₀
  let k := τ i₁
  have hk : a ≠ k := by
    intro h
    have h1 : τ a = i₁ := by rw [h]; exact Equiv.swap_apply_self a i₀ i₁
    rw [show τ a = i₀ from Equiv.swap_apply_left a i₀] at h1
    exact hii h1
  let σ : Equiv.Perm (Fin n) := τ * Equiv.swap b k
  have h0 : σ a = i₀ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hk]
    exact Equiv.swap_apply_left a i₀
  have h1 : σ b = i₁ := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self a i₀ i₁
  have hS : MeasurableSet {v : Fin n → ℝ | v a ≠ v b} :=
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  have h2 := congrArg (fun μ => μ {v : Fin n → ℝ | v a ≠ v b}) (hR.exchangeable σ)
  rw [Measure.map_apply (Measurable.of_eval fun j => hR.measurable _ (σ j).isLt) hS,
    Measure.map_apply (Measurable.of_eval fun j : Fin n => hR.measurable _ j.isLt) hS] at h2
  have h3 : P {ω | R i ω ≠ R (i + 1) ω} = P {ω | R 0 ω ≠ R 1 ω} := by
    simpa only [Set.preimage_ofPred_eq, h0, h1, a, b, i₀, i₁] using h2
  rw [h3]
  exact hR.not_tied

/-- Let the returns satisfy `ExchangeableReturns`, let the deposits be positive and let the shares
lie in `[0, 1]`. If the shift of two consecutive dates is almost surely nonzero, the shifted policy
is feasible and dominates the rule. -/
theorem ExchangeableReturns.shift_dominates [IsProbabilityMeasure P]
    (hR : ExchangeableReturns P n R) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    {i : ℕ} (hi : i + 1 < n) (h : ∀ᵐ ω ∂P, shiftAmount c R z i ω ≠ 0) :
    Feasible P n c R (shiftPolicy c R z i) ∧
      Dominates P (wealth c R (shiftPolicy c R z i) n) (wealth c R (ageRule c R z) n) := by
  refine ⟨feasible_shiftPolicy hc hR.positive hz hi,
    (shift_dominates_of_swap hc hR.measurable hR.positive hz hi (swap_law hR.exchangeable hi)
      hR.integrable_prod).2.2 (pos_iff_ne_zero.2 fun h0 => ?_)⟩
  refine (hR.differ hi).ne' (measure_mono_null_ae ?_ h0)
  filter_upwards [h] with ω h1 h2 using ⟨h1, h2⟩

theorem glide_active (hm : 1 ≤ m) (hpos : ∀ i < m + 2, ∀ᵐ ω ∂P, 0 < R i ω) :
    ∀ᵐ ω ∂P, shiftAmount (fun _ => 1) R (glideShares (m + 2)) m ω ≠ 0 := by
  have hX : Feasible P (m + 2) (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares (m + 2))) :=
    feasible_ageRule (fun _ _ => one_pos) hpos (glideShares_mem (by omega))
  filter_upwards [hX.wealth_pos (fun _ _ => one_pos) hpos (k := m) (by omega) (by omega)] with ω h
  rw [shiftAmount_glide h.le]
  positivity

omit [MeasurableSpace Ω] in
theorem const_active (h0 : 0 < s) (h1 : s < 1) (ω : Ω) :
    shiftAmount (fun _ => 1) R (fun _ => s) 0 ω ≠ 0 := by
  rw [shiftAmount_const h0]
  have : 0 < min (s / 2) (1 - s) := lt_min (by linarith) (by linarith)
  exact (neg_neg_of_pos this).ne

end AgeBasedAllocationDominatedRegularSaver
