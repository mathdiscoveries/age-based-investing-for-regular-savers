/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Defs
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wealth along one path

Identities that hold for every path of returns: the recursion for an age-based rule, the wealth of
the shifted policy, and the wealth after two consecutive returns are exchanged.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

variable {Ω : Type*} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ} {z : ℕ → ℝ}

theorem wealth_succ (i : ℕ) (ω : Ω) :
    wealth c R X (i + 1) ω = balance c R X i ω + X i ω * (R i ω - 1) := rfl

theorem balance_eq (i : ℕ) (ω : Ω) : balance c R X i ω = wealth c R X i ω + c i := rfl

/-- The wealth of a feedback policy is the wealth in its own recursion. -/
theorem wealth_feedbackPolicy (H : ℕ → Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) :
    wealth c R (feedbackPolicy c R H) i ω = feedbackWealth c R H i ω := by
  induction i with
  | zero => rfl
  | succ i ih => rw [wealth_succ, balance_eq, ih]; rfl

/-- A feedback policy applies its rule to its own balance. -/
theorem feedbackPolicy_apply (H : ℕ → Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) :
    feedbackPolicy c R H i ω = H i ω (balance c R (feedbackPolicy c R H) i ω) := by
  rw [balance_eq, wealth_feedbackPolicy]; rfl

/-- An age-based rule holds the share `z i` of its own balance. -/
theorem ageRule_apply (i : ℕ) (ω : Ω) :
    ageRule c R z i ω = z i * balance c R (ageRule c R z) i ω :=
  feedbackPolicy_apply (fun i _ B => z i * B) i ω

/-- One step of an age-based rule multiplies the balance by `1 + z i (R i - 1)`. -/
theorem wealth_ageRule_succ (i : ℕ) (ω : Ω) :
    wealth c R (ageRule c R z) (i + 1) ω =
      (wealth c R (ageRule c R z) i ω + c i) * (1 + z i * (R i ω - 1)) := by
  rw [wealth_succ, ageRule_apply, balance_eq]; ring

/-- Wealth after `k` dates depends only on the holdings and the returns before date `k`. -/
theorem wealth_congr {Ω' : Type*} {R' X' : ℕ → Ω' → ℝ} {ω : Ω} {ω' : Ω'} (k : ℕ)
    (hR : ∀ j < k, R j ω = R' j ω') (hX : ∀ j < k, X j ω = X' j ω') :
    wealth c R X k ω = wealth c R' X' k ω' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wealth_succ, wealth_succ, balance_eq, balance_eq,
      ih (fun j hj => hR j (by omega)) (fun j hj => hX j (by omega)), hR k (by omega),
      hX k (by omega)]

/-- The wealth of an age-based rule after `k` dates depends only on the returns before `k`. -/
theorem wealth_ageRule_congr {Ω' : Type*} {R' : ℕ → Ω' → ℝ} {ω : Ω} {ω' : Ω'} (k : ℕ)
    (hR : ∀ j < k, R j ω = R' j ω') :
    wealth c R (ageRule c R z) k ω = wealth c R' (ageRule c R' z) k ω' := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wealth_ageRule_succ, wealth_ageRule_succ, ih (fun j hj => hR j (by omega)),
      hR k (by omega)]

/-- An age-based rule is the only policy with its shares. -/
theorem eq_ageRule {n : ℕ} (h : ∀ i < n, ∀ ω, X i ω = z i * balance c R X i ω) :
    ∀ i < n, X i = ageRule c R z i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    funext ω
    rw [h i hi, ageRule_apply, balance_eq, balance_eq,
      wealth_congr i (fun _ _ => rfl) (fun j hj => congrFun (ih j hj (by omega)) ω)]

/-- Two paths that follow the same linear recursion keep a difference that is multiplied by the
growth factors. -/
theorem linear_difference {a b g : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (ha : ∀ j, m ≤ j → j < n → a (j + 1) = (a j + c j) * g j)
    (hb : ∀ j, m ≤ j → j < n → b (j + 1) = (b j + c j) * g j) :
    a n - b n = (a m - b m) * ∏ j ∈ Finset.Ico m n, g j := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h := ih (fun j h1 h2 => ha j h1 (by omega)) (fun j h1 h2 => hb j h1 (by omega))
    rw [ha n hmn (by omega), hb n hmn (by omega), Finset.prod_Ico_succ_top hmn, ← mul_assoc, ← h]
    ring

/-! ### The shifted policy -/

theorem shiftPolicy_apply (i j : ℕ) (ω : Ω) :
    shiftPolicy c R z i j ω =
      if j = i then z i * balance c R (ageRule c R z) i ω - shiftAmount c R z i ω
      else if j = i + 1 then
        z (i + 1) * balance c R (ageRule c R z) (i + 1) ω + shiftAmount c R z i ω
      else z j * balance c R (shiftPolicy c R z i) j ω :=
  feedbackPolicy_apply _ j ω

theorem shiftPolicy_self (i : ℕ) (ω : Ω) :
    shiftPolicy c R z i i ω =
      z i * balance c R (ageRule c R z) i ω - shiftAmount c R z i ω := by
  rw [shiftPolicy_apply]; simp

theorem shiftPolicy_succ (i : ℕ) (ω : Ω) :
    shiftPolicy c R z i (i + 1) ω =
      z (i + 1) * balance c R (ageRule c R z) (i + 1) ω + shiftAmount c R z i ω := by
  rw [shiftPolicy_apply]; simp

theorem shiftPolicy_of_ge (i j : ℕ) (h : i + 2 ≤ j) (ω : Ω) :
    shiftPolicy c R z i j ω = z j * balance c R (shiftPolicy c R z i) j ω := by
  rw [shiftPolicy_apply]; simp [show j ≠ i by omega, show j ≠ i + 1 by omega]

theorem shiftPolicy_of_lt (i j : ℕ) (h : j < i) :
    shiftPolicy c R z i j = ageRule c R z j :=
  eq_ageRule (n := i) (fun j hj ω => by
    rw [shiftPolicy_apply]; simp [show j ≠ i by omega, show j ≠ i + 1 by omega]) j h

theorem wealth_shiftPolicy_of_le (i k : ℕ) (h : k ≤ i) (ω : Ω) :
    wealth c R (shiftPolicy c R z i) k ω = wealth c R (ageRule c R z) k ω :=
  wealth_congr k (fun _ _ => rfl)
    (fun j hj => congrFun (shiftPolicy_of_lt i j (by omega)) ω)

theorem wealth_shiftPolicy_succ (i : ℕ) (ω : Ω) :
    wealth c R (shiftPolicy c R z i) (i + 1) ω =
      wealth c R (ageRule c R z) (i + 1) ω - shiftAmount c R z i ω * (R i ω - 1) := by
  rw [wealth_succ, wealth_succ, balance_eq, balance_eq, wealth_shiftPolicy_of_le i i le_rfl,
    shiftPolicy_self, ageRule_apply, balance_eq]
  ring

/-- After the two dates, the shift has changed the wealth by `e (R (i+1) - R i)`, and later dates
multiply this change by the growth factors. -/
theorem wealth_shiftPolicy_of_ge (i k : ℕ) (h : i + 2 ≤ k) (ω : Ω) :
    wealth c R (shiftPolicy c R z i) k ω - wealth c R (ageRule c R z) k ω =
      shiftAmount c R z i ω * (R (i + 1) ω - R i ω) *
        ∏ j ∈ Finset.Ico (i + 2) k, (1 + z j * (R j ω - 1)) := by
  have h2 : wealth c R (shiftPolicy c R z i) (i + 2) ω - wealth c R (ageRule c R z) (i + 2) ω =
      shiftAmount c R z i ω * (R (i + 1) ω - R i ω) := by
    rw [wealth_succ, wealth_succ, balance_eq, balance_eq, wealth_shiftPolicy_succ,
      shiftPolicy_succ, ageRule_apply (i := i + 1), balance_eq]
    ring
  rw [← h2]
  refine linear_difference (c := c)
    (a := fun j => wealth c R (shiftPolicy c R z i) j ω)
    (b := fun j => wealth c R (ageRule c R z) j ω)
    (g := fun j => 1 + z j * (R j ω - 1)) h (fun j h1 _ => ?_) (fun j _ _ => ?_)
  · rw [wealth_succ, shiftPolicy_of_ge i j h1, balance_eq]; ring
  · exact wealth_ageRule_succ j ω

/-! ### Exchanging two consecutive returns -/

/-- The returns with dates `i` and `i + 1` exchanged. -/
def swapReturns (R : ℕ → Ω → ℝ) (i : ℕ) : ℕ → Ω → ℝ := fun j => R (Equiv.swap i (i + 1) j)

theorem swapReturns_self (i : ℕ) : swapReturns R i i = R (i + 1) := by simp [swapReturns]

theorem swapReturns_succ (i : ℕ) : swapReturns R i (i + 1) = R i := by simp [swapReturns]

theorem swapReturns_of_ne (i j : ℕ) (h1 : j ≠ i) (h2 : j ≠ i + 1) : swapReturns R i j = R j := by
  simp [swapReturns, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem wealth_swap_of_le (i k : ℕ) (h : k ≤ i) (ω : Ω) :
    wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) k ω =
      wealth c R (ageRule c R z) k ω :=
  wealth_ageRule_congr k
    (fun j hj => by rw [swapReturns_of_ne i j (by omega) (by omega)])

/-- The swap identity: exchanging the two returns changes the final wealth by
`k (R i - R (i+1))` times the later growth factors. -/
theorem wealth_sub_swap (i k : ℕ) (h : i + 2 ≤ k) (ω : Ω) :
    wealth c R (ageRule c R z) k ω -
        wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) k ω =
      shiftGap c R z i ω * (R i ω - R (i + 1) ω) *
        ∏ j ∈ Finset.Ico (i + 2) k, (1 + z j * (R j ω - 1)) := by
  have h2 : wealth c R (ageRule c R z) (i + 2) ω -
      wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) (i + 2) ω =
      shiftGap c R z i ω * (R i ω - R (i + 1) ω) := by
    rw [wealth_ageRule_succ, wealth_ageRule_succ, wealth_ageRule_succ, wealth_ageRule_succ,
      wealth_swap_of_le i i le_rfl, swapReturns_self, swapReturns_succ, shiftGap, balance_eq]
    ring
  rw [← h2]
  refine linear_difference (c := c)
    (a := fun j => wealth c R (ageRule c R z) j ω)
    (b := fun j => wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) j ω)
    (g := fun j => 1 + z j * (R j ω - 1)) h (fun j _ _ => wealth_ageRule_succ j ω)
    (fun j h1 _ => ?_)
  rw [wealth_ageRule_succ, swapReturns_of_ne i j (by omega) (by omega)]

end AgeBasedAllocationDominatedRegularSaver
