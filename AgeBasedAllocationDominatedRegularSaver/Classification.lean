/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.ActiveShift
public import AgeBasedAllocationDominatedRegularSaver.Verification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The undominated age-based rules

Let the deposits be positive, let the returns be admissible and let the shares lie in `[0, 1]`. For
`n ≥ 2` the rules that are all stock before the last date with a last share at least the cutoff are
undominated. For `n = 2` so are the rules on the line `z_2 (c_1 + c_2) = z_1 c_1`. All cash is
undominated by `CashStock.lean`, and the two-date shift gives the other direction of the
classifications for `n ≥ 3` and for `n = 2`.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ} {z : ℕ → ℝ} {n N : ℕ}

/-- Wealth grows at least like the wealth of an earlier date without new deposits. -/
theorem wealth_ge_grown {ω : Ω} {m : ℕ} (k : ℕ) (hmk : m ≤ k) (hc : ∀ j < k, 0 ≤ c j)
    (hG : ∀ j < k, 0 ≤ 1 + z j * (R j ω - 1)) :
    wealth c R (ageRule c R z) m ω * ∏ j ∈ Finset.Ico m k, (1 + z j * (R j ω - 1)) ≤
      wealth c R (ageRule c R z) k ω := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := ih (fun j hj => hc j (by omega)) fun j hj => hG j (by omega)
    rw [Finset.prod_Ico_succ_top hk, wealth_ageRule_succ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hG k (by omega))
    linarith [hc k (by omega)]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- For positive deposits, admissible returns and shares in `[0, 1]`, the balance at date `i` times
the growth over the dates `i + 1, …, i + m` is almost surely at most `∑_{j ≤ i+m} c_j u^(i+m-j)`. -/
theorem AdmissibleReturns.grown_balance_le [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (m : ℕ) (hm : i + m < n) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (balance c R (ageRule c R z) i ω *
        ∏ j ∈ Finset.Ico (i + 1) (i + 1 + m), (1 + z j * (R j ω - 1))) ≤
      balanceBound c (returnSup P R) (i + m) := by
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  induction m with
  | zero =>
    filter_upwards [hR.balance_le hc hX i (by omega)] with ω h
    simpa using h
  | succ m ih =>
    filter_upwards [ih (by omega), hR.positive (i + 1 + m) (by omega),
      hR.le_returnSup (show i + 1 + m < n by omega)] with ω h1 h2 h3
    have hzj := hz (i + 1 + m) (by omega)
    have h4 : ENNReal.ofReal (1 + z (i + 1 + m) * (R (i + 1 + m) ω - 1)) ≤ returnSup P R := by
      refine (ENNReal.ofReal_le_ofReal (growth_le_max hzj.1 hzj.2)).trans ?_
      rcases le_total 1 (R (i + 1 + m) ω) with h | h
      · rw [max_eq_right h]; exact h3
      · rw [max_eq_left h, ENNReal.ofReal_one]; exact hR.one_le_returnSup
    rw [show i + 1 + (m + 1) = i + 1 + m + 1 by omega, Finset.prod_Ico_succ_top (by omega),
      ← mul_assoc, ENNReal.ofReal_mul' (growth_pos h2 hzj.1 hzj.2).le,
      show i + (m + 1) = i + m + 1 by omega, balanceBound_succ]
    exact (mul_le_mul' h1 h4).trans le_self_add

/-- **All stock before the last date, and at least the cutoff at the last date.** -/
theorem AdmissibleReturns.cutoff_undominated [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hn : 2 ≤ n) (hc : ∀ i < n, 0 < c i)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) (h1 : ∀ i < n - 1, z i = 1)
    (hcut : cutoffShare P n c R ≤ z (n - 1)) : ¬ IsDominated P n c R (ageRule c R z) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 hcut
  have hN : N < N + 1 := N.lt_succ_self
  have hcN := hc N hN
  rcases (hz N hN).2.eq_or_lt with h2 | h2
  · refine hR.stock_undominated N.succ_pos hc fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h1 i h
    · rw [h, h2]
  have hX : Feasible P (N + 1) c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  have hb : maxBalance P (N + 1) c R ≠ ⊤ := by
    intro h
    rw [cutoffShare] at hcut
    split_ifs at hcut
    linarith
  set b := (maxBalance P (N + 1) c R).toReal with hbdef
  have hbN : maxBalance P (N + 1) c R = balanceBound c (returnSup P R) (N - 1) := by
    rw [maxBalance_eq hn]; congr 1
  have hb0 : 0 < b := by
    refine ENNReal.toReal_pos ?_ hb
    obtain ⟨ω, h3, h4⟩ := ((hR.balance_le hc hX (N - 1) (by omega)).and
      (hX.wealth_nonneg hc hR.positive (show N - 1 ≤ N + 1 by omega))).exists
    rw [hbN]
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 ?_) h3).ne'
    rw [balance_eq]
    linarith [hc (N - 1) (by omega)]
  have hcut' : b ≤ z N * (b + c N) := by
    rw [cutoffShare] at hcut
    split_ifs at hcut with h
    · exact absurd h hb
    rw [Nat.add_sub_cancel] at hcut
    exact (div_le_iff₀ (by linarith)).1 hcut
  have hzN : 0 < z N := pos_of_mul_pos_left (hb0.trans_le hcut') (by linarith)
  refine hR.undominated_of_conditions hc hz hzN h2 fun i hi => ?_
  have hG := hR.grown_balance_le hc hz (i := i) (N - 1 - i) (by omega)
  rw [show i + 1 + (N - 1 - i) = N by omega, show i + (N - 1 - i) = N - 1 by omega, ← hbN] at hG
  filter_upwards [hG, ae_forall_lt hR.positive] with ω h3 h4
  refine Or.inr ⟨h1 i hi, ?_⟩
  set x := balance c R (ageRule c R z) i ω *
    ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)) with hx
  have h5 : x ≤ b := (ENNReal.ofReal_le_iff_le_toReal hb).1 h3
  have h6 := balance_sub_cashAt (c := c) (R := R) (z := z) hi ω
  have h7 := wealth_ge_grown (c := c) (R := R) (z := z) (ω := ω) (m := i + 1) N (by omega)
    (fun j hj => (hc j (by omega)).le)
    fun j hj => (growth_pos (h4 j (by omega)) (hz j (by omega)).1 (hz j (by omega)).2).le
  have h8 : wealth c R (ageRule c R z) (i + 1) ω *
      ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)) = x * R i ω := by
    rw [wealth_ageRule_succ, h1 i hi, hx, balance_eq]; ring
  rw [h8] at h7
  rw [← hx, h1 i hi, balance_eq] at h6
  rw [h1 i hi]
  have h9 : x + c N ≤ balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω := by linarith
  have h10 := mul_le_mul_of_nonneg_left h9 hzN.le
  nlinarith

/-- **Two dates, the line case.** -/
theorem AdmissibleReturns.line_undominated [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P 2 R) (hc : ∀ i < 2, 0 < c i) (hz : ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1)
    (h : z 1 * (c 0 + c 1) = z 0 * c 0) : ¬ IsDominated P 2 c R (ageRule c R z) := by
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  obtain ⟨hz0, hz0'⟩ := hz 0 (by omega)
  obtain ⟨hz1, hz1'⟩ := hz 1 (by omega)
  rcases hz0.eq_or_lt with h2 | h2
  · refine hR.cash_undominated two_pos hc fun i hi => ?_
    have h3 : z 1 = 0 := by
      rw [← h2, zero_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (by linarith)
    interval_cases i
    · exact h2.symm
    · exact h3
  · have h3 : 0 < z 1 := pos_of_mul_pos_left (h ▸ mul_pos h2 h0) (by linarith)
    have h4 : z 1 < 1 := by
      by_contra h5
      have h6 : z 1 = 1 := le_antisymm hz1' (not_lt.1 h5)
      rw [h6] at h
      nlinarith
    refine hR.undominated_of_conditions (N := 1) hc hz h3 h4 fun i hi => ?_
    obtain rfl : i = 0 := by omega
    refine Filter.Eventually.of_forall fun ω => Or.inl ?_
    have e1 : balance c R (ageRule c R z) 0 ω = c 0 := by simp [balance, wealth]
    have e2 : balance c (cashAt R 0) (ageRule c (cashAt R 0) z) 1 ω = c 0 + c 1 := by
      rw [balance_eq, wealth_ageRule_succ (i := 0), cashAt_self]
      simp [wealth]
    rw [e1, e2, h]
    simp

/-- An active shift makes the rule dominated. -/
theorem AdmissibleReturns.dominated_of_active [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    {i : ℕ} (hi : i + 1 < n) (h : 0 < P {ω | shiftAmount c R z i ω ≠ 0}) :
    IsDominated P n c R (ageRule c R z) :=
  ⟨shiftPolicy c R z i, feasible_shiftPolicy hc hR.positive hz hi, hR.shift_dominates hc hz hi h⟩

theorem AdmissibleReturns.exists_active [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hn : 3 ≤ n) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    (hlist : ¬ ((∀ i < n, z i = 0) ∨
      ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)))) :
    ∃ i, i + 1 < n ∧ 0 < P {ω | shiftAmount c R z i ω ≠ 0} := by
  by_contra h
  push Not at h
  exact hlist (hR.list_of_inactive hn hc hz fun i hi => le_antisymm (h i hi) (zero_le))

/-- **Theorem 1.** -/
theorem AdmissibleReturns.undominated_iff [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hn : 3 ≤ n) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) :
    ¬ IsDominated P n c R (ageRule c R z) ↔
      (∀ i < n, z i = 0) ∨ ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)) := by
  constructor
  · intro h
    by_contra hlist
    obtain ⟨i, hi, h1⟩ := hR.exists_active hn hc hz hlist
    exact h (hR.dominated_of_active hc hz hi h1)
  · rintro (h | ⟨h1, h2⟩)
    · exact hR.cash_undominated (by omega) hc h
    · exact hR.cutoff_undominated (by omega) hc hz h1 h2

theorem glideShares_mem (hn : 0 < n) : ∀ i < n, 0 ≤ glideShares n i ∧ glideShares n i ≤ 1 := by
  intro i hi
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi.le
  have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [glideShares]
  exact ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith)⟩

theorem AdmissibleReturns.glide_dominated [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hn : 3 ≤ n) (hc : ∀ i < n, 0 < c i) :
    IsDominated P n c R (ageRule c R (glideShares n)) := by
  by_contra h
  have h1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rcases (hR.undominated_iff hn hc (glideShares_mem (by omega))).1 h with h2 | ⟨h2, -⟩
  · have h3 := h2 0 (by omega)
    rw [glideShares, div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · simp only [Nat.cast_zero, sub_zero] at h3; linarith
    · linarith
  · have h3 := h2 1 (by omega)
    rw [glideShares, div_eq_one_iff_eq h1.ne'] at h3
    simp only [Nat.cast_one] at h3
    linarith

theorem AdmissibleReturns.constant_dominated [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hn : 3 ≤ n) (hc : ∀ i < n, 0 < c i) {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) : IsDominated P n c R (ageRule c R (fun _ => s)) := by
  by_contra h
  rcases (hR.undominated_iff hn hc fun _ _ => ⟨h0.le, h1.le⟩).1 h with h2 | ⟨h2, -⟩
  · exact h0.ne' (h2 0 (by omega))
  · exact h1.ne (h2 0 (by omega))

theorem cutoffShare_two (hc : 0 < c 0) : cutoffShare P 2 c R = c 0 / (c 0 + c 1) := by
  have h : maxBalance P 2 c R = ENNReal.ofReal (c 0) := by simp [maxBalance]
  rw [cutoffShare, h]
  split_ifs with h1
  · exact absurd h1 ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_ofReal hc.le]

/-- **Theorem 3.** -/
theorem AdmissibleReturns.two_dates [IsProbabilityMeasure P] (hR : AdmissibleReturns P 2 R)
    (hc : ∀ i < 2, 0 < c i) (hz : ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1) :
    ¬ IsDominated P 2 c R (ageRule c R z) ↔
      z 1 * (c 0 + c 1) = z 0 * c 0 ∨ (z 0 = 1 ∧ c 0 / (c 0 + c 1) ≤ z 1) := by
  have h0 := hc 0 (by omega)
  have h1 := hc 1 (by omega)
  constructor
  · intro h
    have h2 : P {ω | shiftAmount c R z 0 ω ≠ 0} = 0 := by
      by_contra h3
      exact h (hR.dominated_of_active hc hz (by omega) (pos_iff_ne_zero.2 h3))
    obtain ⟨ω, -, h3, h4⟩ := (gap_of_inactive hc hR.positive hz (by omega) h2).exists
    have e : shiftGap c R z 0 ω = z 0 * c 0 - z 1 * (c 0 + c 1) := by
      simp [shiftGap, balance, wealth]
    rw [e] at h3 h4
    rcases (hz 0 (by omega)).2.eq_or_lt with h5 | h5
    · refine Or.inr ⟨h5, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      rw [h5] at h3
      linarith
    · exact Or.inl (by linarith [h4 h5])
  · rintro (h | ⟨h2, h3⟩)
    · exact hR.line_undominated hc hz h
    · refine hR.cutoff_undominated le_rfl hc hz (fun i hi => ?_) ?_
      · obtain rfl : i = 0 := by omega
        exact h2
      · rw [cutoffShare_two h0]; exact h3

end AgeBasedAllocationDominatedRegularSaver
