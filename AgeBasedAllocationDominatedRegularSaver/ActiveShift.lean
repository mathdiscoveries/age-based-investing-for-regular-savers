/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.MaxBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rules without an active shift

Let `n ≥ 3`, let the deposits be positive, let the returns be admissible and take an age-based rule
with shares in `[0, 1]`. If no shift of the rule is active with positive probability, the rule is
all cash, or it is all stock before the last date with a last share at least the cutoff.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ}
  {z : ℕ → ℝ} {n : ℕ}

theorem AdmissibleReturns.not_const (hR : AdmissibleReturns P n R) {i : ℕ} (hi : i < n) (a : ℝ) :
    ¬ ∀ᵐ ω ∂P, R i ω = a := fun h =>
  hR.not_constant a ((hR.identical i hi).ae_snd (p := fun y => y = a) (measurableSet_singleton a) h)

/-- The balance after a date with a positive stock share is not constant. -/
theorem AdmissibleReturns.balance_not_const [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    {i : ℕ} (hi : i + 1 < n) (hzi : 0 < z i) (a : ℝ) :
    ¬ ∀ᵐ ω ∂P, balance c R (ageRule c R z) (i + 1) ω = a := by
  intro h
  have hi' : i < n := by omega
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  have hpast : IsPast R i (balance c R (ageRule c R z) i) :=
    (hX.wealth_isPast hi'.le).add (IsPast.const _)
  have hind : IndepFun (balance c R (ageRule c R z) i) (R i) P :=
    indepFun_of_dates hR.measurable hR.independent (S := Set.Iio i) (T := {i})
      (fun j hj => lt_trans hj hi') (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact hi')
      (fun j hj hj' => by
        rw [Set.mem_singleton_iff.1 hj'] at hj; exact absurd hj (lt_irrefl i))
      hpast.dependsOnDates (dependsOnDates_coord i)
  obtain ⟨x, hx, h1⟩ := exists_section (hpast.measurable fun j hj => hR.measurable j (by omega))
    (hR.measurable i hi') hind
    (S := {p : ℝ × ℝ | p.1 * (1 + z i * (p.2 - 1)) + c (i + 1) = a})
    (measurableSet_eq_fun (by fun_prop) measurable_const)
    (by
      filter_upwards [h] with ω h2
      rw [balance_eq, wealth_ageRule_succ] at h2
      exact h2)
    (A := Set.Ioi 0) measurableSet_Ioi
    (by
      filter_upwards [hX.wealth_nonneg hc hR.positive hi'.le] with ω h2
      change 0 < balance c R (ageRule c R z) i ω
      rw [balance_eq]
      linarith [hc i hi'])
  refine hR.not_const hi' (((a - c (i + 1)) / x - 1) / z i + 1) ?_
  filter_upwards [h1] with ω h2
  have h3 : x * (1 + z i * (R i ω - 1)) + c (i + 1) = a := h2
  have hx' : x ≠ 0 := ne_of_gt hx
  rw [← h3]
  field_simp
  ring

/-- The sign of the gap `k` when the shift is not active. -/
theorem gap_of_inactive (hc : ∀ i < n, 0 < c i) (hR : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (hi : i + 1 < n)
    (h : P {ω | shiftAmount c R z i ω ≠ 0} = 0) :
    ∀ᵐ ω ∂P, 0 < balance c R (ageRule c R z) i ω ∧ shiftGap c R z i ω ≤ 0 ∧
      (z i < 1 → shiftGap c R z i ω = 0) := by
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR hz
  have h' : ∀ᵐ ω ∂P, shiftAmount c R z i ω = 0 := by rw [ae_iff]; exact h
  filter_upwards [hX.wealth_nonneg hc hR (show i ≤ n by omega), h'] with ω h1 h2
  have hB : 0 < balance c R (ageRule c R z) i ω := by
    rw [balance_eq]; linarith [hc i (by omega)]
  refine ⟨hB, ?_⟩
  rw [shiftAmount] at h2
  split_ifs at h2 with h3
  · have h4 : shiftGap c R z i ω = 0 := by linarith
    exact ⟨h4.le, fun _ => h4⟩
  · push Not at h3
    refine ⟨h3.le, fun h4 => ?_⟩
    have h5 : 0 < min (-shiftGap c R z i ω / 2) ((1 - z i) * balance c R (ageRule c R z) i ω) :=
      lt_min (by linarith) (mul_pos (by linarith) hB)
    linarith

omit [MeasurableSpace Ω] in
/-- The balance at date `k` depends only on the shares before date `k`. -/
theorem balance_congr_shares {z' : ℕ → ℝ} (k : ℕ) (h : ∀ j < k, z j = z' j) (ω : Ω) :
    balance c R (ageRule c R z) k ω = balance c R (ageRule c R z') k ω := by
  rw [balance_eq, balance_eq]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wealth_ageRule_succ, wealth_ageRule_succ, ih fun j hj => h j (by omega), h k (by omega)]

theorem cutoffShare_le_one (hc : 0 < c (n - 1)) : cutoffShare P n c R ≤ 1 := by
  rw [cutoffShare]
  split_ifs with h
  · exact le_rfl
  · have := ENNReal.toReal_nonneg (a := maxBalance P n c R)
    rw [div_le_one (by linarith)]
    linarith

/-- **Theorem 1, "only if", in terms of the shift.** -/
theorem AdmissibleReturns.list_of_inactive [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hn : 3 ≤ n) (hc : ∀ i < n, 0 < c i)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ i, i + 1 < n → P {ω | shiftAmount c R z i ω ≠ 0} = 0) :
    (∀ i < n, z i = 0) ∨ ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)) := by
  have hgap := fun i (hi : i + 1 < n) => gap_of_inactive hc hR.positive hz hi (h i hi)
  rcases (hz 0 (by omega)).1.eq_or_lt with h0 | h0
  · -- a rule that starts with cash stays in cash
    left
    intro i
    induction i with
    | zero => intro _; exact h0.symm
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨ω, hB, -, h3⟩ := (hgap i hi).exists
      have h4 := h3 (by rw [h1]; exact one_pos)
      rw [shiftGap, h1] at h4
      have h5 : 0 < balance c R (ageRule c R z) i ω + c (i + 1) := by linarith [hc (i + 1) hi]
      have h6 : z (i + 1) * (balance c R (ageRule c R z) i ω + c (i + 1)) = 0 := by linarith
      exact (mul_eq_zero.1 h6).resolve_right h5.ne'
  · right
    -- all shares are positive
    have hpos : ∀ i < n, 0 < z i := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        obtain ⟨ω, hB, h2, -⟩ := (hgap i hi).exists
        rw [shiftGap] at h2
        have h5 : 0 < balance c R (ageRule c R z) i ω + c (i + 1) := by linarith [hc (i + 1) hi]
        have h6 : 0 < z (i + 1) * (balance c R (ageRule c R z) i ω + c (i + 1)) := by
          linarith [mul_pos h1 hB]
        exact (pos_iff_pos_of_mul_pos h6).2 h5
    -- the shares at the middle dates are 1
    have hmid : ∀ i, i + 2 < n → z (i + 1) = 1 := by
      intro i hi
      by_contra hne
      have hlt : z (i + 1) < 1 := lt_of_le_of_ne (hz (i + 1) (by omega)).2 hne
      have h1 : ∀ᵐ ω ∂P, (z (i + 1) - z (i + 2)) * balance c R (ageRule c R z) (i + 1) ω =
          z (i + 2) * c (i + 2) := by
        filter_upwards [hgap (i + 1) hi] with ω h2
        have h3 := h2.2.2 hlt
        rw [shiftGap] at h3
        linarith
      rcases eq_or_ne (z (i + 1) - z (i + 2)) 0 with h2 | h2
      · obtain ⟨ω, h3⟩ := h1.exists
        rw [h2, zero_mul] at h3
        exact (mul_pos (hpos (i + 2) hi) (hc (i + 2) hi)).ne h3
      · refine hR.balance_not_const hc hz (i := i) (by omega) (hpos i (by omega))
          (z (i + 2) * c (i + 2) / (z (i + 1) - z (i + 2))) ?_
        filter_upwards [h1] with ω h3
        rw [eq_div_iff h2, mul_comm]
        exact h3
    -- so is the first one
    have hone : z 0 = 1 := by
      by_contra hne
      have hlt : z 0 < 1 := lt_of_le_of_ne (hz 0 (by omega)).2 hne
      obtain ⟨ω, -, -, h2⟩ := (hgap 0 (by omega)).exists
      have h3 := h2 hlt
      have h4 : z (0 + 1) = 1 := hmid 0 (by omega)
      rw [shiftGap, h4] at h3
      have h5 : balance c R (ageRule c R z) 0 ω = c 0 := by simp [balance, wealth]
      rw [h5] at h3
      have h6 := hc 0 (by omega)
      have h7 := hc (0 + 1) (by omega)
      nlinarith
    have hall : ∀ i < n - 1, z i = 1 := by
      intro i hi
      rcases i with _ | i
      · exact hone
      · exact hmid i (by omega)
    refine ⟨hall, ?_⟩
    have hcn := hc (n - 1) (by omega)
    obtain ⟨hz0, hz1⟩ := hz (n - 1) (by omega)
    rcases hz1.eq_or_lt with h1 | h1
    · rw [h1]; exact cutoffShare_le_one hcn
    -- the cutoff
    have h2 : ∀ᵐ ω ∂P, ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) (n - 2) ω) ≤
        ENNReal.ofReal (z (n - 1) * c (n - 1) / (1 - z (n - 1))) := by
      filter_upwards [hgap (n - 2) (by omega)] with ω h3
      have h4 := h3.2.1
      rw [shiftGap, hall (n - 2) (by omega), show n - 2 + 1 = n - 1 by omega,
        balance_congr_shares (z' := fun _ => 1) (n - 2) fun j hj => hall j (by omega)] at h4
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h3 := essSup_le_of_ae_le _ h2
    rw [hR.essSup_balance hc (n - 2) (by omega), ← maxBalance_eq (P := P) (R := R) (by omega)] at h3
    have h4 : maxBalance P n c R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
    have h5 : (maxBalance P n c R).toReal ≤ z (n - 1) * c (n - 1) / (1 - z (n - 1)) :=
      ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (mul_nonneg hz0 hcn.le) (by linarith)) h3
    have h6 := ENNReal.toReal_nonneg (a := maxBalance P n c R)
    rw [cutoffShare]
    split_ifs with h7
    · exact absurd h7 h4
    rw [div_le_iff₀ (by linarith)]
    rw [le_div_iff₀ (by linarith)] at h5
    nlinarith

end AgeBasedAllocationDominatedRegularSaver
