/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Main
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistribIndep

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions

1. A market that satisfies every hypothesis: independent returns equal to `1 / 2` or `2` with
   probability `1 / 2` each. It gives one witness for the hypotheses of each compared theorem.
2. For each of the 18 definitions and structures in `Defs.lean`, at least one statement that holds
   and one that fails.

Most tests use a market with one state (`Unit`) and a constant return, where every number can be
computed by hand.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver.Sanity

open MeasureTheory ProbabilityTheory AgeBasedAllocationDominatedRegularSaver
open scoped ENNReal

/-! ## 1. Witnesses for the hypotheses -/

/-- Independent returns equal to `1 / 2` or `2` with probability `1 / 2` each are admissible for
every number of dates, and they are exchangeable in the sense of Proposition 4. -/
theorem exists_two_point_returns.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (R : ℕ → Ω → ℝ), (∀ i, Measurable (R i)) ∧ iIndepFun R P ∧
        (∀ i, P {ω | R i ω = 1 / 2} = 1 / 2 ∧ P {ω | R i ω = 2} = 1 / 2) ∧
        (∀ n, AdmissibleReturns P n R) ∧ ∀ n, ExchangeableReturns P n R := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨Ω, mΩ, P, X, hXm, hXl, hXi, hP⟩ := exists_iid (ULift.{u} ℕ) μ
  let R : ℕ → Ω → ℝ := fun i => X ⟨i⟩
  have hRm : ∀ i, Measurable (R i) := fun i => hXm _
  have hRi : iIndepFun R P := hXi.precomp (g := ULift.up) ULift.up_injective
  have hmap : ∀ i, P.map (R i) = μ := fun i => (hXl ⟨i⟩).map_eq
  have hprob : ∀ i (s : Set ℝ), MeasurableSet s → P (R i ⁻¹' s) = μ s := by
    intro i s hs
    rw [← Measure.map_apply (hRm i) hs, hmap i]
  have hhalf : ∀ i, P {ω | R i ω = 1 / 2} = 1 / 2 := by
    intro i
    have h := hprob i {1 / 2} (measurableSet_singleton _)
    have h2 : μ {1 / 2} = 1 / 2 := by simp [μ]; norm_num
    exact h.trans h2
  have htwo : ∀ i, P {ω | R i ω = 2} = 1 / 2 := by
    intro i
    have h := hprob i {2} (measurableSet_singleton _)
    have h2 : μ {2} = 1 / 2 := by simp [μ]; norm_num
    exact h.trans h2
  have hval : ∀ i, ∀ᵐ ω ∂P, R i ω = 1 / 2 ∨ R i ω = 2 := by
    intro i
    have h := hprob i ({1 / 2, 2} : Set ℝ)ᶜ (Set.toFinite _).measurableSet.compl
    have h2 : μ ({1 / 2, 2} : Set ℝ)ᶜ = 0 := by simp [μ]
    rw [h2] at h
    rw [ae_iff]
    exact h
  have hpos : ∀ i, ∀ᵐ ω ∂P, 0 < R i ω := by
    intro i
    filter_upwards [hval i] with ω h
    rcases h with h | h <;> rw [h] <;> norm_num
  have hint : Integrable (R 0) P := by
    refine Integrable.of_bound (hRm 0).aestronglyMeasurable 2 ?_
    filter_upwards [hval 0] with ω h
    rcases h with h | h <;> rw [h] <;> norm_num
  have hmean : ∫ ω, R 0 ω ∂P = 5 / 4 := by
    have h1 : ∫ ω, R 0 ω ∂P = ∫ x, x ∂μ := by
      rw [← hmap 0, integral_map (hRm 0).aemeasurable (by fun_prop)]
    have hd : ∀ a : ℝ, Integrable (fun x : ℝ => x) ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := by
      intro a
      exact (integrable_dirac (by simp)).smul_measure (by simp)
    rw [h1, integral_add_measure (hd _) (hd _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  have hident : ∀ i j, IdentDistrib (R i) (R j) P P := fun i j =>
    ⟨(hRm i).aemeasurable, (hRm j).aemeasurable, (hmap i).trans (hmap j).symm⟩
  refine ⟨Ω, mΩ, P, hP, R, hRm, hRi, fun i => ⟨hhalf i, htwo i⟩, fun n => ?_, fun n => ?_⟩
  · refine ⟨fun i _ => hRm i, fun i _ => hpos i, hRi.precomp Fin.val_injective,
      fun i _ => hident i 0, hint, by rw [hmean]; norm_num, ?_, ?_⟩
    · refine lt_of_lt_of_le ?_ (measure_mono (s := {ω | R 0 ω = 1 / 2}) ?_)
      · rw [hhalf 0]; norm_num
      · intro ω h
        have h' : R 0 ω = 1 / 2 := h
        change R 0 ω < 1
        rw [h']; norm_num
    · intro a ha
      have key : ∀ x, P {ω | R 0 ω = x} ≠ 0 → x = a := by
        intro x hx
        by_contra hne
        apply hx
        refine measure_mono_null ?_ (ae_iff.1 ha)
        intro ω h1 h2
        exact hne (Eq.trans (Eq.symm h1) h2)
      have e1 := key (1 / 2) (by rw [hhalf 0]; norm_num)
      have e2 := key 2 (by rw [htwo 0]; norm_num)
      norm_num [← e1] at e2
  · refine ⟨fun i _ => hRm i, fun i _ => hpos i, fun σ => ?_, ?_, ?_⟩
    · exact (IdentDistrib.pi (X := fun i : Fin n => R (σ i).val) (Y := fun i : Fin n => R i.val)
        (fun i => hident _ _) (hRi.precomp (Fin.val_injective.comp σ.injective))
        (hRi.precomp Fin.val_injective)).map_eq
    · refine Integrable.of_bound ((hRm 0).pow_const n).aestronglyMeasurable (2 ^ n) ?_
      filter_upwards [hval 0] with ω h
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
      rcases h with h | h <;> rw [h] <;> norm_num
    · have h := (hRi.indepFun (show (0 : ℕ) ≠ 1 by norm_num)).measure_inter_preimage_eq_mul
        {1 / 2} {2} (measurableSet_singleton _) (measurableSet_singleton _)
      have h0 : P (R 0 ⁻¹' {1 / 2}) = 1 / 2 := hhalf 0
      have h1 : P (R 1 ⁻¹' {2}) = 1 / 2 := htwo 1
      rw [h0, h1] at h
      refine lt_of_lt_of_le ?_ (measure_mono (s := R 0 ⁻¹' {1 / 2} ∩ R 1 ⁻¹' {2}) ?_)
      · rw [h]; norm_num
      · rintro ω ⟨a, b⟩
        have a' : R 0 ω = 1 / 2 := a
        have b' : R 1 ω = 2 := b
        change R 0 ω ≠ R 1 ω
        rw [a', b']; norm_num

theorem age_rule_classification_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 3 ≤ n) (c : ℕ → ℝ) (_ : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ)
      (_ : AdmissibleReturns P n R), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, le_rfl, fun _ => 1, fun _ _ => one_pos, R, hA 3, trivial⟩

theorem ageRule_characterization_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (n : ℕ) (c : ℕ → ℝ)
      (_ : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ) (_ : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω) (z : ℕ → ℝ)
      (_ : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, 3, fun _ => 1, fun _ _ => one_pos, R, (hA 3).positive, fun _ => 1 / 2,
    fun _ _ => by norm_num, trivial⟩

theorem maxBalance_characterization_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 2 ≤ n) (c : ℕ → ℝ) (_ : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ)
      (_ : AdmissibleReturns P n R), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, by norm_num, fun _ => 1, fun _ _ => one_pos, R, hA 3, trivial⟩

theorem two_date_shift_dominates_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (c : ℕ → ℝ) (_ : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ)
      (_ : AdmissibleReturns P n R) (z : ℕ → ℝ) (_ : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
      (i : ℕ) (_ : i + 1 < n), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, fun _ => 1, fun _ _ => one_pos, R, hA 3, fun _ => 1 / 2,
    fun _ _ => by norm_num, 0, by norm_num, trivial⟩

theorem exists_active_shift_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 3 ≤ n) (c : ℕ → ℝ) (_ : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ)
      (_ : AdmissibleReturns P n R) (z : ℕ → ℝ) (_ : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
      (_ : ¬ ((∀ i < n, z i = 0) ∨
        ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)))), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  refine ⟨Ω, mΩ, P, hP, 3, le_rfl, fun _ => 1, fun _ _ => one_pos, R, hA 3, fun _ => 1 / 2,
    fun _ _ => by norm_num, ?_, trivial⟩
  rintro (h | h)
  · have := h 0 (by norm_num)
    norm_num at this
  · have := h.1 0 (by norm_num)
    norm_num at this

theorem glide_path_replacement_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 3 ≤ n) (R : ℕ → Ω → ℝ) (_ : AdmissibleReturns P n R), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, le_rfl, R, hA 3, trivial⟩

theorem constant_share_replacement_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 3 ≤ n) (R : ℕ → Ω → ℝ) (_ : AdmissibleReturns P n R)
      (s : ℝ) (_ : 0 < s) (_ : s < 1), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, le_rfl, R, hA 3, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem glide_path_variance_example_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (R : ℕ → Ω → ℝ) (_ : ∀ i < 3, Measurable (R i))
      (_ : iIndepFun (fun (i : Fin 3) => R i.val) P)
      (_ : ∀ i < 3, P {ω | R i ω = 1 / 2} = 1 / 2 ∧ P {ω | R i ω = 2} = 1 / 2), True := by
  obtain ⟨Ω, mΩ, P, hP, R, hm, hi, hl, -, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, R, fun i _ => hm i, hi.precomp Fin.val_injective, fun i _ => hl i, trivial⟩

theorem two_date_classification_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (c : ℕ → ℝ) (_ : ∀ i < 2, 0 < c i) (R : ℕ → Ω → ℝ) (_ : AdmissibleReturns P 2 R)
      (z : ℕ → ℝ) (_ : ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, fun _ => 1, fun _ _ => one_pos, R, hA 2, fun _ => 1 / 2,
    fun _ _ => by norm_num, trivial⟩

theorem three_dates_needed_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (R : ℕ → Ω → ℝ) (_ : AdmissibleReturns P 2 R), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, hA, -⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, R, hA 2, trivial⟩

theorem exchangeable_returns_replacements_witness.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (n : ℕ) (_ : 3 ≤ n) (R : ℕ → Ω → ℝ) (_ : ExchangeableReturns P n R), True := by
  obtain ⟨Ω, mΩ, P, hP, R, -, -, -, -, hE⟩ := exists_two_point_returns.{u}
  exact ⟨Ω, mΩ, P, hP, 3, le_rfl, R, hE 3, trivial⟩

/-! ## 2. Tests of the definitions

In these tests the deposits are `1`. "Return 2" means that the stock doubles at every date. -/

/-- Return 2, one dollar in the stock at each date: `1 + 1 = 2`, then `3 + 1 = 4`. -/
theorem wealth_holds :
    wealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 2 () = 4 := by
  norm_num [wealth]

/-- The same wealth is more than the two deposits. -/
theorem wealth_fails :
    wealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 2 () ≠ 2 := by
  norm_num [wealth]

/-- The balance at the second date contains the new deposit: `2 + 1 = 3`. -/
theorem balance_holds :
    balance (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 1 () = 3 := by
  norm_num [balance, wealth]

/-- The balance is not the wealth before the deposit. -/
theorem balance_fails :
    balance (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 1 () ≠
      wealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 1 () := by
  norm_num [balance, wealth]

/-- Holding one dollar of stock at each of two dates is feasible when the return is 2. -/
theorem feasible_holds :
    Feasible (Measure.dirac ()) 2 (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) := by
  intro i hi
  refine ⟨⟨fun _ => 1, measurable_const, fun _ => rfl⟩, Filter.Eventually.of_forall fun ω => ?_⟩
  interval_cases i <;> norm_num [balance, wealth]

/-- Borrowing is not feasible: two dollars of stock from a balance of one. -/
theorem feasible_fails_borrowing :
    ¬ Feasible (Measure.dirac ()) 1 (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 2) := by
  intro h
  have h1 := (h 0 one_pos).2
  rw [ae_dirac_eq, Filter.eventually_pure] at h1
  norm_num [balance, wealth] at h1

/-- A short sale is not feasible. -/
theorem feasible_fails_short_sale :
    ¬ Feasible (Measure.dirac ()) 1 (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => -1) := by
  intro h
  have h1 := (h 0 one_pos).2
  rw [ae_dirac_eq, Filter.eventually_pure] at h1
  norm_num [balance, wealth] at h1

/-- A policy that sees the return before it is realized is not feasible: with two states it holds
the stock only in the state where the stock rises. -/
theorem feasible_fails_foresight :
    ¬ Feasible (Measure.dirac true) 1 (fun _ => 1) (fun _ (b : Bool) => if b then 2 else 1 / 2)
      (fun _ b => if b then 1 else 0) := by
  intro h
  obtain ⟨φ, -, hφ⟩ := (h 0 one_pos).1
  have h1 := hφ true
  have h2 := hφ false
  rw [Subsingleton.elim (fun j : Fin 0 => if true then (2 : ℝ) else 1 / 2)
    (fun j : Fin 0 => if false then (2 : ℝ) else 1 / 2)] at h1
  rw [← h2] at h1
  norm_num at h1

/-- The extended mean of a constant under a probability measure is that constant. -/
theorem extendedMean_holds (a : ℝ) :
    extendedMean (Measure.dirac ()) (fun _ => a) = (a : EReal) := by
  rcases le_total 0 a with h | h
  · simp [extendedMean, h]
  · simp [extendedMean, h]

/-- An infinite negative part gives the value `-∞`. -/
theorem extendedMean_holds_bot :
    extendedMean (Measure.count : Measure ℕ) (fun _ => -1) = ⊥ := by
  simp [extendedMean]

/-- The extended mean keeps the sign. -/
theorem extendedMean_fails :
    extendedMean (Measure.dirac ()) (fun _ => -1) ≠ 1 := by
  rw [extendedMean_holds (-1)]
  intro h
  have h' : ((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) := by simpa using h
  rw [EReal.coe_eq_coe_iff] at h'
  norm_num at h'

/-- Two dollars for sure are better than one dollar for sure. -/
theorem dominates_holds :
    Dominates (Measure.dirac ()) (fun _ => 2) (fun _ => 1) := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  have h2 : (2 : ℝ) ∈ Set.Ioi (0 : ℝ) := two_pos
  refine ⟨fun U hU _ => ?_, fun U hU _ _ _ => ?_⟩
  · rw [extendedMean_holds, extendedMean_holds, EReal.coe_le_coe_iff]
    exact hU h1 h2 one_le_two
  · rw [integral_dirac, integral_dirac]
    exact hU h1 h2 one_lt_two

/-- No final wealth is better than itself, because the gain has to be strict. -/
theorem dominates_fails :
    ¬ Dominates (Measure.dirac ()) (fun _ => 1) (fun _ => 1) := by
  intro h
  exact lt_irrefl _ (h.2 Real.log Real.strictMonoOn_log strictConcaveOn_log_Ioi
    (integrable_const _) (integrable_const _))

/-- If the stock doubles for sure, holding only cash is dominated. -/
theorem isDominated_holds :
    IsDominated (Measure.dirac ()) 1 (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 0) := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨fun _ => 1, measurable_const, fun _ => rfl⟩, Filter.Eventually.of_forall fun ω => ?_⟩
    interval_cases i
    norm_num [balance, wealth]
  · have e1 : wealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 1) 1 = fun _ => 2 := by
      funext ω
      norm_num [wealth]
    have e2 : wealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ => 0) 1 = fun _ => 1 := by
      funext ω
      norm_num [wealth]
    rw [e1, e2]
    exact dominates_holds

/-- If the stock pays the same as cash, every policy has the same final wealth, so holding only
cash is not dominated. -/
theorem isDominated_fails :
    ¬ IsDominated (Measure.dirac ()) 1 (fun _ => 1) (fun _ (_ : Unit) => 1) (fun _ _ => 0) := by
  rintro ⟨X, -, h⟩
  have e : ∀ Y : ℕ → Unit → ℝ,
      wealth (fun _ => 1) (fun _ (_ : Unit) => 1) Y 1 = fun _ => 1 := by
    intro Y
    funext ω
    norm_num [wealth]
  rw [e, e] at h
  exact dominates_fails h

/-- The two-point returns are admissible for three dates. -/
theorem admissibleReturns_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (R : ℕ → Ω → ℝ),
      AdmissibleReturns P 3 R := by
  obtain ⟨Ω, mΩ, P, -, R, -, -, -, hA, -⟩ := exists_two_point_returns.{0}
  exact ⟨Ω, mΩ, P, R, hA 3⟩

/-- A stock that doubles for sure is not admissible: it can never lose. -/
theorem admissibleReturns_fails :
    ¬ AdmissibleReturns (Measure.dirac ()) 3 (fun _ (_ : Unit) => 2) := by
  intro h
  have h1 := h.loss_possible
  norm_num at h1

/-- The two-point returns are exchangeable in the sense of Proposition 4. -/
theorem exchangeableReturns_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (R : ℕ → Ω → ℝ),
      ExchangeableReturns P 3 R := by
  obtain ⟨Ω, mΩ, P, -, R, -, -, -, -, hE⟩ := exists_two_point_returns.{0}
  exact ⟨Ω, mΩ, P, R, hE 3⟩

/-- Returns that are always equal to each other are excluded. -/
theorem exchangeableReturns_fails :
    ¬ ExchangeableReturns (Measure.dirac ()) 3 (fun _ (_ : Unit) => 2) := by
  intro h
  have h1 := h.not_tied
  norm_num at h1

/-- Half of each balance in a stock with return 2: `3 / 2`, then `5 / 2 + 5 / 4 = 15 / 4`. -/
theorem feedbackWealth_holds :
    feedbackWealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ B => B / 2) 2 () = 15 / 4 := by
  norm_num [feedbackWealth]

/-- The rule sees the current balance, which has grown, and not only the deposits. -/
theorem feedbackWealth_fails :
    feedbackWealth (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ B => B / 2) 2 () ≠ 3 := by
  norm_num [feedbackWealth]

/-- The same policy holds half of the balance `5 / 2` at the second date. -/
theorem feedbackPolicy_holds :
    feedbackPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ B => B / 2) 1 () = 5 / 4 := by
  norm_num [feedbackPolicy, feedbackWealth]

/-- It does not hold half of the deposit. -/
theorem feedbackPolicy_fails :
    feedbackPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ _ B => B / 2) 1 () ≠ 1 / 2 := by
  norm_num [feedbackPolicy, feedbackWealth]

/-- The age-based rule with shares `1` and `1 / 2` holds half of the balance `2 + 1` at the second
date. -/
theorem ageRule_holds :
    ageRule (fun _ => 1) (fun _ (_ : Unit) => 2) (fun j => if j = 0 then 1 else 1 / 2) 1 () =
      3 / 2 := by
  norm_num [ageRule, feedbackPolicy, feedbackWealth]

/-- It does not keep its first share. -/
theorem ageRule_fails :
    ageRule (fun _ => 1) (fun _ (_ : Unit) => 2) (fun j => if j = 0 then 1 else 1 / 2) 1 () ≠
      3 := by
  norm_num [ageRule, feedbackPolicy, feedbackWealth]

/-- The linear glide path over four dates holds `3 / 4` at the second date. -/
theorem glideShares_holds : glideShares 4 1 = 3 / 4 := by
  norm_num [glideShares]

/-- It starts with everything in the stock, not with nothing. -/
theorem glideShares_fails : glideShares 4 0 ≠ 0 := by
  norm_num [glideShares]

/-- The glide path over three dates, return 2: `B_2 = 3`, so `k = (2 / 3) 3 - (1 / 3) 4 = 2 / 3`. -/
theorem shiftGap_holds :
    shiftGap (fun _ => 1) (fun _ (_ : Unit) => 2) (glideShares 3) 1 () = 2 / 3 := by
  norm_num [shiftGap, balance, wealth, ageRule, feedbackPolicy, feedbackWealth, glideShares]

/-- For a constant share `1 / 2` at the first date, `k = 1 / 2 - 1` is negative. -/
theorem shiftGap_fails :
    ¬ 0 ≤ shiftGap (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 () := by
  norm_num [shiftGap, balance, wealth, ageRule, feedbackPolicy, feedbackWealth]

/-- For the glide path, `e = k / 2 = 1 / 3`: dollars leave the stock at the second date. -/
theorem shiftAmount_holds :
    shiftAmount (fun _ => 1) (fun _ (_ : Unit) => 2) (glideShares 3) 1 () = 1 / 3 := by
  rw [shiftAmount, shiftGap_holds]
  norm_num

/-- For the constant share `1 / 2`, `e = -min (1 / 4) (1 / 2) = -1 / 4`. -/
theorem shiftAmount_holds_negative :
    shiftAmount (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 () = -1 / 4 := by
  norm_num [shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy, feedbackWealth]

/-- For the share `9 / 10` the room below the balance binds: `e = -min (9 / 20) (1 / 10)`, which is
not `k / 2`. -/
theorem shiftAmount_fails :
    shiftAmount (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 9 / 10) 0 () ≠ -9 / 20 := by
  norm_num [shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy, feedbackWealth]

/-- The shifted policy for the constant share `1 / 2` with return 2 holds `1 / 2 + 1 / 4` at the
first date. -/
theorem shiftPolicy_holds_first :
    shiftPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 0 () = 3 / 4 := by
  norm_num [shiftPolicy, shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy,
    feedbackWealth]

/-- At the second date it holds `(1 / 2) (5 / 2) - 1 / 4 = 1`, where `5 / 2` is the balance of the
original rule. -/
theorem shiftPolicy_holds_second :
    shiftPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 1 () = 1 := by
  norm_num [shiftPolicy, shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy,
    feedbackWealth]

/-- At the third date it holds half of its own balance `7 / 4 + 1 + 1 + 1 = 19 / 4`. -/
theorem shiftPolicy_holds_third :
    shiftPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 2 () = 19 / 8 := by
  norm_num [shiftPolicy, shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy,
    feedbackWealth]

/-- It differs from the original rule at the first date. -/
theorem shiftPolicy_fails :
    shiftPolicy (fun _ => 1) (fun _ (_ : Unit) => 2) (fun _ => 1 / 2) 0 0 () ≠ 1 / 2 := by
  norm_num [shiftPolicy, shiftAmount, shiftGap, balance, wealth, ageRule, feedbackPolicy,
    feedbackWealth]

/-- The supremum of a constant return 2 is 2. -/
theorem returnSup_holds :
    returnSup (Measure.dirac ()) (fun _ (_ : Unit) => 2) = 2 := by
  have h : (Measure.dirac () : Measure Unit) ≠ 0 := IsProbabilityMeasure.ne_zero _
  rw [returnSup, essSup_const _ h]
  norm_num

/-- An unbounded return has supremum `∞`. -/
theorem returnSup_holds_top :
    returnSup (Measure.count : Measure ℕ) (fun _ k => (k : ℝ)) = ⊤ := by
  simp only [returnSup, ENNReal.ofReal_natCast, essSup_count]
  exact ENNReal.iSup_natCast

/-- The supremum is not the cash return. -/
theorem returnSup_fails :
    returnSup (Measure.dirac ()) (fun _ (_ : Unit) => 2) ≠ 1 := by
  rw [returnSup_holds]
  norm_num

/-- Three unit deposits and supremum 2: `b = 2 + 1 = 3`. -/
theorem maxBalance_holds :
    maxBalance (Measure.dirac ()) 3 (fun _ => 1) (fun _ (_ : Unit) => 2) = 3 := by
  rw [maxBalance, returnSup_holds]
  norm_num [Finset.sum_range_succ]

/-- The deposit of the last date is not counted. -/
theorem maxBalance_fails :
    maxBalance (Measure.dirac ()) 3 (fun _ => 1) (fun _ (_ : Unit) => 2) ≠ 7 := by
  rw [maxBalance_holds]
  norm_num

/-- With `b = 3` and a last deposit of `1` the cutoff is `3 / 4`. -/
theorem cutoffShare_holds :
    cutoffShare (Measure.dirac ()) 3 (fun _ => 1) (fun _ (_ : Unit) => 2) = 3 / 4 := by
  rw [cutoffShare, maxBalance_holds]
  norm_num

/-- For an unbounded return the cutoff is `1`. -/
theorem cutoffShare_holds_top :
    cutoffShare (Measure.count : Measure ℕ) 3 (fun _ => 1) (fun _ k => (k : ℝ)) = 1 := by
  have h : maxBalance (Measure.count : Measure ℕ) 3 (fun _ => 1) (fun _ k => (k : ℝ)) = ⊤ := by
    rw [maxBalance, returnSup_holds_top]
    norm_num [Finset.sum_range_succ]
  rw [cutoffShare, h]
  simp

/-- For a bounded return the cutoff is below `1`. -/
theorem cutoffShare_fails :
    cutoffShare (Measure.dirac ()) 3 (fun _ => 1) (fun _ (_ : Unit) => 2) ≠ 1 := by
  rw [cutoffShare_holds]
  norm_num

end AgeBasedAllocationDominatedRegularSaver.Sanity
