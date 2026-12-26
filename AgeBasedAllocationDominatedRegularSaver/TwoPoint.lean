/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-point return

Expectations under a return equal to `1 / 2` or `2` with probability `1 / 2` each, and the proof
that independent copies of it are admissible returns.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}

/-- The expectation of a function of the two-point return. -/
theorem two_point_mean (hY : Measurable Y) (h1 : P {ω | Y ω = 1 / 2} = 1 / 2)
    (h2 : P {ω | Y ω = 2} = 1 / 2) (f : ℝ → ℝ) :
    Integrable (fun ω => f (Y ω)) P ∧ ∫ ω, f (Y ω) ∂P = (f (1 / 2) + f 2) / 2 := by
  have mA : MeasurableSet {ω | Y ω = 1 / 2} := hY (measurableSet_singleton _)
  have mB : MeasurableSet {ω | Y ω = 2} := hY (measurableSet_singleton _)
  have hdis : Disjoint {ω | Y ω = 1 / 2} {ω | Y ω = 2} := by
    rw [Set.disjoint_left]
    intro ω h3 h4
    have h5 : Y ω = 1 / 2 := h3
    have h6 : Y ω = 2 := h4
    linarith
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | Y ω = 1 / 2} ∪ {ω | Y ω = 2} := by
    refine (mem_ae_iff_prob_eq_one (mA.union mB)).2 ?_
    rw [measure_union hdis mB, h1, h2, one_div, ENNReal.inv_two_add_inv_two]
  have e : (fun ω => f (Y ω)) =ᵐ[P] fun ω => {ω | Y ω = 1 / 2}.indicator (fun _ => f (1 / 2)) ω +
      {ω | Y ω = 2}.indicator (fun _ => f 2) ω := by
    filter_upwards [hae] with ω h
    rcases h with h | h
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.disjoint_left.1 hdis h), add_zero,
        show Y ω = 1 / 2 from h]
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.disjoint_right.1 hdis h), zero_add,
        show Y ω = 2 from h]
  have i1 : Integrable ({ω | Y ω = 1 / 2}.indicator (fun _ => f (1 / 2))) P :=
    (integrable_const _).indicator mA
  have i2 : Integrable ({ω | Y ω = 2}.indicator (fun _ => f 2)) P :=
    (integrable_const _).indicator mB
  refine ⟨(integrable_congr e).2 (i1.add i2), ?_⟩
  rw [integral_congr_ae e, integral_add i1 i2, integral_indicator_const _ mA,
    integral_indicator_const _ mB, measureReal_def, measureReal_def, h1, h2]
  norm_num
  ring

theorem two_point_identDistrib {Y' : Ω → ℝ} (hY : Measurable Y)
    (h1 : P {ω | Y ω = 1 / 2} = 1 / 2) (h2 : P {ω | Y ω = 2} = 1 / 2) (hY' : Measurable Y')
    (h1' : P {ω | Y' ω = 1 / 2} = 1 / 2) (h2' : P {ω | Y' ω = 2} = 1 / 2) :
    IdentDistrib Y Y' P P := by
  refine ⟨hY.aemeasurable, hY'.aemeasurable, Measure.ext fun S hS => ?_⟩
  have key : ∀ {V : Ω → ℝ}, Measurable V → P {ω | V ω = 1 / 2} = 1 / 2 →
      P {ω | V ω = 2} = 1 / 2 → P.real (V ⁻¹' S) =
        (S.indicator (fun _ => (1 : ℝ)) (1 / 2) + S.indicator (fun _ => (1 : ℝ)) 2) / 2 := by
    intro V hV h3 h4
    rw [← (two_point_mean hV h3 h4 (S.indicator fun _ => (1 : ℝ))).2]
    have h5 : ∫ ω, (V ⁻¹' S).indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (V ⁻¹' S) := by
      rw [integral_indicator_const _ (hV hS), smul_eq_mul, mul_one]
    rw [← h5]
    rfl
  rw [Measure.map_apply hY hS, Measure.map_apply hY' hS]
  have h3 := (key hY h1 h2).trans (key hY' h1' h2').symm
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h3

/-- Independent copies of the two-point return are admissible. -/
theorem two_point_admissible {n : ℕ} (hn : 0 < n) {R : ℕ → Ω → ℝ}
    (hmeas : ∀ i < n, Measurable (R i)) (hindep : iIndepFun (fun (i : Fin n) => R i.val) P)
    (hlaw : ∀ i < n, P {ω | R i ω = 1 / 2} = 1 / 2 ∧ P {ω | R i ω = 2} = 1 / 2) :
    AdmissibleReturns P n R := by
  obtain ⟨h1, h2⟩ := hlaw 0 hn
  have hmean := fun f => two_point_mean (hmeas 0 hn) h1 h2 f
  refine
    { measurable := hmeas
      positive := fun i hi => ?_
      independent := hindep
      identical := fun i hi => two_point_identDistrib (hmeas i hi) (hlaw i hi).1 (hlaw i hi).2
        (hmeas 0 hn) h1 h2
      integrable := (hmean id).1
      one_lt_mean := ?_
      loss_possible := ?_
      not_constant := fun a h => ?_ }
  · have mP : MeasurableSet {ω | 0 < R i ω} := measurableSet_lt measurable_const (hmeas i hi)
    have h3 := (two_point_mean (hmeas i hi) (hlaw i hi).1 (hlaw i hi).2
      ((Set.Ioi 0).indicator fun _ => (1 : ℝ))).2
    have h4 : ∫ ω, {ω | 0 < R i ω}.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real {ω | 0 < R i ω} := by
      rw [integral_indicator_const _ mP, smul_eq_mul, mul_one]
    have h5 : P.real {ω | 0 < R i ω} = 1 := by
      rw [← h4]
      refine Eq.trans ?_ (h3.trans ?_)
      · rfl
      · rw [Set.indicator_of_mem (by norm_num), Set.indicator_of_mem (by norm_num)]; norm_num
    rw [measureReal_def] at h5
    exact (mem_ae_iff_prob_eq_one mP).2 ((ENNReal.toReal_eq_one_iff _).1 h5)
  · have h3 := (hmean id).2
    simp only [id] at h3
    rw [h3]; norm_num
  · refine lt_of_lt_of_le ?_ (measure_mono (μ := P) (s := {ω | R 0 ω = 1 / 2}) fun ω h => ?_)
    · rw [h1]; norm_num
    · change R 0 ω < 1
      rw [show R 0 ω = 1 / 2 from h]; norm_num
  · have h3 := (hmean fun x => (x - a) ^ 2).2
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))
      (by filter_upwards [h] with ω h4; rw [h4]; ring), integral_zero] at h3
    nlinarith [sq_nonneg (1 / 2 - a), sq_nonneg (2 - a), sq_nonneg (a - 5 / 4)]

end AgeBasedAllocationDominatedRegularSaver
