/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Defs
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected utility and dominance

The extended mean agrees with the integral of an integrable function, and it is `-∞` when only the
negative part has an infinite integral. If two almost surely positive, integrable wealths
`W` and `Z` have the same law and differ with positive probability, their mean `(W + Z) / 2`
dominates `W`. The last theorem proves this with a random weight, under the conditions stated there.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}

theorem extendedMean_of_integrable (hf : Integrable f P) :
    extendedMean P f = ((∫ ω, f ω ∂P : ℝ) : EReal) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤ := hf.lintegral_lt_top.ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤ := hf.neg.lintegral_lt_top.ne
  rw [extendedMean, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

theorem enorm_eq_parts (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal x + ENNReal.ofReal (-x) := by
  rw [Real.enorm_eq_ofReal_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (by linarith : -x ≤ 0), add_zero]
  · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]

theorem integrable_of_parts (hf : AEStronglyMeasurable f P)
    (h1 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤) (h2 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P ≠ ⊤) :
    Integrable f P := by
  refine ⟨hf, ?_⟩
  have h : ∫⁻ ω, ‖f ω‖ₑ ∂P =
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂P + ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P := by
    rw [← lintegral_add_left' hf.aemeasurable.ennreal_ofReal]
    exact lintegral_congr fun ω => enorm_eq_parts _
  rw [HasFiniteIntegral, h]
  exact ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩

/-- To compare extended means it is enough to treat an integrable left side, when its positive part
has a finite integral. -/
theorem extendedMean_le_of (hf : AEStronglyMeasurable f P)
    (hp : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ⊤)
    (h : Integrable f P → extendedMean P f ≤ extendedMean P g) :
    extendedMean P f ≤ extendedMean P g := by
  by_cases hi : Integrable f P
  · exact h hi
  · have h2 : ∫⁻ ω, ENNReal.ofReal (-f ω) ∂P = ⊤ := by
      by_contra h2
      exact hi (integrable_of_parts hf hp h2)
    rw [extendedMean, h2, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le

/-- A function above an integrable one is integrable if its positive part has a finite integral. -/
theorem integrable_of_le (hg : AEStronglyMeasurable g P)
    (hp : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≠ ⊤) (hf : Integrable f P)
    (hle : ∀ᵐ ω ∂P, f ω ≤ g ω) : Integrable g P := by
  refine integrable_of_parts hg hp (ne_top_of_le_ne_top hf.neg.lintegral_lt_top.ne ?_)
  refine lintegral_mono_ae ?_
  filter_upwards [hle] with ω h
  exact ENNReal.ofReal_le_ofReal (neg_le_neg h)

/-! ### Concave utilities on the positive half-line -/

variable {U : ℝ → ℝ}

/-- A nondecreasing concave utility grows at most linearly. -/
theorem utility_le (hm : MonotoneOn U (Set.Ioi 0)) (hU : ConcaveOn ℝ (Set.Ioi 0) U) {x : ℝ}
    (hx : 0 < x) : U x ≤ |U 1| + 2 * (U 1 - U (1 / 2)) * x := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  have h2 : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h3 : U (1 / 2) ≤ U 1 := hm h2 h1 (by norm_num)
  have h4 := le_abs_self (U 1)
  rcases le_or_gt x 1 with h | h
  · have h5 : U x ≤ U 1 := hm hx h1 h
    have h6 : 0 ≤ 2 * (U 1 - U (1 / 2)) * x := by
      have : 0 ≤ U 1 - U (1 / 2) := by linarith
      positivity
    linarith
  · have h5 := hU.slope_anti_adjacent h2 (hx : x ∈ Set.Ioi 0) (by norm_num) h
    rw [div_le_iff₀ (by linarith)] at h5
    have h6 : (U 1 - U (1 / 2)) / (1 - 1 / 2) = 2 * (U 1 - U (1 / 2)) := by ring
    rw [h6] at h5
    nlinarith

/-- A concave utility agrees on the positive half-line with a measurable function. -/
theorem exists_measurable_utility (hU : ConcaveOn ℝ (Set.Ioi 0) U) :
    ∃ V : ℝ → ℝ, Measurable V ∧ ∀ x, 0 < x → V x = U x := by
  classical
  refine ⟨(Set.Ioi 0).piecewise U 0, ?_, fun x hx => Set.piecewise_eq_of_mem _ _ _ hx⟩
  exact (hU.continuousOn isOpen_Ioi).measurable_piecewise continuousOn_const measurableSet_Ioi

theorem aestronglyMeasurable_utility (hU : ConcaveOn ℝ (Set.Ioi 0) U) {W : Ω → ℝ}
    (hW : AEStronglyMeasurable W P) (hp : ∀ᵐ ω ∂P, 0 < W ω) :
    AEStronglyMeasurable (fun ω => U (W ω)) P := by
  obtain ⟨V, hV, e⟩ := exists_measurable_utility hU
  refine (hV.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [hp] with ω h using e _ h

theorem lintegral_utility_ne_top [IsFiniteMeasure P] (hm : MonotoneOn U (Set.Ioi 0))
    (hU : ConcaveOn ℝ (Set.Ioi 0) U) {W : Ω → ℝ} (hW : Integrable W P)
    (hp : ∀ᵐ ω ∂P, 0 < W ω) : ∫⁻ ω, ENNReal.ofReal (U (W ω)) ∂P ≠ ⊤ := by
  have hi : Integrable (fun ω => |U 1| + 2 * (U 1 - U (1 / 2)) * W ω) P :=
    (integrable_const _).add (hW.const_mul _)
  refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne (lintegral_mono_ae ?_)
  filter_upwards [hp] with ω h
  exact ENNReal.ofReal_le_ofReal (utility_le hm hU h)

/-! ### Averaging with a second wealth of the same law -/

/-- Let `W`, `W'` and `Z` be almost surely positive, let `W` and `W'` be integrable, let `t` be
measurable with values in `[0, 1]`, and let `W' = (1 - t / 2) W + (t / 2) Z` almost surely. Suppose
that for every measurable `V` with `V(W)` integrable, `V(Z)` is integrable and the expectations of
`t V(Z)` and `t V(W)` agree. If with positive probability both `t ≠ 0` and `W ≠ Z`, then `W'`
dominates `W`. -/
theorem dominates_of_average [IsProbabilityMeasure P] {W W' Z t : Ω → ℝ} (hW : Integrable W P)
    (hW' : Integrable W' P) (hp : ∀ᵐ ω ∂P, 0 < W ω) (hp' : ∀ᵐ ω ∂P, 0 < W' ω)
    (hpZ : ∀ᵐ ω ∂P, 0 < Z ω) (ht : Measurable t) (ht01 : ∀ ω, 0 ≤ t ω ∧ t ω ≤ 1)
    (havg : ∀ᵐ ω ∂P, W' ω = (1 - t ω / 2) * W ω + t ω / 2 * Z ω)
    (hswap : ∀ V : ℝ → ℝ, Measurable V → Integrable (fun ω => V (W ω)) P →
      Integrable (fun ω => V (Z ω)) P ∧
        ∫ ω, t ω * V (Z ω) ∂P = ∫ ω, t ω * V (W ω) ∂P)
    (hstrict : 0 < P {ω | t ω ≠ 0 ∧ W ω ≠ Z ω}) :
    Dominates P W' W := by
  -- The averaged utility is integrable, has the mean of `U(W)` and lies below `U(W')`.
  have core : ∀ U : ℝ → ℝ, ConcaveOn ℝ (Set.Ioi 0) U → Integrable (fun ω => U (W ω)) P →
      Integrable (fun ω => (1 - t ω / 2) * U (W ω) + t ω / 2 * U (Z ω)) P ∧
        ∫ ω, (1 - t ω / 2) * U (W ω) + t ω / 2 * U (Z ω) ∂P = ∫ ω, U (W ω) ∂P ∧
        ∀ᵐ ω ∂P, (1 - t ω / 2) * U (W ω) + t ω / 2 * U (Z ω) ≤ U (W' ω) := by
    intro U hU hi
    obtain ⟨V, hV, e⟩ := exists_measurable_utility hU
    have eW : (fun ω => V (W ω)) =ᵐ[P] fun ω => U (W ω) := by
      filter_upwards [hp] with ω h using e _ h
    have eZ : (fun ω => V (Z ω)) =ᵐ[P] fun ω => U (Z ω) := by
      filter_upwards [hpZ] with ω h using e _ h
    obtain ⟨h1, h2⟩ := hswap V hV (hi.congr eW.symm)
    have hZ : Integrable (fun ω => U (Z ω)) P := h1.congr eZ
    have hb : ∀ᵐ ω ∂P, ‖t ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (ht01 ω).1]; exact (ht01 ω).2
    have i1 : Integrable (fun ω => t ω * U (W ω)) P :=
      hi.bdd_mul ht.aestronglyMeasurable hb
    have i2 : Integrable (fun ω => t ω * U (Z ω)) P :=
      hZ.bdd_mul ht.aestronglyMeasurable hb
    have h3 : ∫ ω, t ω * U (Z ω) ∂P = ∫ ω, t ω * U (W ω) ∂P := by
      rw [← integral_congr_ae (eZ.mono fun ω h => congrArg (t ω * ·) h),
        ← integral_congr_ae (eW.mono fun ω h => congrArg (t ω * ·) h)]
      exact h2
    have hform : (fun ω => (1 - t ω / 2) * U (W ω) + t ω / 2 * U (Z ω)) =
        fun ω => U (W ω) + 1 / 2 * (t ω * U (Z ω) - t ω * U (W ω)) := by
      funext ω; ring
    have i3 : Integrable (fun ω => 1 / 2 * (t ω * U (Z ω) - t ω * U (W ω))) P :=
      (i2.sub i1).const_mul _
    refine ⟨?_, ?_, ?_⟩
    · rw [hform]
      exact hi.add i3
    · rw [hform, integral_add hi i3, integral_const_mul, integral_sub i2 i1, h3]
      ring
    · filter_upwards [hp, hpZ, havg] with ω h4 h5 h6
      obtain ⟨h7, h8⟩ := ht01 ω
      have := hU.2 (h4 : W ω ∈ Set.Ioi 0) (h5 : Z ω ∈ Set.Ioi 0)
        (by linarith : 0 ≤ 1 - t ω / 2) (by linarith : 0 ≤ t ω / 2) (by ring)
      simp only [smul_eq_mul] at this
      rw [h6]
      exact this
  refine ⟨fun U hm hU => ?_, fun U hm hU hi hi' => ?_⟩
  · refine extendedMean_le_of (aestronglyMeasurable_utility hU hW.1 hp)
      (lintegral_utility_ne_top hm hU hW hp) fun hi => ?_
    obtain ⟨i, e, l⟩ := core U hU hi
    have hi' : Integrable (fun ω => U (W' ω)) P :=
      integrable_of_le (aestronglyMeasurable_utility hU hW'.1 hp')
        (lintegral_utility_ne_top hm hU hW' hp') i l
    rw [extendedMean_of_integrable hi, extendedMean_of_integrable hi', EReal.coe_le_coe_iff, ← e]
    exact integral_mono_ae i hi' l
  · obtain ⟨i, e, l⟩ := core U hU.concaveOn hi
    rw [← e]
    refine lt_of_le_of_ne (integral_mono_ae i hi' l) fun heq => ?_
    have hae := (integral_eq_iff_of_ae_le i hi' l).1 heq
    refine hstrict.ne' (measure_mono_null (t := {ω | ¬ (0 < W ω ∧ 0 < Z ω ∧
      W' ω = (1 - t ω / 2) * W ω + t ω / 2 * Z ω ∧
      (1 - t ω / 2) * U (W ω) + t ω / 2 * U (Z ω) = U (W' ω))}) ?_ ?_)
    · rintro ω ⟨h1, h2⟩ ⟨h4, h5, h6, h7⟩
      obtain ⟨h8, h9⟩ := ht01 ω
      have h10 : 0 < t ω := lt_of_le_of_ne h8 (Ne.symm h1)
      have := hU.2 (h4 : W ω ∈ Set.Ioi 0) (h5 : Z ω ∈ Set.Ioi 0) h2
        (by linarith : 0 < 1 - t ω / 2) (by linarith : 0 < t ω / 2) (by ring)
      simp only [smul_eq_mul] at this
      rw [← h6, h7] at this
      exact lt_irrefl _ this
    · rw [← ae_iff]
      filter_upwards [hp, hpZ, havg, hae] with ω a b c d using ⟨a, b, c, d⟩

end AgeBasedAllocationDominatedRegularSaver
