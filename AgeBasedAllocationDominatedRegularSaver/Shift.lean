/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Policies
public import AgeBasedAllocationDominatedRegularSaver.Utility
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-date shift

Let the deposits be positive, let the shares lie in `[0, 1]`, and let the first `n` returns be
measurable and almost surely positive, with an integrable product of the numbers `max 1 (R j)`. If
the joint law of these returns does not change when the dates `i` and `i + 1` are exchanged, the
shifted policy dominates the age-based rule, provided that with positive probability the shift is
nonzero and the two returns differ on the same path.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ}
  {z : ℕ → ℝ} {n : ℕ}

theorem growth_pos {s r : ℝ} (hr : 0 < r) (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < 1 + s * (r - 1) := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]; norm_num
  · nlinarith [mul_pos h hr]

/-- The final wealth of a feasible policy is integrable when the product of the numbers
`max 1 (R j)` is. -/
theorem Feasible.integrable_wealth (hX : Feasible P n c R X) (hc : ∀ i < n, 0 < c i)
    (hm : ∀ i < n, Measurable (R i)) (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hint : Integrable (fun ω => ∏ j ∈ Finset.range n, max 1 (R j ω)) P) {k : ℕ} (hk : k ≤ n) :
    Integrable (wealth c R X k) P := by
  refine (hint.const_mul (∑ j ∈ Finset.range k, c j)).mono'
    ((hX.wealth_isPast hk).measurable fun j hj => hm j (by omega)).aestronglyMeasurable ?_
  filter_upwards [ae_forall_lt hpos, hX.constraints] with ω h1 h2
  obtain ⟨h3, -, h4⟩ := wealth_bounds hc h1 h2 k hk
  rw [Real.norm_of_nonneg h3]
  refine h4.trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun j hj => (hc j (by have := Finset.mem_range.1 hj; omega)).le))
  rw [← Finset.prod_range_mul_prod_Ico _ hk]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_left _ _))
    (Finset.one_le_prod₀ fun j _ => le_max_left _ _)

theorem Feasible.wealth_pos (hX : Feasible P n c R X) (hc : ∀ i < n, 0 < c i)
    (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ n) :
    ∀ᵐ ω ∂P, 0 < wealth c R X k ω := by
  filter_upwards [ae_forall_lt hpos, hX.constraints] with ω h1 h2
  exact (wealth_bounds hc h1 h2 k hk).2.1 hk0

theorem Feasible.wealth_nonneg (hX : Feasible P n c R X) (hc : ∀ i < n, 0 < c i)
    (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω) {k : ℕ} (hk : k ≤ n) :
    ∀ᵐ ω ∂P, 0 ≤ wealth c R X k ω := by
  filter_upwards [ae_forall_lt hpos, hX.constraints] with ω h1 h2
  exact (wealth_bounds hc h1 h2 k hk).1

omit [MeasurableSpace Ω] in
/-- One measurable function gives the wealth of an age-based rule for every return process. -/
theorem exists_wealth_function (c z : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) :
    ∃ w : (Fin n → ℝ) → ℝ, Measurable w ∧ ∀ (R : ℕ → Ω → ℝ) (ω : Ω),
      wealth c R (ageRule c R z) k ω = w (fun j => R j.val ω) := by
  let Q : ℕ → (Fin n → ℝ) → ℝ := fun j v => if h : j < n then v ⟨j, h⟩ else 1
  refine ⟨wealth c Q (ageRule c Q z) k, ?_, fun R ω => ?_⟩
  · refine (IsPast.wealth (n := k) le_rfl fun j hj => (isPast_ageRule j).mono hj.le).measurable
      fun j hj => ?_
    have h : Q j = fun v => v ⟨j, by omega⟩ := by
      funext v; simp [Q, show j < n by omega]
    rw [h]
    exact measurable_pi_apply _
  · refine wealth_ageRule_congr k fun j hj => ?_
    simp [Q, show j < n by omega]

/-- The weight `t = 2 e / k`, cut to `[0, 1]`, as a function of the wealth `W_i`. -/
noncomputable def shiftWeight (c z : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (2 * shiftFun c z i x /
    (z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1)))))

theorem measurable_shiftWeight (c z : ℕ → ℝ) (i : ℕ) : Measurable (shiftWeight c z i) := by
  unfold shiftWeight
  have := measurable_shiftFun c z i
  fun_prop

theorem shiftWeight_mul {i : ℕ} {x : ℝ} (h : 0 ≤ (1 - z i) * (x + c i)) :
    shiftWeight c z i x * (z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1))) =
      2 * shiftFun c z i x := by
  rw [shiftWeight, shiftFun]
  set k := z i * (x + c i) - z (i + 1) * (x + c i + c (i + 1)) with hk
  split_ifs with h0
  · rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · have hk1 : 2 * (k / 2) / k = 1 := by rw [mul_div_cancel₀ _ two_ne_zero, div_self h1.ne']
      rw [hk1, min_self, max_eq_right zero_le_one]
      ring
  · push Not at h0
    set m := min (-k / 2) ((1 - z i) * (x + c i)) with hm
    have h1 : 0 ≤ m := le_min (by linarith) h
    have h2 : m ≤ -k / 2 := min_le_left _ _
    have h3 : 2 * -m / k = 2 * m / -k := by rw [mul_neg, neg_div, div_neg]
    have h4 : 0 < -k := by linarith
    rw [h3, min_eq_right (by rw [div_le_one h4]; linarith), max_eq_right (by positivity)]
    have hk0 : k ≠ 0 := h0.ne
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hk0]
    ring

/-- **The shift under exchange of two dates.** Let the deposits be positive, let the shares lie in
`[0, 1]`, and let the first `n` returns be measurable and almost surely positive, with an integrable
product of the numbers `max 1 (R j)` and a joint law that the exchange of the dates `i` and `i + 1`
preserves. Then the new final wealth is almost surely `1 - t / 2` times the old one `W` plus `t / 2`
times its exchanged copy `Z`, where `t` is the weight `shiftWeight`. For every measurable `V` with
`V(W)` integrable, `V(Z)` is integrable and the expectations of `t V(Z)` and `t V(W)` agree. If
with positive probability the shift is nonzero and the two returns differ on the same path, the
shifted policy dominates the rule. -/
theorem shift_dominates_of_swap [IsProbabilityMeasure P] (hc : ∀ i < n, 0 < c i)
    (hm : ∀ i < n, Measurable (R i)) (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (hi : i + 1 < n)
    (hlaw : P.map (fun ω (j : Fin n) => swapReturns R i j.val ω) =
      P.map (fun ω (j : Fin n) => R j.val ω))
    (hint : Integrable (fun ω => ∏ j ∈ Finset.range n, max 1 (R j ω)) P) :
    (∀ᵐ ω ∂P, wealth c R (shiftPolicy c R z i) n ω =
      (1 - shiftWeight c z i (wealth c R (ageRule c R z) i ω) / 2) *
          wealth c R (ageRule c R z) n ω +
        shiftWeight c z i (wealth c R (ageRule c R z) i ω) / 2 *
          wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω) ∧
    (∀ V : ℝ → ℝ, Measurable V →
      Integrable (fun ω => V (wealth c R (ageRule c R z) n ω)) P →
      Integrable (fun ω => V (wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω)) P ∧
        ∫ ω, shiftWeight c z i (wealth c R (ageRule c R z) i ω) *
            V (wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω) ∂P =
          ∫ ω, shiftWeight c z i (wealth c R (ageRule c R z) i ω) *
            V (wealth c R (ageRule c R z) n ω) ∂P) ∧
    (0 < P {ω | shiftAmount c R z i ω ≠ 0 ∧ R i ω ≠ R (i + 1) ω} →
      Dominates P (wealth c R (shiftPolicy c R z i) n) (wealth c R (ageRule c R z) n)) := by
  have hsw : ∀ j < n, Equiv.swap i (i + 1) j < n := by
    intro j hj
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hm' : ∀ j < n, Measurable (swapReturns R i j) := fun j hj => hm _ (hsw j hj)
  have hpos' : ∀ j < n, ∀ᵐ ω ∂P, 0 < swapReturns R i j ω := fun j hj => hpos _ (hsw j hj)
  have hage := feasible_ageRule (P := P) hc hpos hz
  have hage' := feasible_ageRule (P := P) hc hpos' hz
  have hshift := feasible_shiftPolicy (P := P) hc hpos hz hi
  obtain ⟨hzi0, hzi1⟩ := hz i (by omega)
  -- the weight solves `t k = 2 e`
  have htk : ∀ᵐ ω ∂P, shiftWeight c z i (wealth c R (ageRule c R z) i ω) * shiftGap c R z i ω =
      2 * shiftAmount c R z i ω := by
    filter_upwards [hage.wealth_nonneg hc hpos (k := i) (by omega)] with ω h
    exact shiftWeight_mul (mul_nonneg (by linarith) (by linarith [hc i (by omega)]))
  have havg : ∀ᵐ ω ∂P, wealth c R (shiftPolicy c R z i) n ω =
      (1 - shiftWeight c z i (wealth c R (ageRule c R z) i ω) / 2) *
          wealth c R (ageRule c R z) n ω +
        shiftWeight c z i (wealth c R (ageRule c R z) i ω) / 2 *
          wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω := by
    filter_upwards [htk] with ω h
    have h1 := wealth_shiftPolicy_of_ge (c := c) (R := R) (z := z) i n (by omega) ω
    have h2 := wealth_sub_swap (c := c) (R := R) (z := z) i n (by omega) ω
    set A := ∏ j ∈ Finset.Ico (i + 2) n, (1 + z j * (R j ω - 1))
    set t := shiftWeight c z i (wealth c R (ageRule c R z) i ω)
    linear_combination h1 + t / 2 * h2 + (R i ω - R (i + 1) ω) * A / 2 * h
  have hswap : ∀ V : ℝ → ℝ, Measurable V →
      Integrable (fun ω => V (wealth c R (ageRule c R z) n ω)) P →
      Integrable (fun ω => V (wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω)) P ∧
        ∫ ω, shiftWeight c z i (wealth c R (ageRule c R z) i ω) *
            V (wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω) ∂P =
          ∫ ω, shiftWeight c z i (wealth c R (ageRule c R z) i ω) *
            V (wealth c R (ageRule c R z) n ω) ∂P := by
    intro V hV hi1
    obtain ⟨w, hw, ew⟩ := exists_wealth_function (Ω := Ω) c z (le_refl n)
    obtain ⟨w', hw', ew'⟩ := exists_wealth_function (Ω := Ω) c z (show i ≤ n by omega)
    have hD : IdentDistrib (fun ω (j : Fin n) => swapReturns R i j.val ω)
        (fun ω (j : Fin n) => R j.val ω) P P :=
      ⟨(Measurable.of_eval fun j : Fin n => hm' j.val j.isLt).aemeasurable,
        (Measurable.of_eval fun j : Fin n => hm j.val j.isLt).aemeasurable, hlaw⟩
    constructor
    · have h1 := (hD.comp (u := fun v => V (w v)) (hV.comp hw)).integrable_iff
      have h2 : Integrable (fun ω => V (w fun j => R j.val ω)) P :=
        hi1.congr (Filter.Eventually.of_forall fun ω => congrArg V (ew R ω))
      exact (h1.2 h2).congr
        (Filter.Eventually.of_forall fun ω => (congrArg V (ew (swapReturns R i) ω)).symm)
    · have h1 := (hD.comp (u := fun v => shiftWeight c z i (w' v) * V (w v))
        (((measurable_shiftWeight c z i).comp hw').mul (hV.comp hw))).integral_eq
      calc _ = ∫ ω, shiftWeight c z i (w' fun j => swapReturns R i j.val ω) *
            V (w fun j => swapReturns R i j.val ω) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            simp only
            rw [ew (swapReturns R i) ω, ← ew' (swapReturns R i) ω, wealth_swap_of_le i i le_rfl]
        _ = ∫ ω, shiftWeight c z i (w' fun j => R j.val ω) * V (w fun j => R j.val ω) ∂P := h1
        _ = _ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
            simp only
            rw [ew R ω, ew' R ω]
  refine ⟨havg, hswap, fun hev => ?_⟩
  refine dominates_of_average
    (Z := wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n)
    (t := fun ω => shiftWeight c z i (wealth c R (ageRule c R z) i ω))
    (hage.integrable_wealth hc hm hpos hint le_rfl)
    (hshift.integrable_wealth hc hm hpos hint le_rfl)
    (hage.wealth_pos hc hpos (by omega) le_rfl) (hshift.wealth_pos hc hpos (by omega) le_rfl)
    (hage'.wealth_pos hc hpos' (by omega) le_rfl)
    ((measurable_shiftWeight c z i).comp
      ((hage.wealth_isPast (k := i) (by omega)).measurable fun j hj => hm j (by omega)))
    (fun ω => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) havg hswap ?_
  refine hev.trans_le (measure_mono_ae ?_)
  filter_upwards [htk, ae_forall_lt hpos] with ω h1 h2
  rintro ⟨h3, h4⟩
  have h5 : shiftWeight c z i (wealth c R (ageRule c R z) i ω) * shiftGap c R z i ω ≠ 0 := by
    rw [h1]; exact mul_ne_zero two_ne_zero h3
  refine ⟨left_ne_zero_of_mul h5, fun h6 => ?_⟩
  have h7 := wealth_sub_swap (c := c) (R := R) (z := z) i n (by omega) ω
  rw [h6, sub_self] at h7
  have hA : 0 < ∏ j ∈ Finset.Ico (i + 2) n, (1 + z j * (R j ω - 1)) :=
    Finset.prod_pos fun j hj => by
      have hj' := (Finset.mem_Ico.1 hj).2
      exact growth_pos (h2 j hj') (hz j hj').1 (hz j hj').2
  exact mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul h5) (sub_ne_zero.2 h4)) hA.ne' h7.symm

end AgeBasedAllocationDominatedRegularSaver
