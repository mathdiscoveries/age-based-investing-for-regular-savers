/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Returns
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean and variance of final wealth under the shift

Let the deposits be positive, let the shares lie in `[0, 1]` and let the returns be admissible. The
shift of two consecutive dates does not change the mean of final wealth. When it almost surely moves
half of the gap, the new final wealth is almost surely the average of the old one and of its copy
with the two returns exchanged. If also the return is square integrable, the fall of the variance is
half the variance of the return times a product of second moments.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ}
  {z : ℕ → ℝ} {n : ℕ}

/-- The final wealth of the rule and its copy with the returns `i` and `i + 1` exchanged have the
same law. -/
theorem swap_identDistrib (hm : ∀ i < n, Measurable (R i)) {i : ℕ} (hi : i + 1 < n)
    (hlaw : P.map (fun ω (j : Fin n) => swapReturns R i j.val ω) =
      P.map (fun ω (j : Fin n) => R j.val ω)) :
    IdentDistrib (wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n)
      (wealth c R (ageRule c R z) n) P P := by
  obtain ⟨w, hw, hw'⟩ := exists_wealth_function (Ω := Ω) c z (le_refl n)
  have hsw : ∀ j < n, Equiv.swap i (i + 1) j < n := by
    intro j hj
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have h1 : IdentDistrib (fun ω (j : Fin n) => swapReturns R i j.val ω)
      (fun ω (j : Fin n) => R j.val ω) P P :=
    ⟨(Measurable.of_eval fun j : Fin n => hm _ (hsw j.val j.isLt)).aemeasurable,
      (Measurable.of_eval fun j : Fin n => hm j.val j.isLt).aemeasurable, hlaw⟩
  have h2 := h1.comp hw
  have e1 : wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n =
      w ∘ fun ω (j : Fin n) => swapReturns R i j.val ω := funext fun ω => hw' _ ω
  have e2 : wealth c R (ageRule c R z) n = w ∘ fun ω (j : Fin n) => R j.val ω :=
    funext fun ω => hw' _ ω
  rw [e1, e2]
  exact h2

/-- For positive deposits, shares in `[0, 1]` and admissible returns, the shift does not change the
mean of final wealth. -/
theorem AdmissibleReturns.mean_shift [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ} (hi : i + 1 < n) :
    ∫ ω, wealth c R (shiftPolicy c R z i) n ω ∂P = ∫ ω, wealth c R (ageRule c R z) n ω ∂P := by
  obtain ⟨havg, hswap, -⟩ := shift_dominates_of_swap hc hR.measurable hR.positive hz hi
    (swap_law hR.exchangeable hi) hR.integrable_prod
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  have hW : Integrable (wealth c R (ageRule c R z) n) P :=
    hX.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod le_rfl
  obtain ⟨hZ, h1⟩ := hswap id measurable_id hW
  simp only [id] at hZ h1
  set t : Ω → ℝ := fun ω => shiftWeight c z i (wealth c R (ageRule c R z) i ω) with ht
  have htm : Measurable t := (measurable_shiftWeight c z i).comp
    ((hX.wealth_isPast (by omega)).measurable fun j hj => hR.measurable j (by omega))
  have ht01 : ∀ ω, ‖t ω‖ ≤ 1 := by
    intro ω
    have h2 : 0 ≤ t ω := le_max_left _ _
    have h3 : t ω ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h3
  have h2 : Integrable (fun ω => t ω * wealth c R (ageRule c R z) n ω) P :=
    hW.bdd_mul htm.aestronglyMeasurable (Filter.Eventually.of_forall ht01)
  have h3 : Integrable (fun ω => t ω *
      wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω) P :=
    hZ.bdd_mul htm.aestronglyMeasurable (Filter.Eventually.of_forall ht01)
  have h4 : ∀ᵐ ω ∂P, wealth c R (shiftPolicy c R z i) n ω = wealth c R (ageRule c R z) n ω +
      (1 / 2 : ℝ) * (t ω * wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω -
        t ω * wealth c R (ageRule c R z) n ω) := by
    filter_upwards [havg] with ω h
    rw [h]; ring
  have h5 : Integrable (fun ω => (1 / 2 : ℝ) *
      (t ω * wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n ω -
        t ω * wealth c R (ageRule c R z) n ω)) P := (h3.sub h2).const_mul _
  rw [integral_congr_ae h4, integral_add hW h5, integral_const_mul,
    integral_sub h3 h2, h1, sub_self, mul_zero, add_zero]

theorem AdmissibleReturns.memLp_return (hR : AdmissibleReturns P n R) (h2 : MemLp (R 0) 2 P)
    {i : ℕ} (hi : i < n) : MemLp (R i) 2 P := (hR.identical i hi).memLp_iff.2 h2

/-- With a finite variance of the return, every feasible policy has a square-integrable wealth. -/
theorem AdmissibleReturns.memLp_wealth [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (h2 : MemLp (R 0) 2 P) (hc : ∀ i < n, 0 < c i) (hX : Feasible P n c R X) {k : ℕ}
    (hk : k ≤ n) : MemLp (wealth c R X k) 2 P := by
  have hm : Measurable (wealth c R X k) :=
    (hX.wealth_isPast hk).measurable fun j hj => hR.measurable j (by omega)
  have h3 : ∀ j < n, Integrable (fun ω => (max 1 (R j ω)) ^ 2) P := by
    intro j hj
    refine ((integrable_const (1 : ℝ)).add (hR.memLp_return h2 hj).integrable_sq).mono'
      (((measurable_const.max (hR.measurable j hj)).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change _ ≤ 1 + R j ω ^ 2
    rcases le_total 1 (R j ω) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; nlinarith [sq_nonneg (R j ω)]
  have h4 := (integrable_prod_dates hR.measurable hR.independent (g := fun _ x => (max 1 x) ^ 2)
    (fun _ => (measurable_const.max measurable_id).pow_const 2) h3 (Nat.zero_le k) hk).1
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (h4.const_mul ((∑ j ∈ Finset.range k, c j) ^ 2)).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_forall_lt hR.positive, hX.constraints] with ω h5 h6
  obtain ⟨h7, -, h8⟩ := wealth_bounds hc h5 h6 k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Finset.prod_pow, ← mul_pow,
    ← Finset.range_eq_Ico]
  exact pow_le_pow_left₀ h7 h8 2

/-- Two different returns have the mean squared difference `2 Var(R 0)`. -/
theorem AdmissibleReturns.integral_sq_sub [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (h2 : MemLp (R 0) 2 P) {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∫ ω, (R i ω - R j ω) ^ 2 ∂P = 2 * variance (R 0) P := by
  have hind : IndepFun (R i) (R j) P :=
    indepFun_of_dates hR.measurable hR.independent (S := {i}) (T := {j})
      (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hi)
      (fun k hk => by rw [Set.mem_singleton_iff.1 hk]; exact hj)
      (fun k hk hk' => hij ((Set.mem_singleton_iff.1 hk).symm.trans (Set.mem_singleton_iff.1 hk')))
      (dependsOnDates_coord i) (dependsOnDates_coord j)
  have hsq : ∀ k < n, ∫ ω, R k ω ^ 2 ∂P = ∫ ω, R 0 ω ^ 2 ∂P := fun k hk =>
    ((hR.identical k hk).comp (measurable_id.pow_const 2)).integral_eq
  have h3 : Integrable (fun ω => R i ω * R j ω) P :=
    hind.integrable_mul (hR.integrable_return hi) (hR.integrable_return hj)
  have h4 : ∫ ω, R i ω * R j ω ∂P = (∫ ω, R 0 ω ∂P) ^ 2 := by
    rw [hind.integral_fun_mul_eq_mul_integral (hR.integrable_return hi).1
      (hR.integrable_return hj).1, (hR.identical i hi).integral_eq, (hR.identical j hj).integral_eq,
      sq]
  have h5 := (hR.memLp_return h2 hi).integrable_sq
  have h6 := (hR.memLp_return h2 hj).integrable_sq
  have e : ∀ ω, (R i ω - R j ω) ^ 2 = (R i ω ^ 2 + R j ω ^ 2) - 2 * (R i ω * R j ω) :=
    fun ω => by ring
  simp only [e]
  have h7 : Integrable (fun ω => R i ω ^ 2 + R j ω ^ 2) P := h5.add h6
  rw [integral_sub h7 (h3.const_mul 2), integral_add h5 h6, integral_const_mul, h4,
    hsq i hi, hsq j hj, variance_eq_sub h2]
  simp only [Pi.pow_apply]
  ring

/-- **The fall of the variance.** Let the deposits be positive, let the shares lie in `[0, 1]`
and let the returns be admissible and square integrable. If the shift almost surely moves half of
the gap `k`, the variance of final wealth falls by `Var(R 0) / 2 * E[k^2] * ∏ E[G_j^2]` over the
later dates `j`. -/
theorem AdmissibleReturns.variance_shift [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (h2 : MemLp (R 0) 2 P) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) {i : ℕ}
    (hi : i + 1 < n)
    (hhalf : ∀ᵐ ω ∂P, 2 * shiftAmount c R z i ω = shiftGap c R z i ω) :
    variance (wealth c R (ageRule c R z) n) P - variance (wealth c R (shiftPolicy c R z i) n) P =
      variance (R 0) P / 2 * (∫ ω, shiftGap c R z i ω ^ 2 ∂P) *
        ∏ j ∈ Finset.Ico (i + 2) n, ∫ ω, (1 + z j * (R j ω - 1)) ^ 2 ∂P := by
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  have hX' : Feasible P n c R (shiftPolicy c R z i) := feasible_shiftPolicy hc hR.positive hz hi
  have hmean := hR.mean_shift hc hz hi
  have hid := swap_identDistrib (c := c) (z := z) hR.measurable hi (swap_law hR.exchangeable hi)
  have hW := hR.memLp_wealth h2 hc hX le_rfl
  have hW' := hR.memLp_wealth h2 hc hX' le_rfl
  have hZ := hid.memLp_iff.2 hW
  have hZ2 := (hid.comp (measurable_id.pow_const 2)).integral_eq
  set W := wealth c R (ageRule c R z) n
  set W' := wealth c R (shiftPolicy c R z i) n
  set Z := wealth c (swapReturns R i) (ageRule c (swapReturns R i) z) n
  have hWZ : ∀ ω, W ω - Z ω = shiftGap c R z i ω * ((R i ω - R (i + 1) ω) *
      ∏ j ∈ Finset.Ico (i + 2) n, (1 + z j * (R j ω - 1))) := fun ω => by
    rw [← mul_assoc]; exact wealth_sub_swap i n (by omega) ω
  have havg : ∀ᵐ ω ∂P, W' ω = (W ω + Z ω) / 2 := by
    filter_upwards [hhalf] with ω h
    have h3 : W' ω - W ω = _ := wealth_shiftPolicy_of_ge i n (by omega) ω
    have h4 := hWZ ω
    rw [← h] at h4
    linear_combination h3 + h4 / 2
  have hWZint : Integrable (fun ω => (W ω - Z ω) ^ 2) P := (hW.sub hZ).integrable_sq
  have hWZadd : Integrable (fun ω => W ω ^ 2 + Z ω ^ 2) P :=
    hW.integrable_sq.add hZ.integrable_sq
  have h3 : ∫ ω, W' ω ^ 2 ∂P = ∫ ω, W ω ^ 2 ∂P - (∫ ω, (W ω - Z ω) ^ 2 ∂P) / 4 := by
    have h4 : ∀ᵐ ω ∂P, W' ω ^ 2 =
        (1 / 2 : ℝ) * (W ω ^ 2 + Z ω ^ 2) - (1 / 4 : ℝ) * (W ω - Z ω) ^ 2 := by
      filter_upwards [havg] with ω h
      rw [h]; ring
    have h5 : ∫ ω, Z ω ^ 2 ∂P = ∫ ω, W ω ^ 2 ∂P := hZ2
    rw [integral_congr_ae h4,
      integral_sub (hWZadd.const_mul _) (hWZint.const_mul _),
      integral_const_mul, integral_const_mul, integral_add hW.integrable_sq hZ.integrable_sq, h5]
    ring
  -- the mean square of `W - Z` factors
  have dG : DependsOnDates R (Set.Ico (i + 2) n)
      (fun ω => ∏ j ∈ Finset.Ico (i + 2) n, (1 + z j * (R j ω - 1))) := fun m hm =>
    Finset.measurable_fun_prod _ fun j hj =>
      (((hm j (by simpa using hj)).sub_const 1).const_mul (z j)).const_add 1
  have dD : DependsOnDates R {i, i + 1} (fun ω => R i ω - R (i + 1) ω) := fun m hm =>
    (hm i (by simp)).sub (hm (i + 1) (by simp))
  have dk : DependsOnDates R (Set.Iio i) (shiftGap c R z i) := by
    have p : IsPast R i (balance c R (ageRule c R z) i) :=
      (hX.wealth_isPast (by omega)).add (IsPast.const _)
    intro m hm
    have h4 : Measurable (balance c R (ageRule c R z) i) := p.measurable fun j hj => hm j hj
    exact (h4.const_mul (z i)).sub ((h4.add_const (c (i + 1))).const_mul (z (i + 1)))
  have dsq : ∀ {T : Set ℕ} {f : Ω → ℝ}, DependsOnDates R T f →
      DependsOnDates R T (fun ω => f ω ^ 2) := fun h m hm => (h m hm).pow_const 2
  have dDG : DependsOnDates R (Set.Ico i n) (fun ω => (R i ω - R (i + 1) ω) ^ 2 *
      (∏ j ∈ Finset.Ico (i + 2) n, (1 + z j * (R j ω - 1))) ^ 2) := by
    have h4 := (dsq dD).mono (T := Set.Ico i n) (by
      rintro j (rfl | rfl)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, hi⟩)
    have h5 := (dsq dG).mono (T := Set.Ico i n) fun j hj => ⟨by have := hj.1; omega, hj.2⟩
    exact fun m hm => (h4 m hm).mul (h5 m hm)
  have i1 := indepFun_of_dates hR.measurable hR.independent (S := Set.Iio i) (T := Set.Ico i n)
    (fun j hj => by have : j < i := hj; omega) (fun j hj => hj.2)
    (fun j hj hj' => absurd hj'.1 (not_le.2 hj)) (dsq dk) dDG
  have i2 := indepFun_of_dates hR.measurable hR.independent (S := {i, i + 1})
    (T := Set.Ico (i + 2) n)
    (by rintro j (rfl | rfl) <;> omega) (fun j hj => hj.2)
    (by rintro j (rfl | rfl) hj' <;> · have := hj'.1; omega) (dsq dD) (dsq dG)
  have m1 : AEStronglyMeasurable (fun ω => shiftGap c R z i ω ^ 2) P :=
    ((dsq dk).measurable' hR.measurable fun j hj => by
      have : j < i := hj; omega).aestronglyMeasurable
  have m2 := (dDG.measurable' hR.measurable fun j hj => hj.2).aestronglyMeasurable (μ := P)
  have m3 : AEStronglyMeasurable (fun ω => (R i ω - R (i + 1) ω) ^ 2) P :=
    ((dsq dD).measurable' hR.measurable (by rintro j (rfl | rfl) <;> omega)).aestronglyMeasurable
  have m4 := ((dsq dG).measurable' hR.measurable fun j hj => hj.2).aestronglyMeasurable (μ := P)
  have hg : ∀ j < n, Integrable (fun ω => (1 + z j * (R j ω - 1)) ^ 2) P := by
    intro j hj
    have h4 : MemLp (fun ω => 1 + z j * (R j ω - 1)) 2 P :=
      (memLp_const 1).add (((hR.memLp_return h2 hj).sub (memLp_const 1)).const_mul (z j))
    exact h4.integrable_sq
  have h4 := (integrable_prod_dates hR.measurable hR.independent
    (g := fun j x => (1 + z j * (x - 1)) ^ 2) (fun j => by fun_prop) hg
    (show i + 2 ≤ n by omega) le_rfl).2
  have h5 : ∫ ω, (W ω - Z ω) ^ 2 ∂P = (∫ ω, shiftGap c R z i ω ^ 2 ∂P) *
      ((2 * variance (R 0) P) *
        ∏ j ∈ Finset.Ico (i + 2) n, ∫ ω, (1 + z j * (R j ω - 1)) ^ 2 ∂P) := by
    rw [← h4, ← hR.integral_sq_sub h2 (show i < n by omega) hi (by omega)]
    simp only [Finset.prod_pow]
    rw [← i2.integral_fun_mul_eq_mul_integral m3 m4, ← i1.integral_fun_mul_eq_mul_integral m1 m2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    change (W ω - Z ω) ^ 2 = _
    rw [hWZ]
    ring
  rw [variance_eq_sub hW, variance_eq_sub hW', hmean]
  simp only [Pi.pow_apply]
  rw [h3, h5]
  ring

end AgeBasedAllocationDominatedRegularSaver
