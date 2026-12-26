/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Returns
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All cash and all stock are undominated

Let there be at least one date, let the deposits be positive and let the returns be admissible. A
feasible policy that is weakly better than all cash for every nondecreasing concave utility ends
almost surely at or above the sum of the deposits, so it almost surely holds no stock. All stock has
the largest mean of final wealth, and any feasible policy with the same mean has almost surely the
same holdings at every date.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ}
  {z : ℕ → ℝ} {n : ℕ}

theorem strictConcaveOn_neg_exp_neg :
    StrictConcaveOn ℝ (Set.Ioi 0) fun x : ℝ => -Real.exp (-x) := by
  refine ⟨convex_Ioi 0, fun x _ y _ hne a b ha hb hab => ?_⟩
  have h := strictConvexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y))
    (fun h => hne (neg_injective h)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e : -(a * x + b * y) = a * -x + b * -y := by ring
  rw [e]
  linarith

/-- If every dominating policy would have the same final wealth, there is no dominating policy. -/
theorem not_isDominated_of_eq [IsProbabilityMeasure P] (hc : ∀ i < n, 0 < c i) (hn : 0 < n)
    (hm : ∀ i < n, Measurable (R i)) (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω)
    (hX : Feasible P n c R X)
    (h : ∀ X', Feasible P n c R X' → Dominates P (wealth c R X' n) (wealth c R X n) →
      ∀ᵐ ω ∂P, wealth c R X' n ω = wealth c R X n ω) : ¬ IsDominated P n c R X := by
  rintro ⟨X', hX', hD⟩
  have he := h X' hX' hD
  have hi : ∀ Y, Feasible P n c R Y →
      Integrable (fun ω => -Real.exp (-wealth c R Y n ω)) P := by
    intro Y hY
    have hmY : Measurable (wealth c R Y n) := (hY.wealth_isPast le_rfl).measurable hm
    refine Integrable.of_bound (hmY.neg.exp.neg).aestronglyMeasurable 1 ?_
    filter_upwards [hY.wealth_pos hc hpos hn le_rfl] with ω h1
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h2 := hD.2 (fun x => -Real.exp (-x))
    (fun x _ y _ hxy => neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg hxy)))
    strictConcaveOn_neg_exp_neg (hi X hX) (hi X' hX')
  refine absurd h2 (not_lt.2 (le_of_eq ?_))
  refine integral_congr_ae ?_
  filter_upwards [he] with ω h1
  simp only [h1]

/-! ### All cash -/

omit [MeasurableSpace Ω] in
theorem wealth_of_zero (k : ℕ) (hz : ∀ j < k, X j = fun _ => 0) (ω : Ω) :
    wealth c R X k ω = ∑ j ∈ Finset.range k, c j := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
    rw [wealth_succ, balance_eq, ih fun j hj => hz j (by omega), hz k (by omega),
      Finset.sum_range_succ]
    ring

/-- **All cash is undominated.** -/
theorem AdmissibleReturns.cash_undominated [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hn : 0 < n) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, z i = 0) :
    ¬ IsDominated P n c R (ageRule c R z) := by
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive
    fun i hi => by rw [hz i hi]; exact ⟨le_rfl, zero_le_one⟩
  have hW : ∀ ω, wealth c R (ageRule c R z) n ω = ∑ j ∈ Finset.range n, c j :=
    wealth_of_zero n fun j hj => by funext ω; rw [ageRule_apply, hz j hj, zero_mul]
  refine not_isDominated_of_eq hc hn hR.measurable hR.positive hX fun Y hY hD => ?_
  have hS : 0 < ∑ j ∈ Finset.range n, c j :=
    Finset.sum_pos (fun j hj => hc j (Finset.mem_range.1 hj)) ⟨0, Finset.mem_range.2 hn⟩
  -- the dominating policy almost surely does not end below the deposits
  have hlast : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, c j ≤ wealth c R Y n ω := by
    set S := ∑ j ∈ Finset.range n, c j
    have hmY : Measurable (wealth c R Y n) := (hY.wealth_isPast le_rfl).measurable hR.measurable
    have hi : Integrable (fun ω => min (wealth c R Y n ω) S) P := by
      refine Integrable.of_bound (hmY.min measurable_const).aestronglyMeasurable S ?_
      filter_upwards [hY.wealth_nonneg hc hR.positive le_rfl] with ω h
      rw [Real.norm_of_nonneg (le_min h hS.le)]
      exact min_le_right _ _
    have h1 := hD.1 (fun x => min x S) (fun x _ y _ hxy => min_le_min_right S hxy)
      ((concaveOn_id (convex_Ioi 0)).inf (concaveOn_const S (convex_Ioi 0)))
    simp only [hW, min_self] at h1
    rw [extendedMean_of_integrable (integrable_const S), extendedMean_of_integrable hi,
      EReal.coe_le_coe_iff] at h1
    have h2 : ∀ᵐ ω ∂P, min (wealth c R Y n ω) S ≤ S :=
      Filter.Eventually.of_forall fun ω => min_le_right _ _
    have h3 := (integral_eq_iff_of_ae_le hi (integrable_const S) h2).1
      (le_antisymm (integral_mono_ae hi (integrable_const S) h2) h1)
    filter_upwards [h3] with ω h4
    exact min_eq_right_iff.1 h4
  have hdown : ∀ d ≤ n, ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.range (n - d), c j ≤ wealth c R Y (n - d) ω := by
    intro d
    induction d with
    | zero => intro _; exact hlast
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, n - d = k + 1 := ⟨n - d - 1, by omega⟩
      have hk' : n - (d + 1) = k := by omega
      have hkn : k < n := by omega
      rw [hk] at h1
      rw [hk']
      have hf : IsPast R k
          (fun ω => wealth c R Y k ω + -(∑ j ∈ Finset.range k, c j)) :=
        (hY.wealth_isPast hkn.le).add (IsPast.const _)
      have h2 := hR.nonneg_of_loss hkn hf (by
        filter_upwards [h1, hY.constraints] with ω h3 h4 h5
        rw [wealth_succ, balance_eq, Finset.sum_range_succ] at h3
        have h6 := (h4 k hkn).1
        nlinarith)
      filter_upwards [h2] with ω h3
      linarith
  have hge : ∀ k ≤ n, ∀ᵐ ω ∂P, ∑ j ∈ Finset.range k, c j ≤ wealth c R Y k ω := by
    intro k hk
    have := hdown (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
  have heq : ∀ k ≤ n, ∀ᵐ ω ∂P, wealth c R Y k ω = ∑ j ∈ Finset.range k, c j := by
    intro k
    induction k with
    | zero => intro _; exact Filter.Eventually.of_forall fun ω => by simp [wealth]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : ∀ᵐ ω ∂P, 0 ≤ -Y k ω := by
        refine hR.nonneg_of_loss (i := k) (by omega)
          ((hY.isPast (by omega)).comp (F := fun x => -x) measurable_neg) ?_
        filter_upwards [h1, hge (k + 1) hk] with ω h3 h4 h5
        rw [wealth_succ, balance_eq, h3, Finset.sum_range_succ] at h4
        by_contra h6
        push Not at h6
        nlinarith
      filter_upwards [h1, h2, hY.constraints] with ω h3 h4 h5
      have h6 : Y k ω = 0 := le_antisymm (by linarith) (h5 k (by omega)).1
      rw [wealth_succ, balance_eq, h3, h6, Finset.sum_range_succ]
      ring
  filter_upwards [heq n le_rfl] with ω h
  rw [h, hW]

/-! ### All stock -/

/-- The mean of a function of the earlier returns times the return of date `k`. -/
theorem AdmissibleReturns.integral_past_mul (hR : AdmissibleReturns P n R) {k : ℕ} (hk : k < n)
    {f : Ω → ℝ} (hf : IsPast R k f) (hfi : Integrable f P) :
    Integrable (fun ω => f ω * R k ω) P ∧
      ∫ ω, f ω * R k ω ∂P = (∫ ω, f ω ∂P) * ∫ ω, R 0 ω ∂P := by
  have hind : IndepFun f (R k) P :=
    indepFun_of_dates hR.measurable hR.independent (S := Set.Iio k) (T := {k})
      (fun j hj => lt_trans hj hk) (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact hk)
      (fun j hj hj' => by
        rw [Set.mem_singleton_iff.1 hj'] at hj; exact absurd hj (lt_irrefl k))
      hf.dependsOnDates (dependsOnDates_coord k)
  have hi := hR.integrable_return hk
  refine ⟨hind.integrable_mul hfi hi, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral hfi.1 hi.1, (hR.identical k hk).integral_eq]

/-- One step of the mean of the wealth of a feasible policy. -/
theorem AdmissibleReturns.mean_step [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (hX : Feasible P n c R X) {k : ℕ} (hk : k < n) :
    Integrable (X k) P ∧ ∫ ω, wealth c R X (k + 1) ω ∂P =
      ∫ ω, wealth c R X k ω ∂P + c k + (∫ ω, X k ω ∂P) * (∫ ω, R 0 ω ∂P - 1) := by
  have hW := hX.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod hk.le
  have hXi : Integrable (X k) P := by
    refine (hW.add (integrable_const (c k))).mono'
      ((hX.isPast hk).measurable fun j hj => hR.measurable j (by omega)).aestronglyMeasurable ?_
    filter_upwards [hX.constraints] with ω h
    rw [Real.norm_of_nonneg (h k hk).1]
    exact (h k hk).2
  refine ⟨hXi, ?_⟩
  obtain ⟨h1, h2⟩ := hR.integral_past_mul hk (hX.isPast hk) hXi
  have h3 : ∀ ω, wealth c R X (k + 1) ω = (wealth c R X k ω + c k) + (X k ω * R k ω - X k ω) := by
    intro ω; rw [wealth_succ, balance_eq]; ring
  have h4 : Integrable (fun ω => wealth c R X k ω + c k) P := hW.add (integrable_const _)
  have h5 : Integrable (fun ω => X k ω * R k ω - X k ω) P := h1.sub hXi
  rw [integral_congr_ae (Filter.Eventually.of_forall h3), integral_add h4 h5,
    integral_add hW (integrable_const _), integral_sub h1 hXi, h2]
  simp
  ring

/-- **All stock is undominated.** -/
theorem AdmissibleReturns.stock_undominated [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hn : 0 < n) (hc : ∀ i < n, 0 < c i) (hz : ∀ i < n, z i = 1) :
    ¬ IsDominated P n c R (ageRule c R z) := by
  have hX : Feasible P n c R (ageRule c R z) := feasible_ageRule hc hR.positive
    fun i hi => by rw [hz i hi]; exact ⟨zero_le_one, le_rfl⟩
  refine not_isDominated_of_eq hc hn hR.measurable hR.positive hX fun Y hY hD => ?_
  have hWi := fun (k : ℕ) (hk : k ≤ n) =>
    hX.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod hk
  have hYi := fun (k : ℕ) (hk : k ≤ n) =>
    hY.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod hk
  have hmu := hR.one_lt_mean
  set m := ∫ ω, R 0 ω ∂P
  -- the difference of the means
  have hstep : ∀ k < n, ∫ ω, wealth c R (ageRule c R z) (k + 1) ω ∂P -
      ∫ ω, wealth c R Y (k + 1) ω ∂P =
      m * (∫ ω, wealth c R (ageRule c R z) k ω ∂P - ∫ ω, wealth c R Y k ω ∂P) +
        (m - 1) * ∫ ω, (balance c R Y k ω - Y k ω) ∂P := by
    intro k hk
    obtain ⟨h1, h2⟩ := hR.mean_step hc hX hk
    obtain ⟨h3, h4⟩ := hR.mean_step hc hY hk
    have h5 : ∫ ω, ageRule c R z k ω ∂P = ∫ ω, wealth c R (ageRule c R z) k ω ∂P + c k := by
      have e : ∀ ω, ageRule c R z k ω = wealth c R (ageRule c R z) k ω + c k := fun ω => by
        rw [ageRule_apply, hz k hk, one_mul, balance_eq]
      rw [integral_congr_ae (Filter.Eventually.of_forall e),
        integral_add (hWi k hk.le) (integrable_const _)]
      simp
    have h6 : ∫ ω, (balance c R Y k ω - Y k ω) ∂P =
        ∫ ω, wealth c R Y k ω ∂P + c k - ∫ ω, Y k ω ∂P := by
      have h7 : Integrable (balance c R Y k) P := (hYi k hk.le).add (integrable_const _)
      rw [integral_sub h7 h3]
      have h8 : ∫ ω, balance c R Y k ω ∂P = ∫ ω, wealth c R Y k ω ∂P + c k := by
        simp only [balance_eq]
        rw [integral_add (hYi k hk.le) (integrable_const _)]
        simp
      rw [h8]
    rw [h2, h4, h5, h6]
    ring
  have hgap : ∀ k < n, 0 ≤ ∫ ω, (balance c R Y k ω - Y k ω) ∂P := by
    intro k hk
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY.constraints] with ω h
    exact sub_nonneg.2 (h k hk).2
  have hup : ∀ k ≤ n, 0 ≤ ∫ ω, wealth c R (ageRule c R z) k ω ∂P - ∫ ω, wealth c R Y k ω ∂P := by
    intro k
    induction k with
    | zero => intro _; simp [wealth]
    | succ k ih =>
      intro hk
      rw [hstep k (by omega)]
      exact add_nonneg (mul_nonneg (by linarith) (ih (by omega)))
        (mul_nonneg (by linarith) (hgap k (by omega)))
  have hend : ∫ ω, wealth c R (ageRule c R z) n ω ∂P - ∫ ω, wealth c R Y n ω ∂P ≤ 0 := by
    have h1 := hD.1 (fun x => x) (fun x _ y _ hxy => hxy) (concaveOn_id (convex_Ioi 0))
    rw [extendedMean_of_integrable (hWi n le_rfl), extendedMean_of_integrable (hYi n le_rfl),
      EReal.coe_le_coe_iff] at h1
    linarith
  have hdown : ∀ d ≤ n, ∫ ω, wealth c R (ageRule c R z) (n - d) ω ∂P -
      ∫ ω, wealth c R Y (n - d) ω ∂P ≤ 0 := by
    intro d
    induction d with
    | zero => intro _; exact hend
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      obtain ⟨k, hk⟩ : ∃ k, n - d = k + 1 := ⟨n - d - 1, by omega⟩
      have hkn : k < n := by omega
      rw [hk, hstep k hkn] at h1
      rw [show n - (d + 1) = k by omega]
      have h2 := mul_nonneg (by linarith : 0 ≤ m - 1) (hgap k hkn)
      by_contra h3
      push Not at h3
      linarith [mul_pos (by linarith : 0 < m) h3]
  have hzero : ∀ k ≤ n, ∫ ω, wealth c R (ageRule c R z) k ω ∂P -
      ∫ ω, wealth c R Y k ω ∂P = 0 := by
    intro k hk
    have := hdown (n - k) (by omega)
    rw [show n - (n - k) = k by omega] at this
    exact le_antisymm this (hup k hk)
  have hYeq : ∀ k < n, ∀ᵐ ω ∂P, Y k ω = balance c R Y k ω := by
    intro k hk
    have h1 := hstep k hk
    rw [hzero (k + 1) (by omega), hzero k hk.le, mul_zero, zero_add] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (by linarith)
    have h3 : Integrable (fun ω => balance c R Y k ω - Y k ω) P :=
      ((hYi k hk.le).add (integrable_const _)).sub (hR.mean_step hc hY hk).1
    have h4 : 0 ≤ᵐ[P] fun ω => balance c R Y k ω - Y k ω := by
      filter_upwards [hY.constraints] with ω h
      exact sub_nonneg.2 (h k hk).2
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h4 h3).1 h2] with ω h5
    exact (sub_eq_zero.1 h5).symm
  filter_upwards [ae_forall_lt hYeq] with ω h
  have key : ∀ k ≤ n, wealth c R Y k ω = wealth c R (ageRule c R z) k ω := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [wealth_ageRule_succ, wealth_succ, h k (by omega), balance_eq, ih (by omega),
        hz k (by omega)]
      ring
  exact key n le_rfl

end AgeBasedAllocationDominatedRegularSaver
