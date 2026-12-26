/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Returns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The essential supremum of the balance

The essential supremum of a product of independent nonnegative variables is the product of the
essential suprema. For `n ≥ 2`, positive deposits and admissible returns it follows that the
balance of the all-stock rule at the second-to-last date has essential supremum `b`, and that the
balance of every feasible policy there is at most `b` almost surely.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ}
  {z : ℕ → ℝ} {n : ℕ}

theorem measure_lt_ne_zero {f : Ω → ℝ≥0∞} {a : ℝ≥0∞} (h : a < essSup f P) :
    P {ω | a < f ω} ≠ 0 := by
  intro h0
  refine absurd h (not_lt.2 (essSup_le_of_ae_le a ?_))
  change ∀ᵐ ω ∂P, f ω ≤ a
  rw [ae_iff]
  simpa only [not_le] using h0

theorem essSup_mul_of_indep {f g : Ω → ℝ≥0∞} (hfg : IndepFun f g P) :
    essSup (fun ω => f ω * g ω) P = essSup f P * essSup g P := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) ?_
  · filter_upwards [ENNReal.ae_le_essSup f, ENNReal.ae_le_essSup g] with ω h1 h2
    exact mul_le_mul' h1 h2
  · refine ENNReal.mul_le_of_forall_lt fun a ha b hb => ?_
    by_contra hlt
    push Not at hlt
    have h1 := hfg.measure_inter_preimage_eq_mul (Set.Ioi a) (Set.Ioi b) measurableSet_Ioi
      measurableSet_Ioi
    have h2 : P (f ⁻¹' Set.Ioi a ∩ g ⁻¹' Set.Ioi b) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 (ENNReal.ae_le_essSup (μ := P) fun ω => f ω * g ω))
      rintro ω ⟨h3, h4⟩ h5
      exact absurd (hlt.trans_le ((mul_le_mul' (le_of_lt h3) (le_of_lt h4)).trans h5))
        (lt_irrefl _)
    rw [h2] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact measure_lt_ne_zero ha h
    · exact measure_lt_ne_zero hb h

theorem essSup_add_const [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    essSup (fun ω => f ω + a) P = essSup f P + a := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) ?_
  · filter_upwards [ENNReal.ae_le_essSup f] with ω h
    exact add_le_add_left h a
  · have h1 := ENNReal.ae_le_essSup (μ := P) fun ω => f ω + a
    set s := essSup (fun ω => f ω + a) P
    have h2 : a ≤ s := by
      obtain ⟨ω, h⟩ := h1.exists
      exact le_add_self.trans h
    have h3 : essSup f P ≤ s - a := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [h1] with ω h
      exact ENNReal.le_sub_of_add_le_right ha h
    exact (add_le_add_left h3 a).trans (tsub_add_cancel_of_le h2).le

/-- The sum `∑_{j ≤ k} c_j u^(k-j)`. -/
noncomputable def balanceBound (c : ℕ → ℝ) (u : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (c j) * u ^ (k - j)

theorem balanceBound_zero (u : ℝ≥0∞) : balanceBound c u 0 = ENNReal.ofReal (c 0) := by
  simp [balanceBound]

theorem balanceBound_succ (u : ℝ≥0∞) (k : ℕ) :
    balanceBound c u (k + 1) = balanceBound c u k * u + ENNReal.ofReal (c (k + 1)) := by
  rw [balanceBound, Finset.sum_range_succ, balanceBound, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h : k + 1 - j = (k - j) + 1 := by
      have := Finset.mem_range.1 hj
      omega
    rw [h, pow_succ, mul_assoc]
  · simp

theorem maxBalance_eq (hn : 2 ≤ n) :
    maxBalance P n c R = balanceBound c (returnSup P R) (n - 2) := by
  rw [maxBalance, balanceBound, show n - 2 + 1 = n - 1 by omega]

theorem AdmissibleReturns.returnSup_eq (hR : AdmissibleReturns P n R) {i : ℕ} (hi : i < n) :
    essSup (fun ω => ENNReal.ofReal (R i ω)) P = returnSup P R :=
  ((hR.identical i hi).comp ENNReal.measurable_ofReal).essSup_eq

theorem AdmissibleReturns.le_returnSup (hR : AdmissibleReturns P n R) {i : ℕ} (hi : i < n) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (R i ω) ≤ returnSup P R := by
  rw [← hR.returnSup_eq hi]
  exact ENNReal.ae_le_essSup _

/-- The mean return is above `1`, so the essential supremum of the return is at least `1`. -/
theorem AdmissibleReturns.one_le_returnSup [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) : 1 ≤ returnSup P R := by
  by_contra h
  push Not at h
  have h1 : ∀ᵐ ω ∂P, R 0 ω ≤ 1 := by
    filter_upwards [ENNReal.ae_le_essSup (μ := P) fun ω => ENNReal.ofReal (R 0 ω)] with ω h2
    have h3 : ENNReal.ofReal (R 0 ω) ≤ ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact h2.trans h.le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h3
  have h2 := integral_mono_ae hR.integrable (integrable_const (1 : ℝ)) h1
  have h3 : ∫ _ω, (1 : ℝ) ∂P = 1 := by simp
  rw [h3] at h2
  exact absurd hR.one_lt_mean (not_lt.2 h2)

/-- For positive deposits and admissible returns, the balance of the all-stock rule at date `k < n`
has essential supremum `∑_{j ≤ k} c_j u^(k-j)`. -/
theorem AdmissibleReturns.essSup_balance [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (k : ℕ) (hk : k < n) :
    essSup (fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) k ω)) P =
      balanceBound c (returnSup P R) k := by
  have hX : Feasible P n c R (ageRule c R (fun _ => 1)) :=
    feasible_ageRule hc hR.positive fun _ _ => ⟨zero_le_one, le_rfl⟩
  induction k with
  | zero =>
    have h : (fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) 0 ω)) =
        fun _ => ENNReal.ofReal (c 0) := by
      funext ω; simp [balance, wealth]
    rw [h, essSup_const _ (IsProbabilityMeasure.ne_zero P), balanceBound_zero]
  | succ k ih =>
    have hk' : k < n := by omega
    have h1 : (fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) (k + 1) ω)) =ᵐ[P]
        fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) k ω) *
          ENNReal.ofReal (R k ω) + ENNReal.ofReal (c (k + 1)) := by
      filter_upwards [hX.wealth_nonneg hc hR.positive hk'.le, hR.positive k hk'] with ω h2 h3
      have h4 : 0 ≤ balance c R (ageRule c R (fun _ => 1)) k ω := by
        rw [balance_eq]; linarith [hc k hk']
      rw [balance_eq, wealth_ageRule_succ, ← ENNReal.ofReal_mul h4,
        ← ENNReal.ofReal_add (mul_nonneg h4 h3.le) (hc _ hk).le, balance_eq]
      congr 1
      ring
    have hpast : IsPast R k (balance c R (ageRule c R (fun _ => 1)) k) :=
      (hX.wealth_isPast hk'.le).add (IsPast.const _)
    have h2 : IndepFun (balance c R (ageRule c R (fun _ => 1)) k) (R k) P :=
      indepFun_of_dates hR.measurable hR.independent (S := Set.Iio k) (T := {k})
        (fun j hj => lt_trans hj hk') (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact hk')
        (fun j hj hj' => by
          rw [Set.mem_singleton_iff.1 hj'] at hj; exact absurd hj (lt_irrefl k))
        hpast.dependsOnDates (dependsOnDates_coord k)
    have h5 := essSup_mul_of_indep
      (f := fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) k ω))
      (g := fun ω => ENNReal.ofReal (R k ω))
      (h2.comp ENNReal.measurable_ofReal ENNReal.measurable_ofReal)
    rw [essSup_congr_ae h1, essSup_add_const _ ENNReal.ofReal_ne_top, h5, ih hk',
      hR.returnSup_eq hk', balanceBound_succ]

/-- For positive deposits and admissible returns, the balance of every feasible policy at date
`k < n` is at most `∑_{j ≤ k} c_j u^(k-j)` almost surely. -/
theorem AdmissibleReturns.balance_le [IsProbabilityMeasure P] (hR : AdmissibleReturns P n R)
    (hc : ∀ i < n, 0 < c i) (hX : Feasible P n c R X) (k : ℕ) (hk : k < n) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (balance c R X k ω) ≤ balanceBound c (returnSup P R) k := by
  induction k with
  | zero =>
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [balanceBound_zero]
    simp [balance, wealth]
  | succ k ih =>
    have hk' : k < n := by omega
    filter_upwards [ih hk', hX.wealth_nonneg hc hR.positive hk'.le, hX.constraints,
      hR.le_returnSup hk'] with ω h1 h2 h3 h5
    have h4 : 0 ≤ balance c R X k ω := by rw [balance_eq]; linarith [hc k hk']
    have h6 := (step_bounds (r := R k ω) (h3 k hk').1 (h3 k hk').2).2
    have h7 : (0 : ℝ) ≤ max 1 (R k ω) := le_trans zero_le_one (le_max_left _ _)
    have h8 : ENNReal.ofReal (max 1 (R k ω)) ≤ returnSup P R := by
      rcases le_total 1 (R k ω) with h | h
      · rw [max_eq_right h]; exact h5
      · rw [max_eq_left h, ENNReal.ofReal_one]; exact hR.one_le_returnSup
    calc ENNReal.ofReal (balance c R X (k + 1) ω)
        ≤ ENNReal.ofReal (balance c R X k ω * max 1 (R k ω) + c (k + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [balance_eq, wealth_succ]
          linarith
      _ = ENNReal.ofReal (balance c R X k ω) * ENNReal.ofReal (max 1 (R k ω)) +
            ENNReal.ofReal (c (k + 1)) := by
          rw [ENNReal.ofReal_add (mul_nonneg h4 h7) (hc _ hk).le, ENNReal.ofReal_mul h4]
      _ ≤ balanceBound c (returnSup P R) k * returnSup P R + ENNReal.ofReal (c (k + 1)) := by
          gcongr
      _ = _ := (balanceBound_succ _ _).symm

/-- For unit deposits `b = 1 + u + ⋯ + u^(n-2)`. -/
theorem maxBalance_unit (hc : ∀ i < n, c i = 1) :
    maxBalance P n c R = ∑ j ∈ Finset.range (n - 1), returnSup P R ^ j := by
  rw [maxBalance, ← Finset.sum_range_reflect (fun j => returnSup P R ^ j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range.1 hj
  rw [hc j (by omega), ENNReal.ofReal_one, one_mul, show n - 1 - 1 - j = n - 2 - j by omega]

end AgeBasedAllocationDominatedRegularSaver
