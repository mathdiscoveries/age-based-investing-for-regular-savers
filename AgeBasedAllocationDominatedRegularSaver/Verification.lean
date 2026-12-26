/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.CashStock
public import AgeBasedAllocationDominatedRegularSaver.Marginal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The verification lemma

An age-based rule with a last share in `(0, 1)` is undominated when a supporting power utility
satisfies the first-order conditions at every date. Date `i` is compared with the last date through
the balance that the rule would have if the return of date `i` were `1`.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} {c : ℕ → ℝ} {R X : ℕ → Ω → ℝ} {z : ℕ → ℝ} {n N : ℕ}

/-! ### Identities and inequalities along one path -/

/-- The final wealth of any policy minus that of the rule, as a sum over dates. -/
theorem wealth_sub_ageRule (k : ℕ) (ω : Ω) :
    wealth c R X k ω - wealth c R (ageRule c R z) k ω =
      ∑ i ∈ Finset.range k, (X i ω - z i * balance c R X i ω) * (R i ω - 1) *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 + z j * (R j ω - 1)) := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
    have h1 : ∑ i ∈ Finset.range k, (X i ω - z i * balance c R X i ω) * (R i ω - 1) *
        ∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 + z j * (R j ω - 1)) =
        (∑ i ∈ Finset.range k, (X i ω - z i * balance c R X i ω) * (R i ω - 1) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 + z j * (R j ω - 1))) * (1 + z k * (R k ω - 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.1 hi; omega)]
      ring
    rw [Finset.sum_range_succ, h1, ← ih, Finset.Ico_self, Finset.prod_empty, wealth_ageRule_succ,
      wealth_succ, balance_eq]
    ring

/-- The returns with the return of date `i` replaced by the cash return `1`. -/
def cashAt (R : ℕ → Ω → ℝ) (i : ℕ) : ℕ → Ω → ℝ := fun j => if j = i then fun _ => 1 else R j

theorem cashAt_self (i : ℕ) : cashAt R i i = fun _ => 1 := by simp [cashAt]

theorem cashAt_of_ne {i j : ℕ} (h : j ≠ i) : cashAt R i j = R j := by simp [cashAt, h]

/-- The balance at date `N` is affine in the return of an earlier date `i`. -/
theorem balance_sub_cashAt {i : ℕ} (hi : i < N) (ω : Ω) :
    balance c R (ageRule c R z) N ω - balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω =
      z i * (balance c R (ageRule c R z) i ω *
        ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) * (R i ω - 1) := by
  have h1 : wealth c R (ageRule c R z) (i + 1) ω -
      wealth c (cashAt R i) (ageRule c (cashAt R i) z) (i + 1) ω =
      z i * balance c R (ageRule c R z) i ω * (R i ω - 1) := by
    have h2 : wealth c (cashAt R i) (ageRule c (cashAt R i) z) i ω =
        wealth c R (ageRule c R z) i ω :=
      wealth_ageRule_congr i fun j hj => by rw [cashAt_of_ne (by omega)]
    rw [wealth_ageRule_succ, wealth_ageRule_succ, h2, cashAt_self, balance_eq]
    ring
  have h3 := linear_difference (c := c) (m := i + 1) (n := N)
    (a := fun j => wealth c R (ageRule c R z) j ω)
    (b := fun j => wealth c (cashAt R i) (ageRule c (cashAt R i) z) j ω)
    (g := fun j => 1 + z j * (R j ω - 1)) (by omega) (fun j _ _ => wealth_ageRule_succ j ω)
    (fun j hj _ => by
      have h := wealth_ageRule_succ (c := c) (R := cashAt R i) (z := z) j ω
      rw [cashAt_of_ne (R := R) (show j ≠ i by omega)] at h
      exact h)
  simp only [h1] at h3
  rw [balance_eq, balance_eq]
  linear_combination h3

/-- The first-order comparison at one date. Here `Q + v (r - 1)` is the balance at the last date and
`y` is the deviation from the rule. -/
theorem marginal_comparison {Q v w y r γ : ℝ} (hγ : 0 < γ) (hQ : 0 < Q) (hr : 0 < r) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hB : 0 < Q + v * (r - 1)) (h : v = w * Q ∨ (y ≤ 0 ∧ v ≤ w * Q)) :
    y * ((Q + v * (r - 1)) ^ (-γ) * (r - 1)) ≤ y * (Q ^ (-γ) * marginal w γ r) := by
  have hG : 0 < 1 + w * (r - 1) := growth_pos hr hw0 hw1
  have e : Q ^ (-γ) * marginal w γ r = (Q * (1 + w * (r - 1))) ^ (-γ) * (r - 1) := by
    rw [marginal, Real.mul_rpow hQ.le hG.le]; ring
  rw [e]
  rcases h with h | ⟨hy, h⟩
  · rw [h, show Q + w * Q * (r - 1) = Q * (1 + w * (r - 1)) by ring]
  · refine mul_le_mul_of_nonpos_left ?_ hy
    have hQG : 0 < Q * (1 + w * (r - 1)) := mul_pos hQ hG
    rcases le_total 1 r with h1 | h1
    · refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      refine Real.rpow_le_rpow_of_nonpos hB ?_ (by linarith)
      nlinarith
    · refine mul_le_mul_of_nonpos_right ?_ (by linarith)
      refine Real.rpow_le_rpow_of_nonpos hQG ?_ (by linarith)
      nlinarith

theorem growth_le_max {s r : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 1 + s * (r - 1) ≤ max 1 r := by
  rcases le_total 1 r with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-! ### The lemma -/

variable [MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_of_extendedMean_ge {f g : Ω → ℝ} (hf : Integrable f P)
    (hg : AEStronglyMeasurable g P) (hp : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≠ ⊤)
    (h : extendedMean P f ≤ extendedMean P g) : Integrable g P := by
  refine integrable_of_parts hg hp fun h2 => ?_
  rw [extendedMean_of_integrable hf, extendedMean, h2, EReal.coe_ennreal_top, EReal.sub_top] at h
  exact EReal.coe_ne_bot _ (le_bot_iff.1 h)

/-- A function of the returns of the other dates times a mean-zero function of the return of date
`i` has mean zero. -/
theorem AdmissibleReturns.integral_mul_marginal [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) {i : ℕ} (hi : i < n) {w γ : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1)
    (hγ : 0 ≤ γ) (h0 : ∫ ω, marginal w γ (R 0 ω) ∂P = 0) {f : Ω → ℝ}
    (hf : DependsOnDates R {j | j < n ∧ j ≠ i} f) (hfi : Integrable f P) :
    Integrable (fun ω => f ω * marginal w γ (R i ω)) P ∧
      ∫ ω, f ω * marginal w γ (R i ω) ∂P = 0 := by
  have hm : DependsOnDates R {i} (fun ω => marginal w γ (R i ω)) := fun m hm =>
    (measurable_marginal w γ).comp (hm i rfl)
  have hind : IndepFun f (fun ω => marginal w γ (R i ω)) P :=
    indepFun_of_dates hR.measurable hR.independent (fun j hj => hj.1)
      (fun j hj => by rw [Set.mem_singleton_iff.1 hj]; exact hi)
      (fun j hj hj' => hj.2 (Set.mem_singleton_iff.1 hj')) hf hm
  have hi1 := integrable_marginal (hR.measurable i hi) (hR.integrable_return hi)
    (hR.positive i hi) hw0 hw1 hγ
  refine ⟨hind.integrable_mul hfi hi1, ?_⟩
  have h1 : ∫ ω, marginal w γ (R i ω) ∂P = ∫ ω, marginal w γ (R 0 ω) ∂P :=
    ((hR.identical i hi).comp (measurable_marginal w γ)).integral_eq
  rw [hind.integral_fun_mul_eq_mul_integral hfi.1 hi1.1, h1, h0, mul_zero]

/-- **Verification lemma.** Let the deposits be positive, let the returns be admissible and let the
shares lie in `[0, 1]`. Let `N` be the last of `N + 1` dates and `0 < z N < 1`. For every earlier
date `i` put `v_i = z_i B_i ∏_{i<j<N} G_j` and let `Q_i` be the balance at date `N` when the
return of date `i` is replaced by `1`. If for each `i < N` either `v_i = z_N Q_i`, or `z_i = 1` and
`v_i ≤ z_N Q_i`, almost surely, then the rule is undominated. -/
theorem AdmissibleReturns.undominated_of_conditions [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P (N + 1) R) (hc : ∀ i < N + 1, 0 < c i)
    (hz : ∀ i < N + 1, 0 ≤ z i ∧ z i ≤ 1) (hN0 : 0 < z N) (hN1 : z N < 1)
    (hcond : ∀ i < N, ∀ᵐ ω ∂P,
      z i * (balance c R (ageRule c R z) i ω *
          ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) =
        z N * balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ∨
      (z i = 1 ∧ z i * (balance c R (ageRule c R z) i ω *
          ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) ≤
        z N * balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω)) :
    ¬ IsDominated P (N + 1) c R (ageRule c R z) := by
  have hX : Feasible P (N + 1) c R (ageRule c R z) := feasible_ageRule hc hR.positive hz
  refine not_isDominated_of_eq hc N.succ_pos hR.measurable hR.positive hX fun Y hY hD => ?_
  obtain ⟨γ, hγ, hγ0⟩ := exists_exponent (hR.measurable 0 N.succ_pos) hR.integrable
    (hR.positive 0 N.succ_pos) hR.one_lt_mean hR.loss_possible hN0 hN1
  obtain ⟨U, hU⟩ := exists_power_utility γ
  have hcN := hc N (by omega)
  -- positivity of the balances
  have hposi : ∀ i, ∀ j < N + 1, ∀ᵐ ω ∂P, 0 < cashAt R i j ω := by
    intro i j hj
    by_cases h : j = i
    · subst h
      exact Filter.Eventually.of_forall fun ω => by rw [cashAt_self]; exact one_pos
    · rw [cashAt_of_ne h]; exact hR.positive j hj
  have hQ : ∀ i, ∀ᵐ ω ∂P, c N ≤ balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω := by
    intro i
    filter_upwards [(feasible_ageRule hc (hposi i) hz).wealth_nonneg hc (hposi i)
      (show N ≤ N + 1 by omega)] with ω h
    rw [balance_eq]; linarith
  have hB : ∀ᵐ ω ∂P, c N ≤ balance c R (ageRule c R z) N ω := by
    filter_upwards [hX.wealth_nonneg hc hR.positive (show N ≤ N + 1 by omega)] with ω h
    rw [balance_eq]; linarith
  -- the weight of the marginal value of date `i`
  let T : ℕ → Ω → ℝ := fun i ω =>
    if i = N then (Y N ω - z N * balance c R Y N ω) * balance c R (ageRule c R z) N ω ^ (-γ)
    else (Y i ω - z i * balance c R Y i ω) *
      (∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) *
      ((1 + z N * (R N ω - 1)) * (1 + z N * (R N ω - 1)) ^ (-γ)) *
      balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ)
  have hTdep : ∀ i < N + 1, DependsOnDates R {j | j < N + 1 ∧ j ≠ i} (T i) := by
    intro i hi
    have p1 := hY.isPast hi
    have p2 := hY.wealth_isPast (show i ≤ N + 1 by omega)
    have p3 := hX.wealth_isPast (show i ≤ N + 1 by omega)
    intro m hm
    have hYi : Measurable (fun ω => Y i ω - z i * balance c R Y i ω) := by
      have h1 : Measurable (Y i) :=
        p1.measurable fun j hj => hm j ⟨by omega, by omega⟩
      have h2 : Measurable (wealth c R Y i) :=
        p2.measurable fun j hj => hm j ⟨by omega, by omega⟩
      exact h1.sub ((h2.add_const (c i)).const_mul (z i))
    by_cases h : i = N
    · subst h
      have h2 : Measurable (wealth c R (ageRule c R z) i) :=
        p3.measurable fun j hj => hm j ⟨by omega, by omega⟩
      have h3 : T i = fun ω => (Y i ω - z i * balance c R Y i ω) *
          balance c R (ageRule c R z) i ω ^ (-γ) := by funext ω; simp [T]
      rw [h3]
      exact hYi.mul ((h2.add_const (c i)).pow_const (-γ))
    · have h3 : T i = fun ω => (Y i ω - z i * balance c R Y i ω) *
          (∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) *
          ((1 + z N * (R N ω - 1)) * (1 + z N * (R N ω - 1)) ^ (-γ)) *
          balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ) := by
        funext ω; simp [T, h]
      have h4 : Measurable
          (fun ω => ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) :=
        Finset.measurable_fun_prod _ fun j hj => by
          have hj' := Finset.mem_Ico.1 hj
          exact (((hm j ⟨by omega, by omega⟩).sub_const 1).const_mul (z j)).const_add 1
      have h5 : Measurable (fun ω => 1 + z N * (R N ω - 1)) :=
        (((hm N ⟨by omega, by omega⟩).sub_const 1).const_mul (z N)).const_add 1
      have h6 : Measurable (wealth c (cashAt R i) (ageRule c (cashAt R i) z) N) := by
        refine (IsPast.wealth (n := N) le_rfl fun j hj =>
          (isPast_ageRule j).mono hj.le).measurable fun j hj => ?_
        by_cases h7 : j = i
        · subst h7; rw [cashAt_self]; exact measurable_const
        · rw [cashAt_of_ne h7]; exact hm j ⟨by omega, h7⟩
      rw [h3]
      exact ((hYi.mul h4).mul (h5.mul (h5.pow_const (-γ)))).mul
        ((h6.add_const (c N)).pow_const (-γ))
  have hTint : ∀ i < N + 1, Integrable (T i) P := by
    intro i hi
    set C := (∑ j ∈ Finset.range i, c j) + c i
    set K := (1 - z N) ^ (-γ)
    set L := c N ^ (-γ)
    have hC : 0 ≤ C := add_nonneg (Finset.sum_nonneg fun j hj =>
      (hc j (by have := Finset.mem_range.1 hj; omega)).le) (hc i hi).le
    have hK : 0 ≤ K := Real.rpow_nonneg (by linarith) _
    have hL : 0 ≤ L := Real.rpow_nonneg hcN.le _
    have hmax : ∀ r : ℝ, 1 ≤ max 1 r := fun r => le_max_left _ _
    refine (hR.integrable_prod.const_mul (C * L + C * K * L)).mono'
      ((hTdep i hi).measurable' hR.measurable fun j hj => hj.1).aestronglyMeasurable ?_
    filter_upwards [ae_forall_lt hR.positive, hY.constraints, hB, hQ i] with ω h1 h2 h3 h4
    have hP : ∀ s : Finset ℕ, 1 ≤ ∏ j ∈ s, max 1 (R j ω) := fun s =>
      Finset.one_le_prod₀ fun j _ => hmax _
    obtain ⟨h5, h6⟩ := h2 i hi
    have hBY : 0 ≤ balance c R Y i ω := h5.trans h6
    have hBY' : balance c R Y i ω ≤ C * ∏ j ∈ Finset.range i, max 1 (R j ω) := by
      have h7 := (wealth_bounds hc h1 h2 i (by omega)).2.2
      rw [balance_eq, add_mul]
      have h8 : c i ≤ c i * ∏ j ∈ Finset.range i, max 1 (R j ω) :=
        le_mul_of_one_le_right (hc i hi).le (hP _)
      linarith
    have hy : |Y i ω - z i * balance c R Y i ω| ≤ C * ∏ j ∈ Finset.range i, max 1 (R j ω) := by
      refine le_trans ?_ hBY'
      have h7 := mul_nonneg (hz i hi).1 hBY
      have h8 := mul_le_of_le_one_left hBY (hz i hi).2
      rw [abs_le]
      constructor <;> linarith
    have hprod : 0 ≤ ∏ j ∈ Finset.range (N + 1), max 1 (R j ω) := le_trans zero_le_one (hP _)
    by_cases h : i = N
    · subst h
      have e : T i ω = (Y i ω - z i * balance c R Y i ω) *
          balance c R (ageRule c R z) i ω ^ (-γ) := by simp [T]
      have h7 : balance c R (ageRule c R z) i ω ^ (-γ) ≤ L :=
        Real.rpow_le_rpow_of_nonpos hcN h3 (by linarith)
      have h8 : 0 ≤ balance c R (ageRule c R z) i ω ^ (-γ) :=
        Real.rpow_nonneg (hcN.le.trans h3) _
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg h8]
      have h9 : ∏ j ∈ Finset.range i, max 1 (R j ω) ≤
          ∏ j ∈ Finset.range (i + 1), max 1 (R j ω) := by
        rw [Finset.prod_range_succ]
        exact le_mul_of_one_le_right (le_trans zero_le_one (hP _)) (hmax _)
      calc _ ≤ (C * ∏ j ∈ Finset.range i, max 1 (R j ω)) * L :=
            mul_le_mul hy h7 h8 (mul_nonneg hC (le_trans zero_le_one (hP _)))
        _ ≤ (C * ∏ j ∈ Finset.range (i + 1), max 1 (R j ω)) * L := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hK) hL) hprod]
    · have hiN : i < N := by omega
      have e : T i ω = (Y i ω - z i * balance c R Y i ω) *
          (∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) *
          ((1 + z N * (R N ω - 1)) * (1 + z N * (R N ω - 1)) ^ (-γ)) *
          balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ) := by simp [T, h]
      have hG : ∀ j < N + 1, 0 < 1 + z j * (R j ω - 1) := fun j hj =>
        growth_pos (h1 j hj) (hz j hj).1 (hz j hj).2
      have hβ0 : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)) :=
        Finset.prod_nonneg fun j hj => (hG j (by have := Finset.mem_Ico.1 hj; omega)).le
      have hβ1 : ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)) ≤
          ∏ j ∈ Finset.Ico (i + 1) N, max 1 (R j ω) :=
        Finset.prod_le_prod₀
          (fun j hj => (hG j (by have := Finset.mem_Ico.1 hj; omega)).le)
          fun j hj => growth_le_max (hz j (by have := Finset.mem_Ico.1 hj; omega)).1
            (hz j (by have := Finset.mem_Ico.1 hj; omega)).2
      have hGN := hG N (by omega)
      have h7 : (1 + z N * (R N ω - 1)) ^ (-γ) ≤ K :=
        Real.rpow_le_rpow_of_nonpos (by linarith)
          (by nlinarith [mul_pos hN0 (h1 N (by omega))]) (by linarith)
      have h7' : 0 ≤ (1 + z N * (R N ω - 1)) ^ (-γ) := Real.rpow_nonneg hGN.le _
      have h8 : (1 + z N * (R N ω - 1)) * (1 + z N * (R N ω - 1)) ^ (-γ) ≤ max 1 (R N ω) * K :=
        mul_le_mul (growth_le_max hN0.le hN1.le) h7 h7' (le_trans zero_le_one (hmax _))
      have h8' := mul_nonneg hGN.le h7'
      have h9 : balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ) ≤ L :=
        Real.rpow_le_rpow_of_nonpos hcN h4 (by linarith)
      have h9' : 0 ≤ balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ) :=
        Real.rpow_nonneg (hcN.le.trans h4) _
      have hsplit : (∏ j ∈ Finset.range i, max 1 (R j ω)) *
          (∏ j ∈ Finset.Ico (i + 1) N, max 1 (R j ω)) * max 1 (R N ω) ≤
          ∏ j ∈ Finset.range (N + 1), max 1 (R j ω) := by
        rw [Finset.prod_range_succ]
        refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (hmax _))
        rw [← Finset.prod_range_mul_prod_Ico _ (show i + 1 ≤ N by omega), Finset.prod_range_succ]
        refine mul_le_mul_of_nonneg_right ?_ (le_trans zero_le_one (hP _))
        exact le_mul_of_one_le_right (le_trans zero_le_one (hP _)) (hmax _)
      have hp1 := le_trans zero_le_one (hP (Finset.range i))
      have hp2 := le_trans zero_le_one (hP (Finset.Ico (i + 1) N))
      have hp3 := le_trans zero_le_one (hmax (R N ω))
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg h8',
        abs_of_nonneg h9']
      calc _ ≤ (C * ∏ j ∈ Finset.range i, max 1 (R j ω)) *
              (∏ j ∈ Finset.Ico (i + 1) N, max 1 (R j ω)) * (max 1 (R N ω) * K) * L := by
            gcongr
        _ = (C * K * L) * ((∏ j ∈ Finset.range i, max 1 (R j ω)) *
              (∏ j ∈ Finset.Ico (i + 1) N, max 1 (R j ω)) * max 1 (R N ω)) := by ring
        _ ≤ (C * K * L) * ∏ j ∈ Finset.range (N + 1), max 1 (R j ω) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC hL) hprod]
  -- each term has mean zero
  have hterm := fun i (hi : i < N + 1) =>
    hR.integral_mul_marginal hi hN0.le hN1 hγ.le hγ0 (hTdep i hi) (hTint i hi)
  have hsumint : Integrable
      (fun ω => ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω)) P :=
    integrable_finsetSum _ fun i hi => (hterm i (Finset.mem_range.1 hi)).1
  have hsum0 : ∫ ω, ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun i hi => (hterm i (Finset.mem_range.1 hi)).1]
    exact Finset.sum_eq_zero fun i hi => (hterm i (Finset.mem_range.1 hi)).2
  -- the first-order bound
  have hfoc : ∀ᵐ ω ∂P, wealth c R (ageRule c R z) (N + 1) ω ^ (-γ) *
      (wealth c R Y (N + 1) ω - wealth c R (ageRule c R z) (N + 1) ω) ≤
      ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω) := by
    have hcond' : ∀ᵐ ω ∂P, ∀ i < N, _ := ae_forall_lt hcond
    have hQ' : ∀ᵐ ω ∂P, ∀ i, c N ≤ balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω :=
      ae_all_iff.2 hQ
    filter_upwards [ae_forall_lt hR.positive, hY.constraints, hB, hQ', hcond']
      with ω h1 h2 h3 h4 h5
    have hG : ∀ j < N + 1, 0 < 1 + z j * (R j ω - 1) := fun j hj =>
      growth_pos (h1 j hj) (hz j hj).1 (hz j hj).2
    have hGN := hG N (by omega)
    have hBN : 0 < balance c R (ageRule c R z) N ω := hcN.trans_le h3
    have hWN : wealth c R (ageRule c R z) (N + 1) ω =
        balance c R (ageRule c R z) N ω * (1 + z N * (R N ω - 1)) := wealth_ageRule_succ N ω
    rw [wealth_sub_ageRule, Finset.mul_sum, hWN, Real.mul_rpow hBN.le hGN.le]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases h : i = N
    · subst h
      have e : T i ω = (Y i ω - z i * balance c R Y i ω) *
          balance c R (ageRule c R z) i ω ^ (-γ) := by simp [T]
      rw [e, Finset.Ico_self, Finset.prod_empty, marginal]
      exact le_of_eq (by ring)
    · have hiN : i < N := by omega
      have e : T i ω = (Y i ω - z i * balance c R Y i ω) *
          (∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) *
          ((1 + z N * (R N ω - 1)) * (1 + z N * (R N ω - 1)) ^ (-γ)) *
          balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω ^ (-γ) := by simp [T, h]
      have hβ0 : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)) :=
        Finset.prod_nonneg fun j hj => (hG j (by have := Finset.mem_Ico.1 hj; omega)).le
      have hlin := balance_sub_cashAt (c := c) (R := R) (z := z) hiN ω
      have hcmp := marginal_comparison (y := Y i ω - z i * balance c R Y i ω) (w := z N)
        (r := R i ω) (v := z i * (balance c R (ageRule c R z) i ω *
          ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1)))) hγ (hcN.trans_le (h4 i))
        (h1 i hi') hN0.le hN1.le (by rw [← hlin]; linarith) (by
          rcases h5 i hiN with h6 | ⟨h6, h7⟩
          · exact Or.inl h6
          · refine Or.inr ⟨?_, h7⟩
            rw [h6, one_mul]
            exact sub_nonpos.2 (h2 i hi').2)
      rw [show balance c (cashAt R i) (ageRule c (cashAt R i) z) N ω +
          z i * (balance c R (ageRule c R z) i ω *
            ∏ j ∈ Finset.Ico (i + 1) N, (1 + z j * (R j ω - 1))) * (R i ω - 1) =
          balance c R (ageRule c R z) N ω by rw [← hlin]; ring] at hcmp
      have hK := mul_nonneg hβ0
        (mul_nonneg hGN.le (Real.rpow_nonneg hGN.le (-γ)))
      have h8 := mul_le_mul_of_nonneg_right hcmp hK
      rw [e, Finset.prod_Ico_succ_top (by omega)]
      refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_)) <;> ring
  -- the wealth of the rule is bounded below
  set W := wealth c R (ageRule c R z) (N + 1)
  set W' := wealth c R Y (N + 1)
  have hWi : Integrable W P :=
    hX.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod le_rfl
  have hWi' : Integrable W' P :=
    hY.integrable_wealth hc hR.measurable hR.positive hR.integrable_prod le_rfl
  have hWp : ∀ᵐ ω ∂P, 0 < W ω := hX.wealth_pos hc hR.positive N.succ_pos le_rfl
  have hWp' : ∀ᵐ ω ∂P, 0 < W' ω := hY.wealth_pos hc hR.positive N.succ_pos le_rfl
  have hδ : 0 < c N * (1 - z N) := mul_pos hcN (by linarith)
  have hWδ : ∀ᵐ ω ∂P, c N * (1 - z N) ≤ W ω := by
    filter_upwards [hB, hR.positive N (by omega)] with ω h1 h2
    have e : W ω = balance c R (ageRule c R z) N ω * (1 + z N * (R N ω - 1)) :=
      wealth_ageRule_succ N ω
    rw [e]
    exact mul_le_mul h1 (by nlinarith [mul_pos hN0 h2]) (by linarith) (hcN.le.trans h1)
  have hmono := power_monotoneOn hγ hU
  have hconc := power_concaveOn hγ hU
  have hUW : Integrable (fun ω => U (W ω)) P := by
    refine integrable_of_le_of_le (aestronglyMeasurable_utility hconc hWi.1 hWp)
      (g₁ := fun _ => U (c N * (1 - z N)))
      (g₂ := fun ω => U (c N * (1 - z N)) +
        (c N * (1 - z N)) ^ (-γ) * (W ω - c N * (1 - z N))) ?_ ?_ (integrable_const _)
      ((integrable_const _).add ((hWi.sub (integrable_const _)).const_mul _))
    · filter_upwards [hWδ, hWp] with ω h1 h2 using hmono hδ h2 h1
    · filter_upwards [hWp] with ω h2 using tangent_le hγ hU hδ h2
  have hweak := hD.1 U hmono hconc
  have hUW' : Integrable (fun ω => U (W' ω)) P :=
    integrable_of_extendedMean_ge hUW (aestronglyMeasurable_utility hconc hWi'.1 hWp')
      (lintegral_utility_ne_top hmono hconc hWi' hWp') hweak
  rw [extendedMean_of_integrable hUW, extendedMean_of_integrable hUW', EReal.coe_le_coe_iff]
    at hweak
  have hub : ∀ᵐ ω ∂P, U (W' ω) ≤
      U (W ω) + ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω) := by
    filter_upwards [hWp, hWp', hfoc] with ω h1 h2 h3
    exact (tangent_le hγ hU h1 h2).trans (by linarith)
  have hint2 : ∫ ω, U (W ω) + ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω) ∂P =
      ∫ ω, U (W ω) ∂P := by
    rw [integral_add hUW hsumint, hsum0, add_zero]
  have hae := (integral_eq_iff_of_ae_le hUW' (hUW.add hsumint) hub).1
    (le_antisymm (integral_mono_ae hUW' (hUW.add hsumint) hub) (by
      refine le_trans (le_of_eq ?_) hweak
      exact hint2))
  filter_upwards [hWp, hWp', hfoc, hae] with ω h1 h2 h3 h4
  by_contra h5
  have h6 := tangent_lt hγ hU h1 h2 h5
  have h7 : U (W' ω) = U (W ω) +
      ∑ i ∈ Finset.range (N + 1), T i ω * marginal (z N) γ (R i ω) := h4
  linarith

end AgeBasedAllocationDominatedRegularSaver
