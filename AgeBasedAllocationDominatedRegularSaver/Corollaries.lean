/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Replacements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two corollaries for unit deposits

All facts about the replacement of the linear glide path (over `m + 2` dates with `m ≥ 1`) and of a
constant share, for independent returns.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R : ℕ → Ω → ℝ} {n m : ℕ} {s : ℝ}

theorem measure_pos_of_ae [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    0 < P {ω | p ω} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ᵐ ω ∂P, ¬ p ω := by
    rw [ae_iff]
    simpa only [not_not] using h0
  obtain ⟨ω, h2, h3⟩ := (h.and h1).exists
  exact h3 h2

/-- The replacement of the linear glide path over `m + 2` dates. -/
theorem AdmissibleReturns.glide_facts [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P (m + 2) R) (hm : 1 ≤ m) :
    let X : ℕ → Ω → ℝ := ageRule (fun _ => 1) R (glideShares (m + 2))
    let X' : ℕ → Ω → ℝ := shiftPolicy (fun _ => 1) R (glideShares (m + 2)) m
    let W : ℕ → Ω → ℝ := wealth (fun _ => 1) R X
    let W' : ℕ → Ω → ℝ := wealth (fun _ => 1) R X'
    let B : ℕ → Ω → ℝ := balance (fun _ => 1) R X
    (∀ᵐ ω ∂P, shiftAmount (fun _ => 1) R (glideShares (m + 2)) m ω =
      W m ω / (2 * (m + 2 : ℕ))) ∧
    (∀ j < m, X' j = X j) ∧
    (∀ᵐ ω ∂P, X' m ω = 2 * B m ω / (m + 2 : ℕ) - W m ω / (2 * (m + 2 : ℕ))) ∧
    (∀ᵐ ω ∂P, X' (m + 1) ω = B (m + 1) ω / (m + 2 : ℕ) + W m ω / (2 * (m + 2 : ℕ))) ∧
    Feasible P (m + 2) (fun _ => 1) R X' ∧
    Dominates P (W' (m + 2)) (W (m + 2)) ∧
    ∫ ω, W' (m + 2) ω ∂P = ∫ ω, W (m + 2) ω ∂P ∧
    (MemLp (R 0) 2 P →
      MemLp (W (m + 2)) 2 P ∧ MemLp (W' (m + 2)) 2 P ∧
      variance (W (m + 2)) P - variance (W' (m + 2)) P =
        variance (R 0) P * (∫ ω, W m ω ^ 2 ∂P) / (2 * ((m + 2 : ℕ) : ℝ) ^ 2)) := by
  intro X X' W W' B
  have hc : ∀ i < m + 2, (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) i := fun _ _ => one_pos
  have hz := glideShares_mem (n := m + 2) (by omega)
  have hi : m + 1 < m + 2 := by omega
  have hn : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hX : Feasible P (m + 2) (fun _ => 1) R X := feasible_ageRule hc hR.positive hz
  have hX' : Feasible P (m + 2) (fun _ => 1) R X' := feasible_shiftPolicy hc hR.positive hz hi
  have he : ∀ᵐ ω ∂P, shiftAmount (fun _ => 1) R (glideShares (m + 2)) m ω =
      W m ω / (2 * (m + 2 : ℕ)) := by
    filter_upwards [hX.wealth_nonneg hc hR.positive (k := m) (by omega)] with ω h
    exact shiftAmount_glide h
  refine ⟨he, fun j hj => shiftPolicy_of_lt m j hj, ?_, ?_, hX',
    hR.shift_dominates hc hz hi (measure_pos_of_ae (glide_active hm hR.positive)),
    hR.mean_shift hc hz hi, fun h2 => ⟨hR.memLp_wealth h2 hc hX le_rfl,
      hR.memLp_wealth h2 hc hX' le_rfl, ?_⟩⟩
  · filter_upwards [he] with ω h
    have h1 : X' m ω = _ := shiftPolicy_self m ω
    rw [h1, h, glideShares]
    congr 1
    push_cast
    ring
  · filter_upwards [he] with ω h
    have h1 : X' (m + 1) ω = _ := shiftPolicy_succ m ω
    rw [h1, h, glideShares]
    congr 1
    push_cast
    ring
  · have h1 := hR.variance_shift h2 hc hz hi (by
      filter_upwards [he] with ω h
      rw [h, shiftGap_glide]
      change 2 * (W m ω / (2 * (m + 2 : ℕ))) = W m ω / (m + 2 : ℕ)
      field_simp)
    refine Eq.trans h1 ?_
    have h3 : ∫ ω, shiftGap (fun _ => 1) R (glideShares (m + 2)) m ω ^ 2 ∂P =
        (∫ ω, W m ω ^ 2 ∂P) / ((m + 2 : ℕ) : ℝ) ^ 2 := by
      rw [← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      change shiftGap (fun _ => 1) R (glideShares (m + 2)) m ω ^ 2 = _
      rw [shiftGap_glide, div_pow]
    rw [h3, Finset.Ico_self, Finset.prod_empty]
    field_simp

/-- The replacement of a constant share. -/
theorem AdmissibleReturns.constant_facts [IsProbabilityMeasure P]
    (hR : AdmissibleReturns P n R) (hn : 3 ≤ n) (hs0 : 0 < s) (hs1 : s < 1) :
    let X : ℕ → Ω → ℝ := ageRule (fun _ => 1) R (fun _ => s)
    let X' : ℕ → Ω → ℝ := shiftPolicy (fun _ => 1) R (fun _ => s) 0
    let W : ℕ → Ω → ℝ := wealth (fun _ => 1) R X
    let W' : ℕ → Ω → ℝ := wealth (fun _ => 1) R X'
    (∀ ω, shiftAmount (fun _ => 1) R (fun _ => s) 0 ω = -min (s / 2) (1 - s)) ∧
    (∀ ω, X' 0 ω = s + min (s / 2) (1 - s)) ∧
    (∀ ω, X' 1 ω = s * balance (fun _ => 1) R X 1 ω - min (s / 2) (1 - s)) ∧
    (∀ j, 2 ≤ j → ∀ ω, X' j ω = s * balance (fun _ => 1) R X' j ω) ∧
    Feasible P n (fun _ => 1) R X' ∧
    Dominates P (W' n) (W n) ∧
    ∫ ω, W' n ω ∂P = ∫ ω, W n ω ∂P ∧
    (MemLp (R 0) 2 P →
      MemLp (W n) 2 P ∧ MemLp (W' n) 2 P ∧
      (s ≤ 2 / 3 →
        variance (W n) P - variance (W' n) P =
          s ^ 2 * variance (R 0) P / 2 *
            (∫ ω, (1 + s * (R 0 ω - 1)) ^ 2 ∂P) ^ (n - 2))) := by
  intro X X' W W'
  have hc : ∀ i < n, (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) i := fun _ _ => one_pos
  have hz : ∀ i < n, 0 ≤ (fun _ : ℕ => s) i ∧ (fun _ : ℕ => s) i ≤ 1 :=
    fun _ _ => ⟨hs0.le, hs1.le⟩
  have hi : 0 + 1 < n := by omega
  have hX : Feasible P n (fun _ => 1) R X := feasible_ageRule hc hR.positive hz
  have hX' : Feasible P n (fun _ => 1) R X' := feasible_shiftPolicy hc hR.positive hz hi
  have he := shiftAmount_const (R := R) hs0
  refine ⟨he, fun ω => ?_, fun ω => ?_, fun j hj ω => shiftPolicy_of_ge 0 j hj ω, hX',
    hR.shift_dominates hc hz hi
      (measure_pos_of_ae (Filter.Eventually.of_forall (const_active hs0 hs1))),
    hR.mean_shift hc hz hi, fun h2 => ⟨hR.memLp_wealth h2 hc hX le_rfl,
      hR.memLp_wealth h2 hc hX' le_rfl, fun hs => ?_⟩⟩
  · have h1 : X' 0 ω = _ := shiftPolicy_self 0 ω
    rw [h1, he]
    simp [balance, wealth]
  · have h1 : X' 1 ω = _ := shiftPolicy_succ 0 ω
    rw [h1, he, ← sub_eq_add_neg]
  · have h1 := hR.variance_shift h2 hc hz hi (Filter.Eventually.of_forall fun ω => by
      rw [he, shiftGap_const, min_eq_left (by linarith)]; ring)
    refine Eq.trans h1 ?_
    have h3 : ∀ j ∈ Finset.Ico (0 + 2) n, ∫ ω, (1 + s * (R j ω - 1)) ^ 2 ∂P =
        ∫ ω, (1 + s * (R 0 ω - 1)) ^ 2 ∂P := fun j hj =>
      ((hR.identical j (Finset.mem_Ico.1 hj).2).comp
        (u := fun x => (1 + s * (x - 1)) ^ 2) (by fun_prop)).integral_eq
    rw [Finset.prod_congr rfl h3, Finset.prod_const, Nat.card_Ico]
    simp only [shiftGap_const, integral_const, probReal_univ, one_smul, zero_add]
    ring

end AgeBasedAllocationDominatedRegularSaver
