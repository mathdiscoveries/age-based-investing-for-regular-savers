/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AgeBasedAllocationDominatedRegularSaver.Corollaries
public import AgeBasedAllocationDominatedRegularSaver.TwoPoint
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The compared theorems

The eleven theorems stated in `Challenge.lean`, proved from the modules of this library. Dates are
numbered from `0` to `n - 1`.
-/

@[expose] public section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- **Headline (Theorem 1 and the named rules).** Let `n ≥ 3`, let all deposits `c 0, …, c (n - 1)`
be positive, and let the returns be admissible. Then:

* an age-based rule with shares `z 0, …, z (n - 1)` in `[0, 1]` is undominated among all feasible
  history-dependent policies if and only if it is all cash, or it is all stock before the last date
  and its last share is at least the cutoff `b / (b + c_n)` (read as `1` if `b = ∞`);
* the linear glide path is dominated;
* every constant share strictly between `0` and `1` is dominated. -/
theorem age_rule_classification.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 3 ≤ n) (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P n R) :
    (∀ z : ℕ → ℝ, (∀ i < n, 0 ≤ z i ∧ z i ≤ 1) →
      (¬ IsDominated P n c R (ageRule c R z) ↔
        (∀ i < n, z i = 0) ∨
          ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)))) ∧
    IsDominated P n c R (ageRule c R (glideShares n)) ∧
    ∀ s : ℝ, 0 < s → s < 1 → IsDominated P n c R (ageRule c R (fun _ => s)) :=
  ⟨fun _ hz => hR.undominated_iff hn hc hz, hR.glide_dominated hn hc,
    fun _ h0 h1 => hR.constant_dominated hn hc h0 h1⟩

/-- **Age-based rules are what they should be.** The rule `ageRule c R z` holds the share `z i` of
its own balance at every date, it is the only policy over the dates `0, …, n - 1` that does so, and
it is feasible when the shares lie in `[0, 1]`, the deposits are positive and the returns are
almost surely positive. -/
theorem ageRule_characterization.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i) (R : ℕ → Ω → ℝ)
    (hpos : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω) (z : ℕ → ℝ) (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) :
    (∀ i ω, ageRule c R z i ω = z i * balance c R (ageRule c R z) i ω) ∧
    (∀ X : ℕ → Ω → ℝ, (∀ i < n, ∀ ω, X i ω = z i * balance c R X i ω) →
      ∀ i < n, X i = ageRule c R z i) ∧
    Feasible P n c R (ageRule c R z) :=
  ⟨fun i ω => ageRule_apply i ω, fun _ h => eq_ageRule h, feasible_ageRule hc hpos hz⟩

/-- **The number `b` bounds the balance at the second-to-last date.** Let `n ≥ 2`, let the deposits
be positive and the returns admissible. Under the all-stock rule the balance at the second-to-last
date has essential supremum `b`, and for every feasible policy the balance there is at most `b`
almost surely. For unit deposits `b = 1 + u + ⋯ + u^(n-2)`, and the cutoff is `b / (b + 1)`
if `b < ∞`. -/
theorem maxBalance_characterization.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 2 ≤ n) (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P n R) :
    essSup (fun ω => ENNReal.ofReal (balance c R (ageRule c R (fun _ => 1)) (n - 2) ω)) P =
      maxBalance P n c R ∧
    (∀ X : ℕ → Ω → ℝ, Feasible P n c R X →
      ∀ᵐ ω ∂P, ENNReal.ofReal (balance c R X (n - 2) ω) ≤ maxBalance P n c R) ∧
    ((∀ i < n, c i = 1) →
      maxBalance P n c R = ∑ j ∈ Finset.range (n - 1), returnSup P R ^ j ∧
      (maxBalance P n c R ≠ ⊤ →
        cutoffShare P n c R =
          (maxBalance P n c R).toReal / ((maxBalance P n c R).toReal + 1))) := by
  refine ⟨?_, fun X hX => ?_, fun h1 => ⟨maxBalance_unit h1, fun hb => ?_⟩⟩
  · rw [maxBalance_eq hn]
    exact hR.essSup_balance hc (n - 2) (by omega)
  · rw [maxBalance_eq hn]
    exact hR.balance_le hc hX (n - 2) (by omega)
  · rw [cutoffShare, h1 (n - 1) (by omega)]
    split_ifs with h
    · exact absurd h hb
    · rfl

/-- **Theorem 2 (the explicit better policy).** Let the deposits be positive and the returns
admissible, take an age-based rule with shares in `[0, 1]` over `n` dates, and two consecutive
dates `i` and `i + 1` among them (so `n ≥ 2`). The policy `shiftPolicy c R z i` equals the rule
before date `i`, holds `z_i B_i - e` at date `i` and `z_{i+1} B_{i+1} + e` at date `i + 1`, where
`B_i` and `B_{i+1}` are the balances of the original rule, and holds the shares `z_j` of its own
balance at the later dates. It is feasible, and it dominates the rule if `P(e ≠ 0) > 0`. -/
theorem two_date_shift_dominates.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P n R) (z : ℕ → ℝ)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1) (i : ℕ) (hi : i + 1 < n) :
    (∀ j < i, shiftPolicy c R z i j = ageRule c R z j) ∧
    (∀ ω, shiftPolicy c R z i i ω =
      z i * balance c R (ageRule c R z) i ω - shiftAmount c R z i ω) ∧
    (∀ ω, shiftPolicy c R z i (i + 1) ω =
      z (i + 1) * balance c R (ageRule c R z) (i + 1) ω + shiftAmount c R z i ω) ∧
    (∀ j, i + 2 ≤ j → ∀ ω, shiftPolicy c R z i j ω =
      z j * balance c R (shiftPolicy c R z i) j ω) ∧
    Feasible P n c R (shiftPolicy c R z i) ∧
    (0 < P {ω | shiftAmount c R z i ω ≠ 0} →
      Dominates P (wealth c R (shiftPolicy c R z i) n) (wealth c R (ageRule c R z) n)) :=
  ⟨fun j hj => shiftPolicy_of_lt i j hj, shiftPolicy_self i, shiftPolicy_succ i,
    fun j hj ω => shiftPolicy_of_ge i j hj ω, feasible_shiftPolicy hc hR.positive hz hi,
    hR.shift_dominates hc hz hi⟩

/-- **Theorem 2, last sentence.** Let `n ≥ 3`, let the deposits be positive and the returns
admissible. If an age-based rule with shares in `[0, 1]` is neither all cash nor all stock before
the last date with a last share at least the cutoff, then for some two consecutive dates `i` and
`i + 1` the shift of Theorem 2 has `P(e ≠ 0) > 0`. -/
theorem exists_active_shift.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 3 ≤ n) (c : ℕ → ℝ) (hc : ∀ i < n, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P n R) (z : ℕ → ℝ)
    (hz : ∀ i < n, 0 ≤ z i ∧ z i ≤ 1)
    (hlist : ¬ ((∀ i < n, z i = 0) ∨
      ((∀ i < n - 1, z i = 1) ∧ cutoffShare P n c R ≤ z (n - 1)))) :
    ∃ i, i + 1 < n ∧ 0 < P {ω | shiftAmount c R z i ω ≠ 0} :=
  hR.exists_active hn hc hz hlist

/-- **Corollary (linear glide path).** Let `n ≥ 3`, let every deposit be `1` and let the returns be
admissible. Let `X` be the linear glide path and `X'` the policy of Theorem 2 for the last two
dates. Almost surely `e = W_{n-2} / (2n)`. The policy `X'` equals `X` before the last two dates,
and almost surely it holds `2 B_{n-1} / n - W_{n-2} / (2n)` at the second-to-last date and
`B_n / n + W_{n-2} / (2n)` at the last date, where the wealth and the balances are those of the
glide path. It is feasible, it dominates the glide path, and the mean of final wealth is unchanged.
If `R 0` has a finite variance, both final wealths have finite variances, and the variance falls by
exactly `Var(R 0) * E[W_{n-2}^2] / (2 n^2)`. -/
theorem glide_path_replacement.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 3 ≤ n) (R : ℕ → Ω → ℝ)
    (hR : AdmissibleReturns P n R) :
    let X : ℕ → Ω → ℝ := ageRule (fun _ => 1) R (glideShares n)
    let X' : ℕ → Ω → ℝ := shiftPolicy (fun _ => 1) R (glideShares n) (n - 2)
    let W : ℕ → Ω → ℝ := wealth (fun _ => 1) R X
    let W' : ℕ → Ω → ℝ := wealth (fun _ => 1) R X'
    let B : ℕ → Ω → ℝ := balance (fun _ => 1) R X
    (∀ᵐ ω ∂P, shiftAmount (fun _ => 1) R (glideShares n) (n - 2) ω = W (n - 2) ω / (2 * n)) ∧
    (∀ j < n - 2, X' j = X j) ∧
    (∀ᵐ ω ∂P, X' (n - 2) ω = 2 * B (n - 2) ω / n - W (n - 2) ω / (2 * n)) ∧
    (∀ᵐ ω ∂P, X' (n - 1) ω = B (n - 1) ω / n + W (n - 2) ω / (2 * n)) ∧
    Feasible P n (fun _ => 1) R X' ∧
    Dominates P (W' n) (W n) ∧
    ∫ ω, W' n ω ∂P = ∫ ω, W n ω ∂P ∧
    (MemLp (R 0) 2 P →
      MemLp (W n) 2 P ∧ MemLp (W' n) 2 P ∧
      variance (W n) P - variance (W' n) P =
        variance (R 0) P * (∫ ω, W (n - 2) ω ^ 2 ∂P) / (2 * (n : ℝ) ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact hR.glide_facts (by omega)

/-- **Corollary (constant share).** Let `n ≥ 3`, let every deposit be `1`, let the returns be
admissible, and let `0 < s < 1`. Let `X` be the rule with the constant share `s`, let `X'` be the
policy of Theorem 2 for the first two dates, and put `f = min (s / 2) (1 - s)`. Then `e = -f`. The
policy `X'` holds `s + f` at the first date, `s B_2 - f` at the second date, where `B_2` is the
balance of the original rule, and the share `s` of its own balance at every later date. It is
feasible, it dominates the constant share, and the mean of final wealth is unchanged. If `R 0` has
a finite variance, both final wealths have finite variances, and for `s ≤ 2 / 3` the variance falls
by exactly `(s^2 Var(R 0) / 2) * E[(1 + s (R 0 - 1))^2]^(n-2)`. -/
theorem constant_share_replacement.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 3 ≤ n) (R : ℕ → Ω → ℝ)
    (hR : AdmissibleReturns P n R) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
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
            (∫ ω, (1 + s * (R 0 ω - 1)) ^ 2 ∂P) ^ (n - 2))) :=
  hR.constant_facts hn hs0 hs1

/-- **Corollary (numerical example).** For three unit deposits and independent returns equal to
`1 / 2` or `2` with probability `1 / 2` each, the replacement lowers the variance of the final
wealth of the linear glide path by exactly `17 / 256`. -/
theorem glide_path_variance_example.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : ℕ → Ω → ℝ) (hmeas : ∀ i < 3, Measurable (R i))
    (hindep : iIndepFun (fun (i : Fin 3) => R i.val) P)
    (hlaw : ∀ i < 3, P {ω | R i ω = 1 / 2} = 1 / 2 ∧ P {ω | R i ω = 2} = 1 / 2) :
    variance (wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares 3)) 3) P -
      variance (wealth (fun _ => 1) R (shiftPolicy (fun _ => 1) R (glideShares 3) 1) 3) P =
        17 / 256 := by
  have hR : AdmissibleReturns P 3 R := two_point_admissible (by omega) hmeas hindep hlaw
  have hmean := fun f =>
    two_point_mean (hmeas 0 (by omega)) (hlaw 0 (by omega)).1 (hlaw 0 (by omega)).2 f
  have h2 : MemLp (R 0) 2 P :=
    (memLp_two_iff_integrable_sq (hmeas 0 (by omega)).aestronglyMeasurable).2
      (hmean fun x => x ^ 2).1
  have h := ((hR.glide_facts (m := 1) le_rfl).2.2.2.2.2.2.2 h2).2.2
  have e : ∀ ω, wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares (1 + 2))) 1 ω =
      R 0 ω := by
    intro ω
    rw [wealth_ageRule_succ (i := 0)]
    simp [wealth, glideShares]
  have h3 : ∫ ω, R 0 ω ∂P = (1 / 2 + 2) / 2 := (hmean id).2
  have h4 : ∫ ω, R 0 ω ^ 2 ∂P = ((1 / 2) ^ 2 + 2 ^ 2) / 2 := (hmean fun x => x ^ 2).2
  have h5 : variance (R 0) P = 9 / 16 := by
    rw [variance_eq_sub h2]
    simp only [Pi.pow_apply]
    rw [h3, h4]
    norm_num
  simp only [e] at h
  rw [h4, h5] at h
  refine Eq.trans h ?_
  norm_num

/-- **Theorem 3 (two dates).** For `n = 2`, positive deposits and admissible returns, an age-based
rule with shares in `[0, 1]` is undominated if and only if `z_2 (c_1 + c_2) = z_1 c_1`, or `z_1 = 1`
and `z_2 ≥ c_1 / (c_1 + c_2)`. (Dates are numbered from `0` in the formula below.) -/
theorem two_date_classification.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ → ℝ) (hc : ∀ i < 2, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P 2 R) (z : ℕ → ℝ)
    (hz : ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1) :
    ¬ IsDominated P 2 c R (ageRule c R z) ↔
      z 1 * (c 0 + c 1) = z 0 * c 0 ∨ (z 0 = 1 ∧ c 0 / (c 0 + c 1) ≤ z 1) :=
  hR.two_dates hc hz

/-- **Theorem 1 needs `n ≥ 3`.** For two unit deposits and any admissible returns, the linear rule
`(1, 1 / 2)` is undominated, so the statement about the glide path fails for `n = 2`. The rule
`(1 / 2, 1 / 4)` is undominated as well, although it is not on the list of Theorem 1 read at
`n = 2`, so the classification fails too. -/
theorem three_dates_needed.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P 2 R) :
    (glideShares 2 0 = 1 ∧ glideShares 2 1 = 1 / 2) ∧
    ¬ IsDominated P 2 (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares 2)) ∧
    ∃ z : ℕ → ℝ, z 0 = 1 / 2 ∧ z 1 = 1 / 4 ∧
      ¬ IsDominated P 2 (fun _ => 1) R (ageRule (fun _ => 1) R z) ∧
      ¬ ((∀ i < 2, z i = 0) ∨
        ((∀ i < 2 - 1, z i = 1) ∧ cutoffShare P 2 (fun _ => 1) R ≤ z (2 - 1))) := by
  have hz : ∀ z : ℕ → ℝ, z 0 = 1 / 2 → z 1 = 1 / 4 → ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1 := by
    intro z h0 h1 i hi
    interval_cases i
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have g0 : glideShares 2 0 = 1 := by norm_num [glideShares]
  have g1 : glideShares 2 1 = 1 / 2 := by norm_num [glideShares]
  refine ⟨⟨g0, g1⟩, ?_, fun j => if j = 0 then 1 / 2 else 1 / 4, by simp, by simp, ?_, ?_⟩
  · refine (hR.two_dates (fun _ _ => one_pos) (glideShares_mem two_pos)).2 (Or.inl ?_)
    rw [g0, g1]; norm_num
  · refine (hR.two_dates (fun _ _ => one_pos) (hz _ (by simp) (by simp))).2 (Or.inl ?_)
    norm_num
  · rintro (h | ⟨h, -⟩)
    · have := h 0 (by omega)
      norm_num at this
    · have := h 0 (by omega)
      norm_num at this

/-- **Proposition 4 (exchangeable returns).** Let `n ≥ 3`, let every deposit be `1`, and let the
returns be positive and exchangeable with `E (R 0 ^ n) < ∞` and `P(R 0 ≠ R 1) > 0`; independence is
not assumed. The policies of the Corollary are still feasible and still dominate the linear glide
path and every constant share strictly between `0` and `1`. -/
theorem exchangeable_returns_replacements.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 3 ≤ n) (R : ℕ → Ω → ℝ)
    (hR : ExchangeableReturns P n R) :
    (Feasible P n (fun _ => 1) R (shiftPolicy (fun _ => 1) R (glideShares n) (n - 2)) ∧
      Dominates P
        (wealth (fun _ => 1) R (shiftPolicy (fun _ => 1) R (glideShares n) (n - 2)) n)
        (wealth (fun _ => 1) R (ageRule (fun _ => 1) R (glideShares n)) n)) ∧
    ∀ s : ℝ, 0 < s → s < 1 →
      Feasible P n (fun _ => 1) R (shiftPolicy (fun _ => 1) R (fun _ => s) 0) ∧
      Dominates P
        (wealth (fun _ => 1) R (shiftPolicy (fun _ => 1) R (fun _ => s) 0) n)
        (wealth (fun _ => 1) R (ageRule (fun _ => 1) R (fun _ => s)) n) := by
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact hR.shift_dominates (fun _ _ => one_pos) (glideShares_mem (by omega)) (by omega)
      (glide_active (by omega) hR.positive)
  · intro s h0 h1
    exact hR.shift_dominates (fun _ _ => one_pos) (fun _ _ => ⟨h0.le, h1.le⟩) (by omega)
      (Filter.Eventually.of_forall (const_active h0 h1))

end AgeBasedAllocationDominatedRegularSaver
