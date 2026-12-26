/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Exact classification of undominated age-based stock allocations for a regular saver

A saver makes a positive deposit at each of `n` dates and splits the balance between cash, with
gross return `1`, and a stock with admissible returns: independent copies of an almost surely
positive, not almost surely constant return `R` with `1 < E R < ∞` and `P(R < 1) > 0`. An age-based
rule fixes the stock share, a number in `[0, 1]`, by the date alone. For `n ≥ 3` such a rule is
undominated exactly when it is all cash, or all stock before the last date with a last share at
least an exact cutoff. Every other rule is dominated, in the sense of `Dominates` below, by one
explicit feasible policy that moves dollars between two consecutive dates.

This file imports only Mathlib and states the results. Dates are numbered from `0` to `n - 1`.
-/

@[expose] public section

noncomputable section

namespace AgeBasedAllocationDominatedRegularSaver

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## 1. Saving with deposits -/

/-- Wealth after `i` dates. The saver starts with nothing. At date `i` (dates are numbered from
`0`, so `R i` is the return called `R_{i+1}` in the text) the deposit `c i` arrives, the balance
is `wealth i + c i`, the amount `X i` of it is held in the stock, and the rest is held in cash,
whose gross return is `1`. -/
def wealth.{u} {Ω : Type u} (c : ℕ → ℝ) (R X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => (wealth c R X i ω + c i) + X i ω * (R i ω - 1)

/-- The balance at date `i`: the wealth from earlier dates and the new deposit `c i`. -/
def balance.{u} {Ω : Type u} (c : ℕ → ℝ) (R X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  wealth c R X i ω + c i

/-- A feasible policy over the dates `0, …, n - 1`. The dollars `X i` held in the stock at date `i`
are a measurable function `φ` of the returns `R 0, …, R (i - 1)` of the earlier dates, and almost
surely `0 ≤ X i ≤ balance i`, so there is no short sale and no borrowing. -/
def Feasible.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (c : ℕ → ℝ)
    (R X : ℕ → Ω → ℝ) : Prop :=
  ∀ i < n,
    (∃ φ : (Fin i → ℝ) → ℝ, Measurable φ ∧ ∀ ω, X i ω = φ (fun j => R j.val ω)) ∧
    ∀ᵐ ω ∂P, 0 ≤ X i ω ∧ X i ω ≤ balance c R X i ω

/-! ## 2. Being better for every risk-averse saver -/

/-- The expectation of `Y` as an extended real number: the integral of the positive part minus the
integral of the negative part. It is `⊥` (that is, `-∞`) when the negative part has an infinite
integral. Under a probability measure, a nondecreasing concave utility of a positive integrable
wealth has a positive part with a finite integral, so for such utilities this is the usual
expectation in `[-∞, ∞)`. -/
def extendedMean.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Y ω) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P : ℝ≥0∞) : EReal)

/-- The final wealth `W'` is better than `W` for every risk-averse saver. First,
`E U(W) ≤ E U(W')` for every nondecreasing concave `U : (0, ∞) → ℝ`, where an expectation may be
`-∞`. Second, `E U(W) < E U(W')` for every strictly increasing, strictly concave
`U : (0, ∞) → ℝ` for which both expectations are finite. A utility is written as a function on `ℝ`
and only its values on `(0, ∞)` are restricted. -/
def Dominates.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W' W : Ω → ℝ) : Prop :=
  (∀ U : ℝ → ℝ, MonotoneOn U (Set.Ioi 0) → ConcaveOn ℝ (Set.Ioi 0) U →
      extendedMean P (fun ω => U (W ω)) ≤ extendedMean P (fun ω => U (W' ω))) ∧
    ∀ U : ℝ → ℝ, StrictMonoOn U (Set.Ioi 0) → StrictConcaveOn ℝ (Set.Ioi 0) U →
      Integrable (fun ω => U (W ω)) P → Integrable (fun ω => U (W' ω)) P →
        ∫ ω, U (W ω) ∂P < ∫ ω, U (W' ω) ∂P

/-- The policy `X` is dominated: one feasible policy `X'`, chosen before the utility, has a final
wealth that is better than that of `X` for every risk-averse saver. The policy `X'` may use the
whole history of returns, and it may depend on `X`. -/
def IsDominated.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (c : ℕ → ℝ)
    (R X : ℕ → Ω → ℝ) : Prop :=
  ∃ X' : ℕ → Ω → ℝ, Feasible P n c R X' ∧ Dominates P (wealth c R X' n) (wealth c R X n)

/-! ## 3. The returns -/

/-- The assumptions on the stock returns of the dates `0, …, n - 1`: they are independent copies
of a random variable `R 0` that is positive (almost surely) and not almost surely constant, with
`1 < E (R 0) < ∞` and `P(R 0 < 1) > 0`. For `n > 0` nothing is assumed about `R i`
for `i ≥ n`. For `n = 0` the last four conditions still apply to `R 0`. -/
structure AdmissibleReturns.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (R : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i < n, Measurable (R i)
  positive : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω
  independent : iIndepFun (fun (i : Fin n) => R i.val) P
  identical : ∀ i < n, IdentDistrib (R i) (R 0) P P
  integrable : Integrable (R 0) P
  one_lt_mean : 1 < ∫ ω, R 0 ω ∂P
  loss_possible : 0 < P {ω | R 0 ω < 1}
  not_constant : ∀ a : ℝ, ¬ R 0 =ᵐ[P] fun _ => a

/-- The assumptions of Proposition 4. They replace independence by exchangeability and ask for a
finite `n`-th moment. The vector `(R 0, …, R (n - 1))` is positive (almost surely) and
exchangeable, `E (R 0 ^ n) < ∞`, and `P(R 0 ≠ R 1) > 0`. The returns need not be independent, and
nothing is assumed about their mean or about losses. -/
structure ExchangeableReturns.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (R : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i < n, Measurable (R i)
  positive : ∀ i < n, ∀ᵐ ω ∂P, 0 < R i ω
  exchangeable : ∀ σ : Equiv.Perm (Fin n),
    P.map (fun ω (i : Fin n) => R (σ i).val ω) = P.map (fun ω (i : Fin n) => R i.val ω)
  integrable_pow : Integrable (fun ω => R 0 ω ^ n) P
  not_tied : 0 < P {ω | R 0 ω ≠ R 1 ω}

/-! ## 4. Age-based rules and the two-date shift -/

/-- Wealth after `i` dates when the holding is given as a rule: `H i ω B` is the amount held in
the stock at date `i` when the current balance is `B`. -/
def feedbackWealth.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (H : ℕ → Ω → ℝ → ℝ) :
    ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | i + 1 => fun ω => (feedbackWealth c R H i ω + c i) +
      H i ω (feedbackWealth c R H i ω + c i) * (R i ω - 1)

/-- The policy that holds `H i ω B` dollars of stock at date `i`, where `B` is the balance the
policy itself has reached at that date. -/
def feedbackPolicy.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (H : ℕ → Ω → ℝ → ℝ)
    (i : ℕ) (ω : Ω) : ℝ :=
  H i ω (feedbackWealth c R H i ω + c i)

/-- The age-based rule with stock shares `z 0, z 1, …`: at date `i` it holds the fixed share `z i`
of its own balance, so `X i = z i * balance i`. See `ageRule_characterization`. -/
def ageRule.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (z : ℕ → ℝ) : ℕ → Ω → ℝ :=
  feedbackPolicy c R (fun i _ B => z i * B)

/-- The number `k = z_i B_i - z_{i+1} (B_i + c_{i+1})` of Theorem 2 at date `i`, where `B_i` is the
balance of the age-based rule with shares `z`. -/
def shiftGap.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (z : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  z i * balance c R (ageRule c R z) i ω -
    z (i + 1) * (balance c R (ageRule c R z) i ω + c (i + 1))

/-- The number `e` of Theorem 2, the dollars moved out of the stock at date `i` and back into it at
date `i + 1`: `e = k / 2` if `k ≥ 0`, and `e = -min (-k / 2) ((1 - z_i) B_i)` if `k < 0`. A
negative `e` moves dollars into the stock at date `i`. -/
def shiftAmount.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (z : ℕ → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if 0 ≤ shiftGap c R z i ω then shiftGap c R z i ω / 2
  else -min (-shiftGap c R z i ω / 2) ((1 - z i) * balance c R (ageRule c R z) i ω)

/-- The shifted policy of Theorem 2 for the age-based rule with shares `z` and the dates `i` and
`i + 1`. At date `i` it holds `z_i B_i - e` and at date `i + 1` it holds `z_{i+1} B_{i+1} + e`,
where `B_i` and `B_{i+1}` are the balances of the original rule. At every other date it holds the
share `z_j` of its own balance; before date `i` that is the original rule. -/
def shiftPolicy.{u} {Ω : Type u} (c : ℕ → ℝ) (R : ℕ → Ω → ℝ) (z : ℕ → ℝ) (i : ℕ) :
    ℕ → Ω → ℝ :=
  feedbackPolicy c R (fun j ω B =>
    if j = i then z i * balance c R (ageRule c R z) i ω - shiftAmount c R z i ω
    else if j = i + 1 then
      z (i + 1) * balance c R (ageRule c R z) (i + 1) ω + shiftAmount c R z i ω
    else z j * B)

/-- The shares of the linear glide path over `n` dates: `(n - j) / n` at date `j = 0, …, n - 1`,
which is `(n - i + 1) / n` at the date numbered `i = j + 1` in the text. -/
def glideShares (n j : ℕ) : ℝ :=
  ((n : ℝ) - (j : ℝ)) / (n : ℝ)

/-! ## 5. The cutoff -/

/-- The essential supremum `u` of the return, which may be `∞`. -/
def returnSup.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (R : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  essSup (fun ω => ENNReal.ofReal (R 0 ω)) P

/-- The number `b = ∑_{j=1}^{n-1} c_j u^(n-1-j)`, which may be `∞`, with `u^0 = 1`. Dates are
numbered from `0` here, so the exponent of the deposit `c j` is `n - 2 - j`. By
`maxBalance_characterization` it is, for `n ≥ 2`, positive deposits and admissible returns, the
essential supremum of the balance of the all-stock rule at the second-to-last date, and an almost
sure upper bound for the balance of every feasible policy there. -/
def maxBalance.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (c : ℕ → ℝ)
    (R : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (n - 1), ENNReal.ofReal (c j) * returnSup P R ^ (n - 2 - j)

open Classical in
/-- The cutoff `b / (b + c_n)` for the stock share at the last date, read as `1` if `b = ∞`. -/
def cutoffShare.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) (c : ℕ → ℝ)
    (R : ℕ → Ω → ℝ) : ℝ :=
  if maxBalance P n c R = ⊤ then 1
  else (maxBalance P n c R).toReal / ((maxBalance P n c R).toReal + c (n - 1))

/-! ## 6. The compared theorems -/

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
    ∀ s : ℝ, 0 < s → s < 1 → IsDominated P n c R (ageRule c R (fun _ => s)) := by
  sorry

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
    Feasible P n c R (ageRule c R z) := by
  sorry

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
  sorry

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
      Dominates P (wealth c R (shiftPolicy c R z i) n) (wealth c R (ageRule c R z) n)) := by
  sorry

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
    ∃ i, i + 1 < n ∧ 0 < P {ω | shiftAmount c R z i ω ≠ 0} := by
  sorry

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
  sorry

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
            (∫ ω, (1 + s * (R 0 ω - 1)) ^ 2 ∂P) ^ (n - 2))) := by
  sorry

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
  sorry

/-- **Theorem 3 (two dates).** For `n = 2`, positive deposits and admissible returns, an age-based
rule with shares in `[0, 1]` is undominated if and only if `z_2 (c_1 + c_2) = z_1 c_1`, or `z_1 = 1`
and `z_2 ≥ c_1 / (c_1 + c_2)`. (Dates are numbered from `0` in the formula below.) -/
theorem two_date_classification.{u} {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ → ℝ) (hc : ∀ i < 2, 0 < c i)
    (R : ℕ → Ω → ℝ) (hR : AdmissibleReturns P 2 R) (z : ℕ → ℝ)
    (hz : ∀ i < 2, 0 ≤ z i ∧ z i ≤ 1) :
    ¬ IsDominated P 2 c R (ageRule c R z) ↔
      z 1 * (c 0 + c 1) = z 0 * c 0 ∨ (z 0 = 1 ∧ c 0 / (c 0 + c 1) ≤ z 1) := by
  sorry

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
  sorry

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
  sorry

end AgeBasedAllocationDominatedRegularSaver
