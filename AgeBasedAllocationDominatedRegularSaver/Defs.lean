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
# Definitions

A saver makes a deposit at each of `n` dates and splits the balance between cash and one stock.
This file defines feasible policies, dominance for every risk-averse saver, age-based rules, the
two-date shift and the cutoff. The same definitions appear in `Challenge.lean`.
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

end AgeBasedAllocationDominatedRegularSaver
