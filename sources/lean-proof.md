# Where the Lean proof differs from the written proof

The Lean library proves every claim of `target.md`. It follows `proof.md`, except in the steps below.
Notation is that of `target.md`: dates run from 1 to n, and G_j = 1 + z_j(R_j − 1).

## Better for every saver (Section 1)

The Lean proof splits by whether U(W) is integrable. If it is not, the extended mean of U(W) is −∞,
because a nondecreasing concave function of an integrable positive wealth has an integrable positive
part. The weight t is a measurable function of W_{i−1}: it is 2e/k, cut to [0, 1], if k ≠ 0, and it is
0 if k = 0. The exchange of the two returns is applied to the joint law of the n returns.
(`Utility.lean`, `Shift.lean`)

## B_i is not constant (Section 2)

Suppose B_{i+1} = B_i G_i + c_{i+1} = a almost surely, with z_i > 0. Since B_i is independent of R_i,
Fubini's theorem gives one number x > 0 with x(1 + z_i(R_i − 1)) + c_{i+1} = a almost surely. Then R_i is
almost surely constant, which is excluded. So the only fact used about earlier dates is that z_i > 0.
(`ActiveShift.lean`)

## The essential supremum b (Sections 2 and 5)

The essential supremum of a product of two independent nonnegative variables is the product of their
essential suprema, with values in [0, ∞]. Applied to B_{i+1} = B_i R_i + c_{i+1} it gives b by induction.
No continuity argument for a function of n variables is needed. (`MaxBalance.lean`)

## A final step for all listed rules (Section 3)

If every feasible W′ that satisfies the weak inequalities equals W almost surely, then the rule is
undominated. The bounded utility used for this is −exp(−x) instead of −1/(1 + x). (`CashStock.lean`)

## All cash (Section 3a)

As in `proof.md`, the utility min(x, S) gives W′ ≥ S almost surely. The rest is done one date at a time.
If a function f of the returns before date i is nonnegative whenever R_i < 1, then f ≥ 0 almost surely,
because P(R_i < 1) > 0 and R_i is independent of f. Going backward from date n, this gives
W′_i ≥ c_1 + … + c_i for every i. Going forward from date 1, it gives X′_i = 0. (`CashStock.lean`)

## The verification lemma (Sections 3c, 3d and 5)

In both places where `proof.md` applies the Lemma of Section 3c, namely Section 3d and the case z_1 > 0,
k_1 = 0 of Section 5, the theorem `AdmissibleReturns.undominated_of_conditions` in `Verification.lean`
replaces it. The Lemma of Section 3c puts conditions on the conditional expectations Λ_i and concludes
that every feasible W′ satisfying the weak inequalities equals W almost surely. The Lean theorem puts
conditions on the balances themselves, stated below, and concludes that the rule is undominated. The
version with Λ_i is not stated in Lean, and no Lean theorem assumes it. `AdmissibleReturns.cutoff_undominated`
checks the conditions of the Lean theorem for Section 3d when z_n < 1, and
`AdmissibleReturns.line_undominated` checks them for Section 5 when z_1 > 0. Both are in
`Classification.lean`.

The Lean proof uses no conditional expectations. The lemma assumes positive deposits, admissible
returns, shares in [0, 1] and 0 < z_n < 1. For i < n let Q_i be the balance at date n when the return
of date i is replaced by 1, and let v_i = z_i B_i Π_{i<j<n} G_j. Then B_n = Q_i + v_i(R_i − 1). The
lemma also asks, for every i < n, that almost surely v_i = z_n Q_i, or z_i = 1 and v_i ≤ z_n Q_i.

Choose γ > 0 with E[(R − 1)(1 + z_n(R − 1))^{−γ}] = 0. With Y_i = X′_i − z_i B′_i, the term of date i in
W^{−γ}(W′ − W) is at most T_i · (R_i − 1)(1 + z_n(R_i − 1))^{−γ} almost surely, where T_i is integrable and
does not depend on R_i. This is an equality in the first case. In the second case Y_i ≤ 0, and the
bound is checked separately for R_i ≥ 1 and for R_i < 1. By independence each bound has mean 0. So
E U(W′) ≤ E U(W) for the utility with derivative x^{−γ}, with equality only if W′ = W almost surely.

One exponent γ serves all dates, and the monotonicity of h_γ is used only inside this pointwise bound.
(`Marginal.lean`, `Verification.lean`, `Classification.lean`)

The existence of γ uses an explicit bound: for some ε in (0, 1] the event R ≤ 1 − ε has positive
probability, and on it the factor (1 + z_n(R − 1))^{−γ} is at least (1 − z_n ε)^{−γ}, which tends to ∞.

## Variance (Section 4)

E[(W − W^τ)²] is computed as E[k²] · E[(R_i − R_{i+1})²] · Π_{j ≥ i+2} E[G_j²] from the independence of the
three factors. (`Variance.lean`)

## Exchangeable returns (Section 6)

The product Π max(1, R_j) is at most Σ (1 + R_j^n), which is integrable. This replaces Hölder's
inequality. (`Returns.lean`)

## Where each argument of the written proof is proved

The table follows `proof.md` from start to end. "Replaced" means that the Lean proof reaches the same
claims by another route, through the theorems named in that row. Each theorem states its own
hypotheses. `A.` stands for `AdmissibleReturns.` and `E.` for `ExchangeableReturns.`.

| Section | Argument in `proof.md` | Lean theorem |
|---|---|---|
| start | G_j > 0, W_n > 0, bound of W_i by B_i max(1, R_i) | `growth_pos`, `Feasible.wealth_pos`, `step_bounds` |
| start | W_n is integrable | `Feasible.integrable_wealth`, `A.integrable_prod` |
| start | E U(W_n) exists in [−∞, ∞) | `utility_le`, `lintegral_utility_ne_top`, for nondecreasing concave U |
| 1 | swap identity | `wealth_sub_swap` |
| 1 | effect of the shift, and W′ = W − A e (R_i − R_{i+1}) | `wealth_shiftPolicy_succ`, `wealth_shiftPolicy_of_ge` |
| 1 | feasibility, both signs of k | `shift_bounds`, `isPast_shiftPolicy`, `feasible_shiftPolicy` |
| 1 | the weight t and W′ = (1 − t/2)W + (t/2)W^τ | `shiftWeight_mul`, `shift_dominates_of_swap` |
| 1 | weak and strict comparison | `dominates_of_average`, `shift_dominates_of_swap` |
| 1 | {e ≠ 0} is independent of {R_i ≠ R_{i+1}}, which has positive probability | `A.differ`, `A.shift_dominates` |
| 2 | (∗) | `A.dominated_of_active`, `gap_of_inactive` |
| 2 | B_i is nonconstant | replaced: `A.balance_not_const` |
| 2 | signs of the shares, and shares equal to 1 before date n | `A.list_of_inactive` |
| 2 | essential supremum of B_{n−1} | replaced: `essSup_mul_of_indep`, `A.essSup_balance`, `maxBalance_eq` |
| 2 | cutoff, and an active date for every rule outside the list | `A.list_of_inactive`, `A.exists_active` |
| 3 | equal final wealth rules out dominance | replaced, with another bounded utility: `not_isDominated_of_eq` |
| 3a | all cash | W′ ≥ S as written, the rest replaced: `A.nonneg_of_loss`, `A.cash_undominated` |
| 3b | mean of one step, and all stock | `A.mean_step`, `A.stock_undominated`; the comparison of means is made there for a dominating policy |
| 3c | h_γ(w) is finite | `integrable_marginal` |
| 3c | h_γ is nonincreasing | replaced: `marginal_comparison` |
| 3c | some γ > 0 has h_γ(w) = 0 | `exists_exponent`, with the bound described above |
| 3c | the Lemma | replaced: `A.undominated_of_conditions` |
| 3c | W′ − W as a sum over dates | `wealth_sub_ageRule` |
| 3c | the utility with derivative x^{−γ} | `exists_power_utility`, `power_monotoneOn`, `power_concaveOn`, `tangent_lt` |
| 3d | B_n is affine in R_i | `balance_sub_cashAt` |
| 3d | Λ_n = 0, the formula for the conditional mean, and E[G_n^{1−γ}] | replaced: `A.integral_mul_marginal`, `A.undominated_of_conditions` |
| 3d | w ≤ z_n | replaced by v_i ≤ z_n Q_i: `A.grown_balance_le`, `wealth_ge_grown`, `A.cutoff_undominated` |
| 3d | Λ_i ≥ 0 | replaced: `marginal_comparison`, `A.undominated_of_conditions` |
| 3 | both halves of Theorem 1 | `A.undominated_iff` |
| 4 | linear glide path | `shiftGap_glide`, `shiftAmount_glide`, `glide_active`, `A.glide_facts` |
| 4 | constant share | `shiftGap_const`, `shiftAmount_const`, `const_active`, `A.constant_facts` |
| 4 | equal means | `A.mean_shift` |
| 4 | variance: from e of half the size of k to e = k/2 and W′ = (W + W^τ)/2, also where k = 0 | replaced: `A.variance_shift` assumes 2e = k almost surely and derives the formula for W′ inside its proof without the weight t; `A.glide_facts` and `A.constant_facts` check 2e = k, the latter for c ≤ 2/3 |
| 4 | variance: the amount saved | `swap_identDistrib`, `A.integral_sq_sub`, `A.variance_shift`, `A.glide_facts`, `A.constant_facts` |
| 4 | the example 17/256 | `two_point_mean`, `two_point_admissible`, `glide_path_variance_example` |
| 5 | "only if" for n = 2 | `gap_of_inactive`, `A.two_dates` |
| 5 | "if" for n = 2 | `A.line_undominated`, `cutoffShare_two`, `A.cutoff_undominated`, `A.two_dates` |
| 5 | why n ≥ 3 is needed: for n = 2 and unit deposits the cutoff is 1/2 | `cutoffShare_two`, with both deposits equal to 1 |
| 5 | why n ≥ 3 is needed: a rule with 2z_2 = z_1 is undominated | `A.two_dates`, with both deposits equal to 1 |
| 5 | why n ≥ 3 is needed: (1/2, 1/4) is undominated and not on the list, and (1, 1/2) is undominated | `three_dates_needed`. That (1, 1/2) is on the list for n = 2 is not a separate theorem; it follows from the cutoff 1/2 |
| 5 | the number b | `A.one_le_returnSup`, `A.balance_le`, `maxBalance_unit`, `maxBalance_characterization` |
| 5 | named rules with any positive deposits | `A.glide_dominated`, `A.constant_dominated` |
| 6 | exchange of two dates, and an active date with different returns | `swap_law`, `E.differ`, `E.shift_dominates` |
| 6 | integrability | replaced: `E.integrable_prod` |
| 6 | both named rules are dominated | `exchangeable_returns_replacements` |
