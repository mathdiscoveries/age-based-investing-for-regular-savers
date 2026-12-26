# Which fixed-share saving rules survive every risk-averse saver?

**Main claim.** A saver adds money at each of n ≥ 3 dates and splits the balance between cash and a stock with independent, identically distributed returns. An age-based rule fixes the stock share by date alone. One balance-dependent policy is better for every strictly risk-averse saver, unless the rule is all cash, or all stock until the last date with a final share at or above an exact cutoff. So linear glide paths and constant mixes are always beaten.

How to read it: a final share equal to the cutoff is still unbeaten; a constant mix has a share strictly between 0 and 1; the better policy depends on the rule it replaces, and the same policy works for every such saver. The deposits may be any fixed positive amounts. Theorem 3 settles n = 2.

## Setting

- n ≥ 2 is an integer. R_1,…,R_n are independent copies of a nonconstant random variable R > 0 with 1 < E[R] < ∞ and P(R < 1) > 0. Cash has gross return 1.
- Deposits c_1,…,c_n > 0 are fixed numbers. The conjecture is the case c_1 = … = c_n = 1.
- W_0 = 0. For i = 1,…,n: B_i = W_{i−1} + c_i and W_i = B_i + X_i(R_i − 1).
- A policy X = (X_1,…,X_n) is **feasible** if X_i is a (measurable) function of R_1,…,R_{i−1} and 0 ≤ X_i ≤ B_i almost surely. Its final wealth is W = W_n.
- An **age-based rule** is a feasible policy X_i = z_i B_i with constants z_1,…,z_n in [0,1].
- A policy with final wealth W is **dominated** if some feasible policy has final wealth W′ such that
  - E U(W′) ≥ E U(W) for every nondecreasing concave U : (0,∞) → ℝ, and
  - E U(W′) > E U(W) for every strictly increasing, strictly concave U for which both expectations are finite.

  Expectations of concave functions of wealth may equal −∞.
- u is the essential supremum of R (possibly ∞), and b = Σ_{j=1}^{n−1} c_j u^{n−1−j}, with u^0 = 1. If b = ∞, read b/(b + c_n) as 1. For unit deposits b = 1 + u + … + u^{n−2} and the cutoff is b/(b+1). The number b is the essential supremum of B_{n−1} under the all-stock rule, and B_{n−1} ≤ b almost surely for every feasible policy.

## Theorem 1 (classification, n ≥ 3)

Let n ≥ 3. An age-based rule is undominated if and only if one of the following holds:

1. z_1 = … = z_n = 0; or
2. z_1 = … = z_{n−1} = 1 and z_n ≥ b/(b + c_n).

For every choice of positive deposits it follows that the linear glide path z_i = (n − i + 1)/n and every constant share in (0,1) are dominated, because neither is on the list.

## Theorem 2 (the explicit better policy)

Let n ≥ 2, let z be an age-based rule with balances B_i, and fix i in {1,…,n−1}. Put

- k = z_i B_i − z_{i+1}(B_i + c_{i+1}),
- e = k/2 if k ≥ 0, and e = −min(−k/2, (1 − z_i)B_i) if k < 0.

Define a new policy X′ as follows, where B_i, B_{i+1} are the balances of the original rule:

- before date i, X′ equals the original rule;
- X′_i = z_i B_i − e;
- X′_{i+1} = z_{i+1} B_{i+1} + e;
- from date i+2 on, X′ holds the shares z_{i+2},…,z_n of its own balance.

Then X′ is feasible. If P(e ≠ 0) > 0, then X′ dominates the rule z. For n ≥ 3, every rule outside the list in Theorem 1 has some i with P(e ≠ 0) > 0.

## Corollary (named rules, unit deposits, n ≥ 3, every admissible return law)

- **Linear glide path** z_i = (n − i + 1)/n. It is dominated. The policy of Theorem 2 with i = n − 1 has e = W_{n−2}/(2n): keep the rule through date n − 2, hold 2B_{n−1}/n − W_{n−2}/(2n) at date n − 1, and hold B_n/n + W_{n−2}/(2n) at date n, where all balances are those of the glide path.
- **Constant share** z_i = c with 0 < c < 1. It is dominated. The policy of Theorem 2 with i = 1 has e = −f, f = min(c/2, 1 − c): hold c + f at date 1, hold cB_2 − f at date 2 with B_2 the original balance, then hold share c of the current balance.
- **Variance saved.** Let σ² = Var R < ∞. The glide-path replacement lowers the variance of final wealth by exactly σ² E[W_{n−2}²]/(2n²). The constant-share replacement, for c ≤ 2/3, lowers it by exactly (c²σ²/2)(E[(1 + c(R − 1))²])^{n−2}. The mean is unchanged in both cases. Example: for n = 3 and R equal to 1/2 or 2 with probability 1/2 each, the glide-path saving is 17/256.

## Theorem 3 (n = 2)

For n = 2, an age-based rule is undominated if and only if z_2(c_1 + c_2) = z_1 c_1, or z_1 = 1 and z_2 ≥ c_1/(c_1 + c_2). So the hypothesis n ≥ 3 cannot be dropped. With unit deposits the linear rule (1, 1/2) is undominated for n = 2, so the claim about the linear glide path needs n ≥ 3. The rule (1/2, 1/4) is undominated for n = 2 as well, and it is not on the list of Theorem 1, so the classification needs n ≥ 3.

## Proposition 4 (exchangeable returns)

Replace independence by exchangeability of the positive vector (R_1,…,R_n), and assume only E[R_1^n] < ∞ and P(R_1 ≠ R_2) > 0. For unit deposits and n ≥ 3, the linear glide path and every constant share in (0,1) are still dominated, by the same policies as in the Corollary.
