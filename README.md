# Age-based investing for regular savers

Lean 4 (`v4.35.0`) and Mathlib (`v4.35.0`) formalization. All 11 theorems compared in
`comparator.json` are proved in the library `AgeBasedAllocationDominatedRegularSaver`, with
0 `sorry`, 0 `native_decide` and no assumed result from the literature. `Challenge.lean` states the
11 theorems with 11 intentional `sorry` placeholders.

Page of the result: https://mathdiscoveries.org/results/age-based-investing-for-regular-savers

## The model

- A saver starts with wealth 0. At date i = 1, …, n the deposit c_i arrives, the balance is B_i = W_{i-1} + c_i, the amount X_i of it is held in a stock with gross return R_i and the rest in cash with gross return 1, so W_i = B_i + X_i (R_i - 1).
- Admissible returns are independent copies R_1, …, R_n of a random variable R that is almost surely positive and not almost surely constant, with 1 < E[R] < ∞ and P(R < 1) > 0.
- A policy is feasible if X_i is a measurable function of R_1, …, R_{i-1} and 0 ≤ X_i ≤ B_i almost
  surely: no short sale and no borrowing.
- An age-based rule holds X_i = z_i B_i with fixed shares z_1, …, z_n in [0, 1]. The linear glide path
  has z_i = (n - i + 1)/n.
- A policy with final wealth W is dominated if one feasible policy, chosen before the utility, has a
  final wealth W' with E U(W) ≤ E U(W') for every nondecreasing concave U on (0, ∞), where an
  expectation may be -∞, and E U(W) < E U(W') for every strictly increasing, strictly concave U for
  which both expectations are finite.
- u is the essential supremum of R, b = c_1 u^(n-2) + c_2 u^(n-3) + … + c_{n-1}, and the cutoff is
  b/(b + c_n), read as 1 if b = ∞.
- For two consecutive dates i and i + 1, k = z_i B_i - z_{i+1} (B_i + c_{i+1}), and e = k/2 if k ≥ 0
  and e = -min(-k/2, (1 - z_i) B_i) if k < 0.

Dates are numbered from 1 to n in this file and from 0 to n - 1 in Lean.

## Compared theorems

1. `age_rule_classification` (Main claim and Theorem 1). Let n ≥ 3, let the deposits c_1, …, c_n be positive and let the returns be admissible. An age-based rule with shares z_1, …, z_n in [0, 1] is undominated if and only if z_1 = … = z_n = 0, or z_1 = … = z_{n-1} = 1 and z_n ≥ b/(b + c_n), read as z_n ≥ 1 if b = ∞. The linear glide path is dominated, and so is every constant share s with 0 < s < 1.
2. `ageRule_characterization` (Age-based rules). Let the deposits be positive, let the returns be almost surely positive and let z_1, …, z_n lie in [0, 1]. The age-based rule satisfies X_i = z_i B_i for its own balance B_i, it is the only policy over the n dates that does so on every path, and it is feasible.
3. `maxBalance_characterization` (The number b). Let n ≥ 2, let the deposits be positive and let the returns be admissible. Under the all-stock rule the balance B_{n-1} has essential supremum b, and B_{n-1} ≤ b almost surely for every feasible policy. For unit deposits b = 1 + u + … + u^(n-2), and the cutoff is b/(b + 1) if b < ∞.
4. `two_date_shift_dominates` (Theorem 2). Let the deposits be positive, let the returns be admissible, let z_1, …, z_n lie in [0, 1] and let i and i + 1 be two consecutive dates among the n dates. The policy X' that equals the rule before date i, holds z_i B_i - e at date i and z_{i+1} B_{i+1} + e at date i + 1, with the balances of the original rule, and holds the shares z_j of its own balance at every later date, is feasible. If P(e ≠ 0) > 0, it dominates the rule.
5. `exists_active_shift` (Theorem 2, last sentence). Let n ≥ 3, let the deposits be positive and let the returns be admissible. If an age-based rule with shares in [0, 1] is not on the list of Theorem 1, then P(e ≠ 0) > 0 for some two consecutive dates i and i + 1.
6. `glide_path_replacement` (Corollary, linear glide path). Let n ≥ 3, let all deposits be 1 and let the returns be admissible. For the linear glide path and the last two dates, e = W_{n-2}/(2n) almost surely. The policy X' equals the glide path before date n - 1, and almost surely it holds 2 B_{n-1}/n - W_{n-2}/(2n) at date n - 1 and B_n/n + W_{n-2}/(2n) at date n, with the wealth and balances of the glide path. It is feasible, it dominates the glide path, and the mean of final wealth is unchanged. If E R^2 < ∞, both final wealths have finite variances and the variance falls by exactly Var(R) E[W_{n-2}^2]/(2n^2).
7. `constant_share_replacement` (Corollary, constant share). Let n ≥ 3, let all deposits be 1, let the returns be admissible, let 0 < s < 1 and put f = min(s/2, 1 - s). For the constant share s and the first two dates, e = -f. The policy X' holds s + f at date 1, s B_2 - f at date 2, with the balance B_2 of the original rule, and the share s of its own balance at every later date. It is feasible, it dominates the constant share, and the mean of final wealth is unchanged. If E R^2 < ∞, both final wealths have finite variances, and if also s ≤ 2/3, the variance falls by exactly (s^2 Var(R)/2) (E[(1 + s(R - 1))^2])^(n-2).
8. `glide_path_variance_example` (Corollary, numerical example). For n = 3, unit deposits and independent returns equal to 1/2 or 2 with probability 1/2 each, the replacement lowers the variance of the final wealth of the linear glide path by exactly 17/256.
9. `two_date_classification` (Theorem 3). Let n = 2, let the deposits be positive and let the returns be admissible. An age-based rule with shares z_1, z_2 in [0, 1] is undominated if and only if z_2 (c_1 + c_2) = z_1 c_1, or z_1 = 1 and z_2 ≥ c_1/(c_1 + c_2).
10. `three_dates_needed` (The case n = 2 differs). Let n = 2, let both deposits be 1 and let the returns be admissible. The linear rule (1, 1/2) is undominated. The rule (1/2, 1/4) is undominated too, although it is not on the list of Theorem 1 read at n = 2.
11. `exchangeable_returns_replacements` (Proposition 4). Let n ≥ 3 and let all deposits be 1. Let (R_1, …, R_n) be almost surely positive and exchangeable with E[R_1^n] < ∞ and P(R_1 ≠ R_2) > 0; independence is not assumed. The two policies of the Corollary are still feasible and still dominate the linear glide path and every constant share s with 0 < s < 1.

The better policy depends on the rule it replaces. It is not claimed to be optimal or undominated.

## Files

- `Challenge.lean`: the definitions and the 11 statements, importing only Mathlib.
- `Solution.lean`: imports the library, which proves the same statements.
- `AgeBasedAllocationDominatedRegularSaver/Main.lean`: the 11 compared theorems.
- `AgeBasedAllocationDominatedRegularSaver/Sanity.lean`: a witness for the hypotheses of each compared theorem, and at least
  one holding and one failing test for each of the 18 definitions and structures in `Defs.lean`.
- `AgeBasedAllocationDominatedRegularSaver/Verify.lean`: `#print axioms` for 224 public theorems, the 11 compared ones
  among them, and 26 definitions. The answers contain only `propext`, `Classical.choice` and
  `Quot.sound`.
- `BARRIERS.md`: the status of each compared theorem.
- `sources/`: the informal statement and proof, the search log, and the places where the Lean proof
  takes another route.

Build with `lake exe cache get` and `lake build`.

## Prior work

The search log accompanies the source text. Numbered references in the list of compared theorems follow that text. The source audit covers 12/12 claims including 1/1 main claim across 11 compared theorems. The glide-path theorem covers the policy in C6 and the mean and variance in C8. The constant-share theorem covers all three conclusions in C7.

The 24 definition entries mentioned in the scope note of `fidelity.json` belong to the local kernel comparison. The submitted `comparator.json` lists 11 names under `theorem_names` and no names under `definition_names`. Only the 11 theorems count toward submitted comparison coverage.

- Haim Levy and Moshe Levy, *The cost of diversification over time, and a simple way to improve target-date funds* (2021), [doi:10.1016/j.jbankfin.2020.105995](https://doi.org/10.1016/j.jbankfin.2020.105995). Compares target-date funds with rules whose exposure, counted with human capital, is on average constant over time.
- Moshe Levy and Haim Levy, *Exponential Glide Paths* (2022), [Journal of Investment Management 20(1), 25–36](https://joim.com/issue/2022q1/). Table 3 (p. 34) suggests capping the stock fraction of financial wealth at one. For two positive deposits the capped endpoints give the two branches of Theorem 3 (`two_date_classification`): z_2 (c_1 + c_2) = z_1 c_1, or z_1 = 1 and z_2 ≥ c_1/(c_1 + c_2). For admissible returns, `two_date_classification` proves that among age-based rules with shares in [0, 1], these pairs and only these pairs are undominated.
- Moshe Levy, *Does constant asset allocation dominate buy-and-hold?* (2024), [doi:10.1016/j.frl.2024.105207](https://doi.org/10.1016/j.frl.2024.105207). For a single initial investment, neither a constant stock fraction nor a finite lottery over constant fractions dominates buy-and-hold in second order.
- Moshe Levy and Richard Roll, *Target Date Funds, and How to Improve Them* (2024), [doi:10.1007/978-3-031-69758-6_6](https://doi.org/10.1007/978-3-031-69758-6_6). The abstract compares linear and exponential glide paths. The chapter was not read in full. No mathematical result here relies on it.
- Christian Gollier, *On the Inefficiency of Bang-Bang and Stop-Loss Portfolio Strategies* (1997), [doi:10.1023/A:1007725428360](https://doi.org/10.1023/A:1007725428360). The abstract reports a proof by second-order dominance that alternating between all stock and all cash is inefficient. The article was not read. No mathematical result here relies on it.
- C. C. Huang, I. Vertinsky and W. T. Ziemba, *On Multiperiod Stochastic Dominance* (1978), [doi:10.2307/2330516](https://doi.org/10.2307/2330516). Compares given return distributions period by period. The article was not read. Its theorems were read as restated in the next entry. No mathematical result here relies on it.
- Scott R. Jeffrey, *The Application of Stochastic Dominance Techniques to Multi-Period Problems: Issues and Implications* (1987), [doi:10.22004/ag.econ.13547](https://doi.org/10.22004/ag.econ.13547). Theorems 2.1 and 3.1 restate the results of the previous entry. No mathematical result here relies on it.
- Peter A. Forsyth, Yuying Li and Kenneth R. Vetzal, *Are target date funds dinosaurs? Failure to adapt can lead to extinction* (2017), [arXiv:1705.00543](https://arxiv.org/abs/1705.00543). Compares deterministic glide paths with adaptive strategies numerically, for regular contributions among other cases.
- Peter A. Forsyth and Kenneth R. Vetzal, *Optimal Asset Allocation for Retirement Saving: Deterministic vs. Time Consistent Adaptive Strategies* (2019), [doi:10.1080/1350486X.2019.1584534](https://doi.org/10.1080/1350486X.2019.1584534). Develops adaptive strategies for two objective functions, one of them the expected quadratic shortfall.
- Philip H. Dybvig, *Inefficient Dynamic Portfolio Strategies or How to Throw Away a Million Dollars in the Stock Market* (1988), [doi:10.1093/rfs/1.1.67](https://doi.org/10.1093/rfs/1.1.67). Measures the inefficiency of path-dependent strategies in frictionless complete markets.
- John C. Cox and Hayne E. Leland, *On dynamic investment strategies* (2000), [doi:10.1016/S0165-1889(99)00095-0](https://doi.org/10.1016/S0165-1889(99)00095-0). Studies dynamic strategies when the stock price follows a multiplicative random walk.
- Zvi Bodie, Robert C. Merton and William F. Samuelson, *Labor supply flexibility and portfolio choice in a life cycle model* (1992), [doi:10.1016/0165-1889(92)90044-F](https://doi.org/10.1016/0165-1889(92)90044-F). Studies how the choice between labor and leisure changes portfolio and consumption decisions over the life cycle.
- Jean-Luc Vila and Thaleia Zariphopoulou, *Optimal Consumption and Portfolio Choice with Borrowing Constraints* (1997), [doi:10.1006/jeth.1997.2285](https://doi.org/10.1006/jeth.1997.2285). Studies the consumption and portfolio choice of an infinitely lived agent who faces a borrowing constraint.
- Aleš Černý and Igor Melicherčík, *Simple explicit formula for near-optimal stochastic lifestyling* (2020), [doi:10.1016/j.ejor.2019.12.032](https://doi.org/10.1016/j.ejor.2019.12.032). Gives near-optimal balance-dependent rules for a pension saver.
- Steven Vanduffel, Ales Ahcan, Luc Henrard and Mateusz Maj, *An Explicit Option-Based Strategy That Outperforms Dollar Cost Averaging* (2012), [doi:10.1142/S0219024912500136](https://doi.org/10.1142/S0219024912500136). Improves dollar cost averaging with a static portfolio of path-independent options.
- Carole Bernard, Phelim P. Boyle and Steven Vanduffel, *Explicit Representation of Cost-Efficient Strategies* (2014), [doi:10.3917/fina.352.0005](https://doi.org/10.3917/fina.352.0005). The abstract proposes derivatives that dominate any strategy that is not cost-efficient, in first- or second-order stochastic dominance.
- Carole Bernard and Minsuk Kwak, *Dynamic preferences for popular investment strategies in pension funds* (2016, published online in 2014), [doi:10.1080/03461238.2014.954606](https://doi.org/10.1080/03461238.2014.954606). Infers preferences from dynamic investment strategies. The published abstract says that in the Black-Scholes market with deterministic parameters traditional life-cycle funds are optimal for no expected utility maximizer, while an investor with a SAHARA utility chooses a time-decreasing allocation to risky assets.
- Moshe Levy, *The cost of uninformed market timing* (2025), [doi:10.1016/j.ejor.2025.05.014](https://doi.org/10.1016/j.ejor.2025.05.014). Compares all-or-nothing switching with constant fractions for one stake by first-order stochastic dominance as the horizon grows, for a bounded proportion of periods in the stock (Theorem 1).
- Moshe Shaked and J. George Shanthikumar, *Stochastic Orders* (2007), [doi:10.1007/978-0-387-34675-5](https://doi.org/10.1007/978-0-387-34675-5). Theorem 3.A.35 orders linear combinations of exchangeable random variables in the convex order by majorization of the coefficients.

## Authorship and review

AI systems produced the statements, proofs and documentation. The human author curates the release. Model identities omitted from this record were not preserved for every stage. No human mathematician has yet refereed the proof.

License: Apache-2.0.

Note: `READER_CHECKSUMS.json` lists shipped files whose bytes differ from the audited source file: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
