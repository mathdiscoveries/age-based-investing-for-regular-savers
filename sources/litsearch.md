# Search log

> This package omits the external scripts described here.

Claim: Is every age-based stock allocation wrong for every risk-averse person who saves regularly?
Role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T10:35:14Z | arxiv |  |  | all:"glide path" AND (all:"stochastic dominance" OR all:"adaptive") | 0 | 0 | records/20261223T103514Z-arxiv-all-glide-path-and-all-stochastic-domina.json |
| 2026-12-23T10:35:24Z | hexagon |  |  | target date funds stochastic dominance deterministic glide paths regular contributions | 0 | 0 | records/20261223T103524Z-hexagon-target-date-funds-stochastic-dominance-d.json |
| 2026-12-23T10:35:25Z | datacite |  |  | Forsyth AND (conjecture OR glide OR retirement) | 8 | 8 | records/20261223T103525Z-datacite-forsyth-and-conjecture-or-glide-or-retir.json |
| 2026-12-23T10:35:32Z | oeis |  |  | geometric sums | 10+ | 10 | records/20261223T103532Z-oeis-geometric-sums.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | https://www.sciencedirect.com/science/article/pii/S0378426620302570 | The cost of diversification over time, and a simple way to improve target-date funds | relative | “This result applies to the investor's total portfolio.” The glide path keeps exposure including human capital “on average constant over time”. |
| C2 | web | https://arxiv.org/pdf/1705.00543 | Are target date funds dinosaurs? Failure to adapt can lead to extinction. | relative | “Based on these synthetic market results for this case with regular contributions” (§ on synthetic tests). The adaptive comparison is numerical. |
| C3 | web | https://cs.uwaterloo.ca/~paforsyt/adaptive_vs_det.pdf | Optimal Asset Allocation for Retirement Saving: Deterministic vs. Time Consistent Adaptive Strategies | relative | “We develop adaptive strategies based on two objective functions” including “expected quadratic shortfall.” |
| C4 | web | https://cs.uwaterloo.ca/~paforsyt/glide_path_bad_idea.pdf | Target Date Funds: a bad idea whose time has come | relative | “the same mean and variance of the final wealth” is a moment comparison. |
| C5 | web | https://people.umass.edu/kazemi/871/Dybvig.pdf | Inefficient Dynamic Portfolio Strategies or How to Throw Away a Million Dollars in the Stock Market | relative | “completeness of frictionless complete markets with equally probable states” in the introductory model. |
| C6 | web | https://www.sciencedirect.com/science/article/abs/pii/S0165188999000950 | On dynamic investment strategies | relative | “the stock price follows a multiplicative random walk” with emphasis on “the limiting form of our results as the trading interval approaches zero.” |
| C7 | web | https://www.sciencedirect.com/science/article/pii/016518899290044F | Labor supply flexibility and portfolio choice in a life cycle model | relative | “This paper examines the effect of the labor-leisure choice on portfolio and consumption decisions over an individual's life cycle.” |
| C8 | web | https://web.ma.utexas.edu/users/zariphop/pdfs/TZ-17.pdf | Optimal Consumption and Portfolio Choice with Borrowing Constraints | relative | “consumption and portfolio choice of an infinitely lived agent” |
| C9 | web | https://www.bayes.citystgeorges.ac.uk/faculties-and-research/research/bayes-knowledge/2013/september/a-simple-formula-for-optimal-management-of-individual-pension-accounts | Simple explicit formula for near-optimal stochastic lifestyling | relative | “for low levels of accumulated capital it is optimal to invest fully in stocks” describes balance dependence. |
| C10 | web | https://ideas.repec.org/a/wsi/ijtafx/v15y2012i02ns0219024912500136.html | An Explicit Option-Based Strategy That Outperforms Dollar Cost Averaging | relative | “The optimal strategy we propose is static and consists in purchasing a suitable portfolio of path-independent options.” |
| C11 | web | https://www.bacheliercongress.com/2010/abstracts/contributed.html | Explicit Representation of Cost-Efficient Strategies | relative | “construct a financial derivative that dominates in the sense of first-order stochastic dominance” |
| C12 | web | https://housefinance.dauphine.fr/fileadmin/mediatheque/houseoffinance/documents/international_pension_workshop/11th_workshop/Article_BERNARD___KWAK.pdf | Dynamic Preferences for Popular Investment Strategies in Pension Funds | relative | “In the Black-Scholes setting” the authors rationalize life-cycle funds for “some explicit expected utility maximizers”. |
| C13 | web | https://repositorio.colmex.mx/downloads/qv33rz25m?locale=en | Mexican Target-Date Funds Behind the Scenes: The Effects of Value-at-Risk on Retirement Savings | relative | “bootstrapped historical data and Monte Carlo simulation to estimate real savings” in the Mexican case. |
| C14 | web | https://ideas.repec.org/a/eee/ejores/v326y2025i3p724-731.html | The cost of uninformed market timing | relative | “there is a constant-allocation strategy that dominates it by First-degree Stochastic Dominance.” This benchmark does not address improving constant shares themselves with deposits. |
| C15 | web | Shaked and Shanthikumar (2007), Theorem 3.A.35, eq. (3.A.51) | Stochastic Orders | relative | “be exchangeable random variables” and “two vectors of constants.” Majorization orders linear combinations in convex order. |

## Unavailable

- scholar: the external script not available at 2026-12-23T10:35:33Z: no search key on this machine
- core: the external script not available at 2026-12-23T10:35:34Z: no search key on this machine

## Not searched
 
- Scholar and CORE could not run without local keys. Free web substitutes are recorded below. No systematic search of unindexed seminar notes, print-only books or subscription-only full texts. Some publisher pages were available only as indexed passages or abstracts.

<!-- every source not reached: books in print, paywalled sources, sites that refused -->

## Restatements

Shared setup for A and B. For every integer n ≥ 3 take the product law of n copies of a nonconstant positive coordinate R with 1 < E R < ∞ and P(R < 1) > 0. Starting at w=0, add one before each step and update w to w+1+x(R_i−1), with x measurable in earlier coordinates and in [0,w+1]. Deterministic proportional controls use x=z_i(w+1), z_i in [0,1]. Put u=ess sup R and t=b/(1+b) for b=sum of u^j over j=0,...,n−2, with t=1 for infinite u.

A. Probability and stochastic orders. Among attainable terminal laws, classify proportional laws maximal for increasing concave order with the extra strictness condition. A competitor must weakly increase the integral of every nondecreasing concave real function on the positive half-line and strictly increase it for every strictly increasing strictly concave one with both integrals finite. Exactly the zero vector and vectors (1,...,1,z_n) with z_n ≥ t should be maximal. Search lead is convex ordering by pairwise averaging under coordinate permutations.

B. Multiobjective stochastic control. The state is w and the action constraint and transition are as above. The objective vector indexes expected terminal rewards by all nondecreasing concave real utilities on (0,∞). Seek one history-dependent admissible control weakly improving every component with strict improvement on every jointly finite strictly increasing strictly concave component. Such a control should exist for each deterministic fraction schedule except exactly all zeros and all ones through n−1 with last fraction ≥ t. Search lead is optimal feedback with deterministic income and borrowing constraints. A separate optimizer per reward would not suffice.

Both formulations include finding one competitor per linear schedule z_i=(n−i+1)/n or constant schedule in (0,1), independent of reward.

### Restatement searches and outcomes

- A. Scholar unavailable (missing key). Free web query `"stochastic dominance" "glide paths" contributions second order portfolio inefficiency` returned Levy and Levy and empirical comparisons including C13. Follow-up `"exchangeable" "convex order" portfolio returns majorization weighted sums stochastic dominance` located C15. The theorem compares fixed coefficient vectors ordered by majorization on the same exchangeable vector. It supplies a distributional comparison, with no trading constraints, strict utility requirement or classification of feasible policies.
- B. CORE unavailable (missing key). Free web query `optimal portfolio choice deterministic income borrowing constraints discrete time power utility` returned C8 and portfolio optimization literature. Follow-up `"lifestyling" stochastic dominance contributions optimal investment deterministic strategy pension Černý` located C9. Neither infinite-horizon consumption optimization nor approximate feedback for a given utility delivers the common competitor.
- Additional free web searches included `retirement "deterministic" "adaptive" strategies glide path dominance analytical proof Forsyth pension contributions`, `"dollar cost averaging" dominance path independent contributions inefficient Dybvig stochastic dominance`, `"stochastic dominance" "portfolio constraints" cost efficient incomplete markets path dependent trading strategies Dybvig`, and `"target date" "stochastic dominance" contributions "all risk" Levy stochastic lifestyling glide paths dollar shift adjacent periods`. Also checked named papers by title or author. Supplied local refuter screen reported 10 repos, zero hits and no blocking ID.

## Scope of comparisons

C1 Section 3 and Section 5 descriptions distinguish constant average exposure across time from an application to financial plus human capital. The target-date application targets total exposure on average. This does not specify a feasible adjacent dollar transfer limited by each realized financial balance. C14 also uses constant allocation as the comparator. Neither stated comparison classifies constant financial shares with new contributions. The supplied lump-sum parent likewise has a different funding model and comparator.

C2 pp. 5–7 reports synthetic and historical comparisons. C3 uses mean-variance and shortfall objectives. C4 compares moments. None establishes the required utility order for every law. C5–C6 address path dependence in specific pricing models. Replication or rearrangement under complete markets does not supply a constrained strategy for arbitrary iid laws. C10–C11 allow derivatives. C12's Black-Scholes preference recovery does not refute the discrete contribution claim. C7 allows endogenous labor decisions. C13 evaluates particular simulated glide paths.

No screened result supplies the two exceptions including the essential-supremum cutoff, or the proposed adjacent transfer against the original dollar positions. This is a literature finding only. No proof or numerical checks were performed.
