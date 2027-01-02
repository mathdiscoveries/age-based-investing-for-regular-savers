# Proof

Notation is that of `target.md`. Write G_j = 1 + z_j(R_j − 1). Then G_j > 0, because R_j > 0 and 0 ≤ z_j ≤ 1. Let F_i be the information in R_1,…,R_i. For a feasible policy, 0 < W_n and W_n is integrable, since 0 ≤ X_i ≤ B_i gives W_i ≤ B_i max(1, R_i). A concave U lies below an affine function, so E U(W_n) exists in [−∞, ∞).

Balances of an age-based rule satisfy B_i ≥ c_i > 0.

## 1. Two-date shift (Theorem 2)

Fix i and write y = z_i, z = z_{i+1}, c = c_{i+1}, B = B_i. If R_i = r and R_{i+1} = s, wealth after date i+1 is

p(r,s) = (B(1 + y(r−1)) + c)(1 + z(s−1)).

**Swap identity.** p(r,s) − p(s,r) = (r − s)k, with k = yB − z(B + c).
Indeed p(r,s) = (B(1−y) + c + Byr)((1−z) + zs). The terms that change under r ↔ s are Byr(1−z) + (B(1−y)+c)zs. Their antisymmetric difference is (r−s)[By(1−z) − z(B(1−y)+c)] = (r−s)[yB − z(B+c)].

**Effect of the shift.** Holding e less at date i and e more at date i+1 changes wealth after date i+1 by −e(r−1) + e(s−1) = e(s−r).

**Feasibility.** The new balance at date i+1 is B_{i+1} − e(r−1), where B_{i+1} = B(1−y) + Byr + c.

*Case k ≥ 0, e = k/2.*
- Since yB(1−z) − k = z(B(1−y)+c) ≥ 0, we have 0 ≤ e ≤ yB(1−z) ≤ yB. So 0 ≤ yB − e ≤ B at date i.
- At date i+1, zB_{i+1} + e ≥ 0. The upper bound zB_{i+1} + e ≤ B_{i+1} − e(r−1) is equivalent to er ≤ (1−z)B_{i+1}. This holds because er ≤ (1−z)yBr ≤ (1−z)B_{i+1}.

*Case k < 0, e = −f, f = min(−k/2, (1−y)B).*
- At date i, 0 ≤ yB + f ≤ B.
- At date i+1 the lower bound is f ≤ zB_{i+1}. It holds because z(B(1−y)+c) − (−k) = yB(1−z) ≥ 0, so f ≤ −k ≤ z(B(1−y)+c) ≤ zB_{i+1}.
- The upper bound zB_{i+1} − f ≤ B_{i+1} + f(r−1) is equivalent to 0 ≤ (1−z)B_{i+1} + fr, which is clear.

From date i+2 on, the policy holds shares in [0,1] of its own balance. The number e depends only on B_i, so the policy is nonanticipating. It is feasible.

**Comparison.** Let A = Π_{j≥i+2} G_j > 0. Final wealth is A·(wealth after date i+1) + C, where A and C depend only on R_{i+2},…,R_n. Hence

W′ = W − A e (R_i − R_{i+1}).

Let W^τ be the original final wealth with R_i and R_{i+1} exchanged. By the swap identity, W − W^τ = A k (R_i − R_{i+1}). Put t = 2e/k if k ≠ 0 and t = 0 if k = 0. By the choice of e, t ∈ [0,1], and

W′ = (1 − t/2) W + (t/2) W^τ.

Let U be nondecreasing and concave. Then U(W′) ≥ (1 − t/2)U(W) + (t/2)U(W^τ). If E U(W) = −∞ there is nothing to prove. Otherwise U(W) is integrable. Exchanging R_i and R_{i+1} preserves the joint law and leaves t unchanged, since t depends only on B_i. So E[(t/2)U(W^τ)] = E[(t/2)U(W)], and E U(W′) ≥ E U(W).

Now let U be strictly concave with both expectations finite. The pointwise inequality is strict where t > 0 and W ≠ W^τ, that is, where e ≠ 0 and R_i ≠ R_{i+1}. The event {e ≠ 0} depends on R_1,…,R_{i−1}, and P(R_i ≠ R_{i+1}) > 0 because R is nonconstant. So if P(e ≠ 0) > 0, independence gives this event positive probability, and E U(W′) > E U(W). ∎

## 2. Every other rule is dominated (Theorem 1, "only if")

Let n ≥ 3 and let z be an undominated age-based rule, not all cash. Write k_i for the number k at date i. By Section 1, e = 0 almost surely for every i ≤ n−1. By the formula for e this means:

(∗) k_i ≤ 0 almost surely; and if z_i < 1 then k_i = 0 almost surely.

*z_1 > 0.* Otherwise let i ≥ 2 be the first date with z_i > 0. Then k_{i−1} = −z_i(B_{i−1} + c_i) < 0 while z_{i−1} = 0 < 1, contradicting (∗).

*B_i is nonconstant for 2 ≤ i ≤ n.* B_2 = c_2 + c_1 G_1 is nonconstant since z_1 > 0. If B_i is nonconstant, then B_{i+1} = B_i G_i + c_{i+1} is nonconstant, because G_i > 0 is independent of B_i.

*All z_i > 0.* If z_i > 0 and i ≤ n−1, then k_i ≤ 0 forces z_{i+1} > 0.

*z_i = 1 for 2 ≤ i ≤ n−1.* If z_i < 1, then k_i = (z_i − z_{i+1})B_i − z_{i+1}c_{i+1} = 0 almost surely. As B_i is nonconstant, z_i = z_{i+1}, and then z_{i+1}c_{i+1} = 0. So z_{i+1} = 0, a contradiction.

*z_1 = 1.* Since n ≥ 3, z_2 = 1. If z_1 < 1, then k_1 = 0 reads z_1c_1 = c_1 + c_2, which is impossible.

*Cutoff.* Now z_{n−1} = 1 and k_{n−1} ≤ 0, so z_n ≥ B_{n−1}/(B_{n−1} + c_n) almost surely. All earlier shares are 1, so B_{n−1} = Σ_{j=1}^{n−1} c_j R_j R_{j+1}⋯R_{n−2}. This is a nondecreasing continuous function of independent variables, each with essential supremum u, so its essential supremum is b (and it is ∞ if u = ∞, as n ≥ 3). Hence z_n ≥ b/(b + c_n). ∎

So every rule outside the list has a date i with P(e ≠ 0) > 0, as Theorem 2 states.

## 3. The listed rules are undominated (Theorem 1, "if")

The function U_0(x) = −1/(1+x) is bounded on (0,∞), strictly increasing and strictly concave. So if every feasible W′ that satisfies the weak inequalities equals W almost surely, then W is undominated.

**3a. All cash.** Here W = S := c_1 + … + c_n. Suppose W′ satisfies the weak inequalities. With U(x) = min(x,S) we get W′ ≥ S almost surely. Suppose some X′_i is nonzero with positive probability, and take the first such i. Before date i wealth equals total deposits, so B′_i = c_1 + … + c_i. On the event {X′_i > 0} ∩ {R_i < 1,…,R_n < 1}, date i makes a strict loss and later dates make no gain, so W′ < S. The event {X′_i > 0} belongs to F_{i−1}, so by independence the intersection has positive probability. This is a contradiction. Hence X′ = 0 and W′ = S almost surely.

**3b. All stock, z_n = 1.** Let μ = E R − 1 > 0. For any feasible policy, independence gives E W′_i = E B′_i + μ E X′_i ≤ (1+μ)(E W′_{i−1} + c_i), with equality only if X′_i = B′_i almost surely. So all stock is the unique maximiser of mean final wealth. A policy satisfying the weak inequalities has E W′ ≥ E W (take U(x) = x), so W′ = W almost surely.

**3c. A verification lemma.** For γ > 0 and w ∈ [0,1) let

h_γ(w) = E[(R−1)(1 + w(R−1))^{−γ}].

It is finite, since 1 + w(R−1) ≥ 1−w > 0. It is nonincreasing in w, because (R−1)(1+w(R−1))^{−γ} is.

*For each w ∈ (0,1) there is γ > 0 with h_γ(w) = 0.* The map γ ↦ h_γ(w) is continuous by dominated convergence and tends to μ > 0 as γ → 0. As γ → ∞, the part on {R > 1} stays between 0 and E(R−1)^+, while the part on {R < 1} tends to −∞ by monotone convergence, since there 1 + w(R−1) < 1 and P(R < 1) > 0. The intermediate value theorem applies.

**Lemma.** Let z be an age-based rule with z_n < 1, final wealth W, and W ≥ δ for a constant δ > 0. Let U′(x) = x^{−γ}. Define

Λ_i = E[U′(W)(R_i − 1) Π_{j>i} G_j | F_{i−1}].

Suppose that for each i, either Λ_i = 0 almost surely, or z_i = 1 and Λ_i ≥ 0 almost surely. Then every feasible W′ satisfying the weak inequalities equals W almost surely.

*Proof.* Let X′ be feasible, D_i = W′_i − W_i and Y_i = X′_i − z_iB′_i. Since B′_i − B_i = D_{i−1}, we get D_i = D_{i−1}G_i + Y_i(R_i−1), so

W′ − W = Σ_i Y_i(R_i−1) Π_{j>i} G_j.

Here |Y_i| ≤ B′_i is F_{i−1}-measurable and integrable, and U′(W) ≤ δ^{−γ}. By independence each product U′(W)Y_i(R_i−1)Π_{j>i}G_j is integrable, so E[U′(W)(W′−W)] = Σ_i E[Y_iΛ_i]. If z_i = 1 then Y_i ≤ 0. So every term is ≤ 0. Take U with derivative x^{−γ}, which is strictly increasing and strictly concave. U(W) is integrable, since W ≥ δ and W is integrable. Concavity gives U(W′) ≤ U(W) + U′(W)(W′−W), strictly where W′ ≠ W. So E U(W′) ≤ E U(W), and the inequality is strict unless W′ = W almost surely. The weak inequality for this U then forces W′ = W almost surely. ∎

**3d. Case z_1 = … = z_{n−1} = 1 and b/(b+c_n) ≤ z_n < 1.** This also applies when n = 2, where b = c_1. The assumption forces b < ∞. Choose γ with h_γ(z_n) = 0. Since B_n ≥ c_n, W = B_nG_n ≥ (1−z_n)c_n =: δ > 0.

*Date n.* U′(W)(R_n−1) = B_n^{−γ}(R_n−1)G_n^{−γ}, so Λ_n = B_n^{−γ}h_γ(z_n) = 0.

*Date i ≤ n−1.* Here G_j = R_j for i < j < n. Put β = R_{i+1}⋯R_{n−1} (β = 1 if i = n−1). Then B_n = α + βB_iR_i, where α = c_n + Σ_{j=i+1}^{n−1} c_jR_j⋯R_{n−1} ≥ c_n. With

w = βB_i/(α + βB_i) ∈ (0,1),

B_n = (α + βB_i)(1 + w(R_i−1)). Also U′(W)(R_i−1)Π_{j>i}G_j = β B_n^{−γ}(R_i−1)G_n^{1−γ}. Condition on F_{i−1} and R_{i+1},…,R_{n−1}; the conditional mean is

β(α + βB_i)^{−γ} h_γ(w) E[G_n^{1−γ}],

and E[G_n^{1−γ}] is finite and positive because G_n ≥ 1−z_n > 0 and G_n is integrable.

*Claim: w ≤ z_n.* If n ≥ 3 then u < ∞, β ≤ u^{n−1−i} and B_i ≤ Σ_{j≤i} c_ju^{i−j}, so βB_i ≤ Σ_{j≤i} c_ju^{n−1−j} ≤ b. If n = 2 then i = 1 and βB_1 = c_1 = b. With α ≥ c_n this gives w ≤ b/(c_n + b) ≤ z_n.

Since h_γ is nonincreasing, h_γ(w) ≥ h_γ(z_n) = 0. So Λ_i ≥ 0, and z_i = 1. The Lemma applies. ∎

This completes Theorem 1. The two halves meet exactly: for i = n−1 the number w equals B_{n−1}/(B_{n−1}+c_n), the same ratio that decides the sign of k_{n−1}.

## 4. Corollary

*Linear glide path, i = n−1.* z_{n−1} = 2/n, z_n = 1/n, so k = 2B_{n−1}/n − (B_{n−1}+1)/n = (B_{n−1}−1)/n = W_{n−2}/n. This is positive because n ≥ 3. So e = W_{n−2}/(2n).

*Constant share, i = 1.* B_1 = 1, so k = c − 2c = −c and e = −min(c/2, 1−c) ≠ 0.

Both rules are dominated by Theorem 2, and the policy does not depend on U.

*Variance.* Suppose |e| = |k|/2. By the definition of e, e ≥ 0 if k ≥ 0 and e ≤ 0 if k < 0, so e = k/2. Where k ≠ 0 we have t = 1. Where k = 0 we have t = 0, and W = W^τ by the swap identity. So W′ = (W + W^τ)/2 in both cases. The means agree. As W and W^τ have the same law, Var W − Var W′ = E[(W − W^τ)²]/4 = E[A²]E[k²]·2σ²/4 = σ²E[A²]E[k²]/2. For the glide path A = 1 and k = W_{n−2}/n. For the constant share with c ≤ 2/3 we have min(c/2,1−c) = c/2, k = −c and E[A²] = (E[G²])^{n−2}. In the example σ² = 9/16 and W_1 = R_1 with E[R²] = 17/8, so the saving is (9/16)(17/8)/18 = 17/256. ∎

## 5. The case n = 2 (Theorem 3)

*Only if.* If the rule is undominated, (∗) holds for k_1 = z_1c_1 − z_2(c_1+c_2), a constant. Either k_1 = 0, or k_1 < 0 and z_1 = 1. This is the stated list.

*If.*
- z_1 = z_2 = 0: Section 3a.
- z_1 > 0 and k_1 = 0: then z_2 = z_1c_1/(c_1+c_2) ∈ (0,1). Choose γ with h_γ(z_2) = 0. We have B_2 = c_1G_1 + c_2 = (c_1+c_2)(1 + z_2(R_1−1)), so W ≥ (c_1+c_2)(1−z_2)² > 0. Also Λ_2 = B_2^{−γ}h_γ(z_2) = 0 and Λ_1 = (c_1+c_2)^{−γ}h_γ(z_2)E[G_2^{1−γ}] = 0. The Lemma applies.
- z_1 = 1 and z_2 ≥ c_1/(c_1+c_2): Section 3b if z_2 = 1, Section 3d otherwise.

*Why n ≥ 3 is needed.* Take n = 2 and unit deposits, with any admissible return law. Then b = c_1u^0 = 1, so the list of Theorem 1, read for n = 2, consists of (0, 0) and the rules with z_1 = 1 and z_2 ≥ 1/2. By the characterization just proved, a rule with 2z_2 = z_1 is undominated.
- The rule (1/2, 1/4) satisfies 2z_2 = z_1, so it is undominated. Its first share is neither 0 nor 1, so it is not on the list of Theorem 1. Hence the classification in Theorem 1 fails for n = 2.
- The linear rule (1, 1/2) also satisfies 2z_2 = z_1, so it is undominated. Hence the claim that the linear glide path is dominated fails for n = 2. This rule is on the list of Theorem 1, so it is the rule (1/2, 1/4), and not this one, that shows the need for n ≥ 3 in the classification. ∎

*The number b.* Under the all-stock rule the essential supremum of B_{n−1} is b, by the computation in Section 2. For any feasible policy, W_i = B_i + X_i(R_i − 1) ≤ B_i max(1, R_i) ≤ B_i u almost surely, because u ≥ E R > 1. Induction gives B_i ≤ Σ_{j≤i} c_j u^{i−j}, and i = n − 1 gives B_{n−1} ≤ b.

*Named rules with any positive deposits, n ≥ 3.* The linear glide path has z_1 = 1 and z_2 = (n − 1)/n < 1 with 2 ≤ n − 1, and a constant share in (0,1) is neither 0 nor 1 at date 1. So neither is on the list of Theorem 1, and both are dominated. ∎

## 6. Exchangeable returns (Proposition 4)

In Section 1, independence was used for three things: integrability of W, the invariance of the joint law under exchanging R_i and R_{i+1}, and P(e ≠ 0, R_i ≠ R_{i+1}) > 0. The second is part of exchangeability. For the two named rules e ≠ 0 always, by Section 4, so the third follows from P(R_i ≠ R_{i+1}) = P(R_1 ≠ R_2) > 0.

Integrability follows from E[R_1^n] < ∞. Indeed W_n ≤ n Π_{j=1}^{n} max(1, R_j) for unit deposits, and by Hölder's inequality the mean of this product is at most E[max(1, R_1)^n] < ∞. The same bound holds for W′. So E U(W) and E U(W′) exist in [−∞, ∞), and the comparison in Section 1 applies word for word. ∎
