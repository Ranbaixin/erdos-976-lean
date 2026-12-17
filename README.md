# Common late prime factors in short divisor windows

Ranbaixin is the project author and maintainer. OpenAI Codex developed the argument in the [source preprint](https://github.com/Ranbaixin/prime-factors-polynomial-products/blob/4df21b3a94838b5ba36297190a61d07338449be1/PAPER.md) and wrote its manuscript. OpenAI Codex also developed the finite refinements here and prepared the Lean proofs, comparison statements and documentation.

We prove a quantitative localization theorem for weighted divisors of a squarefree product of primes. Its error decays exponentially in the number of blocks retained after a reference index. The theorem applies at a maximizing index determined by fixed block counts. The proof estimates the cost of forbidding repeated primes directly.

## 1. Prime assignments

Fix an irreducible $f\in\mathbb Z[X]$ of degree $d\ge2$. Give each label $q$ in a finite set $Q$ a block $b(q)\in\{0,\ldots,J\}$ and a finite set $\mathcal P_q$ of allowed primes satisfying

$$
p\ge 2d,\qquad e^{b(q)-1}<\log p\le e^{b(q)}.
$$

An assignment chooses one prime $p_q\in\mathcal P_q$ for each label. We retain only assignments in which the chosen primes are distinct. Let $\rho_f(p)$ be the number of roots of $f$ in $\mathbb Z/p\mathbb Z$. Assign to each retained configuration the weight

$$
\prod_q \lambda_f(p_q), \qquad
\lambda_f(p)=\frac{\rho_f(p)}{p-\rho_f(p)}.
$$

Write $\mu(E)$ for the sum of these weights over a set $E$ of retained configurations, and $Z$ for the sum over all retained configurations. The estimate below is an inequality of finite sums, including when $Z=0$.

Fix natural numbers $i,K,H$. Assume there are at most $H$ labels in each block through $i$. For every integer $m>K$ with $i+m\le J$, assume there are at most $1.01m$ labels in blocks $i+1$ through $i+m$. Take any $R\ge0$ at most $\sum_{p\in\mathcal P_q}\lambda_f(p)$ for each label with $b(q)>i+K$. One can use the minimum of these finite sums, or $1$ if there are no such labels. A uniform positive lower bound for this minimum as the data vary is a separate arithmetic question.

## 2. The weighted divisor estimate

Write $N=\prod_q p_q$. Identify a divisor of $N$ with its unique subset $A$ of labels. Call it admissible if it uses at most $H$ labels per block and if

$$
\#\{q\in A:t<b(q)\le t+m\}\ge0.99m
\qquad(0\le t,\ K\le m,\ t+m\le J).
$$

For a family $\mathcal A$ of divisors and weights $0\le w_q\le1$, put

$$
\Delta(\mathcal A,w)=\sup_{v\in\mathbb R}
 \sum_{\substack{A\in\mathcal A\\v<\sum_{q\in A}\log p_q\le v+1}}\ \prod_{q\in A}w_q.
$$

Use $\Delta_{\rm ad}$ for the admissible family and $\Delta_{i+K}$ for **all** divisors supported through block $i+K$. The latter includes all divisors if $i+K\ge J$. Define

$$
T_K=\frac{\exp(-0.79(K+1))}{1-\exp(-0.79)},\qquad
C(H,D)=(4H+3)D e^2\log 4.
$$

The main theorem `polynomial_delta` proves

$$
R\,\mu\bigl(\exists w\in[0,1]^Q:
  \Delta_{\rm ad}(w)>\Delta_{i+K}(w)\bigr)
 \ \le\ \bigl(C(H,2d)+20d\bigr)T_K Z.
$$

Thus the exceptional set works simultaneously for all multiplicative weights, even if the weights are chosen after the primes are revealed. When $R,Z>0$, divide by $RZ$ to obtain a probability bound. No asymptotic cutoff on $K$ is needed.

The stronger `polynomial_localization` bounds failure of a structural property by the same right hand side. On the good configurations, any two divisors satisfying the lower count inequalities starting at $t=i$ for $m>K$ and lying at logarithmic distance at most one have identical factors after $i+K$. It holds simultaneously for all such pairs. Removing the common factor translates each unit window and injects its divisors into the shorter product without decreasing their weights.

## 3. Proof and finite refinements

* **Last differing block.** If the last discrepancy is at $i+m$, each divisor omits at most $0.02m$ labels in the intervening blocks. Weighting each omitted subset $U$ by $e^{-4|U|}$ bounds their number by $e^{0.105m}$, since $e^{-4}\le1/50$ and there are at most $1.01m$ available labels. Counting ordered pairs costs $e^{0.21m}$.
* **One coordinate.** The entire prefix has logarithm at most $B=2He^i$. Fix all draws except one differing label in block $i+m$. The possible logarithms of this prime lie in one interval of radius $B+1$, regardless of the prefix subsets. For atom weights $u(p)\ge0$ with $p\,u(p)\le D$, a unit bin in block $j$ has mass at most $D e^{2-j}\log 4$ by Chebyshev's bound $\sum_{p\le x}\log p\le x\log 4$. Covering the interval takes at most $2B+3$ bins. The mass in the free coordinate for one pair is at most $C(H,D)e^{-m}$. For independent normalized draws, summing over pairs and distances gives $C(H,D)T_K$.
* **Distinctness.** In a nonempty section with the other coordinates fixed, only primes already used in the same block are forbidden. Their combined mass is at most $2mD e^{-m}\le10D T_K$. Let $\eta=10D T_K$. If $R>\eta$, every nonempty section has permitted mass at least $R-\eta$. Exchanging the chosen coordinate with a fresh draw transfers each section estimate to the full assignment sum. For bad mass $E$ this gives $(R-\eta)E\le C(H,D)T_K Z$. When $R\le\eta$, the same inequality follows from nonnegativity. Adding $\eta E\le\eta Z$ gives $RE\le(C(H,D)+10D)T_K Z$. This argument permits arbitrary finite alphabets and unnormalized nonnegative atom weights.
* **Polynomial weights.** Primitivity excludes the zero reduction at every prime. The finite-field root bound gives $\rho_f(p)\le d$ and hence $p\,\lambda_f(p)\le2d$ for $p\ge2d$. This supplies $D=2d$.

## 4. Relation to the preprint

The target is the fixed-count argument in Section 4, from the admissibility condition (12) and upper count condition (14) to the common late factors and inequality (15). The source uses a Poisson representation. Here the distinctness constraint is treated within each one-coordinate section. The exponent $0.79$ replaces $0.6$ in the geometric summation. It concerns this localization error alone.

In the source, take identical alphabets within each block. Fixing the counts makes the maximizing index of $e^{-i}\prod_{b(q)\le i}(1+w_q)$ deterministic when the weights are constant within blocks. Each unlabelled choice has the same number of labellings, and a tilt multiplying the odds by a blockwise constant cancels on normalization. This explains the fixed-count model. These identifications with the paper's random experiment are explanatory. The Lean theorems start with the finite assignment sums.

The symbols $H$ and $R$ here denote a count cap and a lower bound for late atom sums. In the preprint the cap is $b'$. For example, if $Z>0$, $R$ is bounded below by a positive constant, $H=O(\log L)$ and $K\ge400\log L$, the displayed finite estimate gives a failure probability of $O((1+\log L)L^{-316})$ with constants depending on $d$, the cap bound and the lower bound for $R$. This illustration is outside the formal comparison.

The comparison leaves open the prime ideal estimates, transfer from polynomial values, local moment bounds, distribution of the block counts, and the remainder of the asymptotic argument. It proves neither the preprint's greatest-prime-factor bound nor [Erdős problem 976](https://www.erdosproblems.com/976). No priority claim is made.

## 5. Verification

Use Lean 4.35.0 with the committed Lake manifest. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root run `lake exe cache get` and `lake build`. To check the proof file with warnings treated as errors run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Solution.lean`.

[Solution.lean](Solution.lean) contains all proofs. [Challenge.lean](Challenge.lean) independently declares the definitions and twelve statements with one comparison placeholder per statement. Neither module imports the other. [comparator.json](comparator.json) specifies the exact targets and permitted axioms. The [formalization record](formalization.yaml) identifies the source and scope. The SHA-256 of the source manuscript at the linked revision is `896e1142a520703b4e2a2f979f32b2dba71bb96d498a26025d226dd0ffba3ec0`.

Run `lake comparator --config=comparator.json --paranoid` to check the independent challenge against the solution.
