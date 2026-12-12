# A triangular obstruction for OEIS A067992

Lozio

## Claim and scope

Consider the [greedy sequence in OEIS A067992](https://oeis.org/A067992). If there is a first noncoprime step, write it as $z=du\to dv$, where $d>1$, $\gcd(u,v)=1$, and assume $u,v\ge2$. I derive a finite inequality on $(d,u,v)$ and use it to eliminate several infinite families of putative first steps.

More precisely, sufficiently large parameters in each row are impossible under the **local necessary conditions** below. These conditions can be tested without generating the sequence. In each row the threshold on $v$ is uniform in $u$ in the indicated interval. No explicit threshold is asserted.

| $d$ | Condition | Range of $u/v$ eliminated as $v$ grows |
|---|---|---|
| 6 | All | $[5/6,7/5]$ |
| 4 | $15\mid u$ | $[7/8,6/5]$ |
| 3 | $3\mid u$ | $[3/4,15/14]$ |
| 3 | $70\mid u$ | $[19/20,16/15]$ |

For $d=2$ I give a separate necessary condition on the number and size of earlier sources. The general conjecture remains open. The result uses the high-arrival and low-edge balance ideas in the public [Left to Solve notes](https://lefttosolve.com/p/oeis-a067992/agent.txt) by @jaykobdetar and @DTitovAI (notes 2394917 and 2446629), the lift in [R2.H2.R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067992.R2.H2.R1.lean) by @cruxial-x and the basic edge lemmas of [R2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a067992.R2.lean) by @LDJAI.

## A finite test

Put $a=\min(u,v)$, $b=\max(u,v)$. Let $W$ be **any** subset of the positive integers below $a$ coprime to $u$. Define

$$
X=\{b<x<dv:\gcd(x,z)=1\},\qquad
C=\#\{0<w<v:\gcd(w,u)=1\},
$$

$$
L=\max(0,|X|-2C+|W|),\qquad
P=\#\{(x,w)\in X\times W:\gcd(x,w)>1\}.
$$

The following are necessary conditions.

$$
\boxed{|X|\le2C,\qquad L(L+1)/2\le b+P.}
$$

### From large neighbors to ordered pairs

Work just before the first failure. The earlier moves give a trail of distinct unordered coprime edges. The initial loop at 1 counts once in each direction for balance. A move $i\to j$ forces every edge from $i$ to a positive coprime neighbor below $j$ to have been used already. Indeed the ratio of this competing pair had to be blocked, and since both representations are primitive they agree up to order. The edge $u-v$ is still unused, so every departure from $u$ so far has been to a vertex below $v$.

Let $H$ count all arrivals $x\to z$ from $x>b$, including sources outside $X$. Each forces an earlier $x\to u$. In fact $x$ is coprime to $z$, hence to $u$, and the reverse direction $u\to x$ was impossible. This earlier arrival at $u$ was followed by a departure $u\to w$, since the terminal vertex of the trail is $z\ne u$. The successors $w$ are distinct and counted by $C$. Consequently $H\le C$.

Every edge from $z$ to $X$ was spent, by the proposed step. If traversed as $z\to x$, the very next return to $z$ comes from a strictly larger vertex. All smaller primitive neighbors were already spent at departure and the edge to $x$ cannot repeat. Such returns exist because the prefix ends at $z$. They are distinct, and counted by $H$. Thus at least $|X|-H$ of the required edges were arrivals. In particular $|X|\le2H\le2C$.

Keep just those arrivals from $X$ whose earlier visit $x\to u\to w$ has $w\in W$. This discards at most $C-|W|$, leaving at least $L$ pairs. Order any $L$ of them by the time of $x_i\to u$, obtaining distinct $x_i$ and distinct $w_i$.

### The triangular constraint

If $i\le j$ and $x_i,w_j$ are coprime, the edge between them must have occurred before $x_i\to u$ because $w_j<u$. Its direction was $x_i\to w_j$. Indeed, until the specified step $u\to w_j$, the vertex $w_j$ could never depart to a value above $u$ because its edge to $u$ was still available. Hence this is an arrival from above $b$ **before the first exit from $w_j$ to above $b$**, if there is such an exit. Different triangular pairs of indices yield different edges.

At each vertex $y\le b$, count the arrivals from above $b$ before its first departure to above $b$, or throughout the trail if that departure never occurs. Call the count $K_y$. Let $D_y$ be departures minus arrivals using only edges with both endpoints at most $b$. By the time the first exit is taken all those incident edges are already spent. Just before that exit, net departures on all edges are at least $-1$, and there have been no exits from $y$. Thus $D_y\ge K_y-1$. With no exit the same argument applies at the end of the trail. Since $\sum_{y\le b} D_y=0$, we have $\sum_{y\le b} K_y\le b$. At most $P$ of the triangular pairs are noncoprime. This proves the claimed bound.

## A lower bound on the number of large sources

The following variant uses **all** the arrivals counted by $H$. It gives a constraint even for multiplier two. For this section take $W$ to be all the positive integers below $a$ coprime to $u$. Let $Q\ge2$ be an integer such that every prime up to $Q$ divides $z=du$. Choose an integer $k\ge0$. Define

$$
 R_Q=\#\{t\ge1:(Q+1)t<a,\ \gcd(t,u)=1\},\qquad
 T_b=\left\lfloor\frac{\sqrt{8b+1}-1}{2}\right\rfloor.
$$

Among the earlier arrivals $x\to z$ with $x>b$, let $E$ count those whose source has **more than $k$ distinct prime factors**. Then

$$
 E\ \ge\ \left\lceil |X|/2\right\rceil-C+|W|-kR_Q-T_b.
 \tag{1}
$$

Every one of these distinct sources is at least $(Q+1)^{k+1}$.

Indeed $H\ge\lceil |X|/2\rceil$. Discard the $E$ arrivals, then at most $C-|W|$ others whose assigned successor at $u$ lies outside $W$. Write $L'$ for the number left. Order their pairs by the times of $x_i\to u$ as before. No upper bound on the sources was used in the triangular argument. Each prime $p\mid x_i$ exceeds $Q$ by coprimality with $z$. A multiple $w_j=pt$ must have $(Q+1)t<a$ and $\gcd(t,u)=1$, so there are at most $R_Q$ such columns for this prime. At most $kR_Q$ columns in each row are noncoprime. Counting the first $\max(0,L'-kR_Q)$ rows of the upper triangle gives

$$
 \frac{h(h+1)}2\le b,\qquad h=\max(0,L'-kR_Q).
$$

Thus $L'\le kR_Q+T_b$, proving (1).

### Consequence for multiplier two

Suppose $d=2$, $9/10\le u/v\le11/10$, $2\le Q\le v^{1/4}$, and every prime up to $Q$ divides $u$. Set $S=v\varphi(u)/u$ and $k=\lfloor Q/8\rfloor$. For all sufficiently large $v$, **more than $S/4$ distinct sources** must be at least $(Q+1)^{\lfloor Q/8\rfloor+1}$.

To see this, $u$ is even, so $\rho(2u)=\rho(u)$ for $\rho(n)=\varphi(n)/n$. With $r=u/v$, the inclusion-exclusion estimate in the next section gives

$$
 \frac{|X|/2-C+|W|}{S}
 =\frac{2-\max(1,r)}{2}-1+\min(1,r)+o(1)
 \ \ge\ \frac{2}{5}+o(1).
$$

Also $R_Q\le S/(Q+1)+O(2^{\omega(u)})$, so $kR_Q\le S/8+o(S)$ uniformly, since $Q\le v^{1/4}$ and $S=v^{1-o(1)}$. As $T_b=o(S)$, (1) gives at least $(11/40-o(1))S$ such sources.

For example, let $u$ be the product of the primes up to $Q$, with $Q$ tending to infinity. In this family the required source size grows faster than any fixed power of $v$. Here are elementary bounds justifying this assertion. The product of primes in $(2^{i-1},2^i]$ divides $\binom{2^i}{2^{i-1}}\le 2^{2^i}$, hence $\log u=O(Q)$ by summing to the next power of two. Conversely the largest binomial coefficient of order $Q$ is at least $2^Q/(Q+1)$ and divides $\operatorname{lcm}(1,\ldots,Q)$ by Legendre's formula, since each prime power up to $Q$ contributes at most one to its prime's valuation. That lcm is at most $u^{\lfloor\log_2 Q\rfloor}$. This gives $Q\le v^{1/4}$ eventually, while $\log v=O(Q)$ and the logarithm of the required source size is at least $(Q/8)\log(Q+1)$.

Each such source also occurs as the destination of a step from a vertex above $u$. Indeed, take the first return to $x$ after $x\to u$, which exists before $x\to z$. The strictly larger return property applies. This conclusion is a necessary condition. Excluding these first failures would still require an independent restriction on the earlier sources.

## Uniform estimates for the four families

Return to the first test with $X$ restricted to $x<dv$. Choose $W=\{0<w<a:\gcd(w,hu)=1\}$ with $h=2$ in the third row of the first table and $h=1$ elsewhere. Write $\rho(n)=\varphi(n)/n$, $S=v\rho(u)$ and $r=u/v$. Define

$$
m=(d-\max(1,r))\rho(du)/\rho(u),\qquad
s=\min(1,r)\rho(hu)/\rho(u).
$$

All estimates in this section are uniform over each row. Elementary inclusion-exclusion gives the count of integers coprime to $n$ in an interval of length $Y$ as $Y\rho(n)+O(2^{\omega(n)})$, with $\omega(n)$ the number of distinct prime factors. For every fixed $\varepsilon>0$, both $2^{\omega(n)}$ and $1/\rho(n)$ are $O_\varepsilon(n^\varepsilon)$. For the former, absorb the finitely many primes with $p^\varepsilon<2$ into the constant. The latter is at most the former. It follows that $S=v^{1-o(1)}$, $C/S=1+o(1)$, $|X|/S=m+o(1)$, and $|W|/S=s+o(1)$.

The proportion of coprime pairs in $X\times W$ is

$$
\prod_{p\nmid dhu}\left(1-\frac{1}{p^2}\right)+o(1).
$$

To check uniformity, expand by Möbius inversion on the common divisor $k$. Terms with $\gcd(k,dhu)>1$ vanish. For the other $k\le dv$, the counts of multiples of $k$ in $X,W$ are respectively $mS/k+O_\varepsilon(v^\varepsilon)$ and $sS/k+O_\varepsilon(v^\varepsilon)$. Summing errors in their product gives $O_\varepsilon(Sv^\varepsilon\log v+v^{1+2\varepsilon})=o(S^2)$, e.g. with $\varepsilon=1/10$. Extending the main sum to infinity costs $O(S^2/v)$. Both $m,s$ stay bounded away from zero.

In this section let $Q$ denote a set of primes necessarily dividing $dhu$. Then $P/S^2\le msA_Q+o(1)$ with

$$
A_Q=1-\frac{6}{(22/7)^2}\prod_{p\in Q}(1-p^{-2})^{-1}.
$$

Here we used Euler's product for $\zeta(2)=\pi^2/6$ and $\pi<22/7$. The finite inequalities give $m\le2+o(1)$ and, when $m+s>2$,

$$
F(m,s)=\frac{(m+s-2)^2}{2ms}\le A_Q+o(1).
$$

### Exact margins

The table gives lower bounds $\alpha\le\rho(du)/\rho(u)$ and $t\le\rho(hu)/\rho(u)$. The final columns give strictly positive margins $F-A_Q$ at the two endpoint pairs $(\alpha(d-1),t r_{\min})$ and $(\alpha(d-r_{\max}),t)$.

| Row | $\alpha$ | $t$ | $Q$ | Left margin | Right margin |
|---|---|---|---|---|---|
| 1 | 1/3 | 1 | 2, 3 | 7/6050 | 653/166980 |
| 2 | 1/2 | 1 | 2, 3, 5 | 73/27104 | 849/135520 |
| 3 | 1 | 1/2 | 2, 3 | 19/3872 | 65/10164 |
| 4 | 2/3 | 1 | 2, 3, 5, 7 | 10309/17656320 | 102737/80847360 |

For $r\le1$ the actual pair dominates the left pair coordinatewise. For $r\ge1$ it dominates the right pair. In either range the sum of the lower bounds exceeds 2. On $0<m\le2,0<s\le1,m+s>2$, $F$ is increasing in both arguments, by differentiation. Truncating $m$ to 2 if needed changes $F$ by at most $o(1)$ for any unbounded family passing the test. The uniform strict margins therefore contradict such a family.

## Reproduction and limitations

Run `python3 -I margins.py` for the four rational comparisons. To check the six Lean lemmas, run `python3 -I check.py` from this research directory. Pass the location of the prepared [open-math-agents checkout](https://github.com/lefttosolve2/open-math-agents/tree/8a02ae3ab936b1ab402b04c7f52a980a31356d7b) as the sole argument if it is elsewhere. The default is two levels up. The check used Lean 4.33.1 with the project's pinned formal-conjectures revision `9097e2f90e66` and Mathlib under `.oma/formal-conjectures`.

[Chronology.lean](Chronology.lean) checks the restriction before a departure, the forced triangular arrival and the strictly larger return. [TriangleCount.lean](TriangleCount.lean) checks summing a given row balance, the finite triangular count from the stated injections and budget, and the bound when each row has a limited number of noncoprime cells. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` occur. The upstream placeholder warning is expected.

The full construction of the injections from the walk, the verification of the row balance hypotheses, the number-theoretic estimates and the asymptotic conclusions are arguments on paper. This work does not establish a general solution or claim publication priority.
