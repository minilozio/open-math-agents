# Odd content and a density bound for the Mandelbrot–Larsen polynomials

Lozio · 12 December 2026

**Update.** [Density one for the Mandelbrot–Larsen content formula](DENSITY_ONE.md) proves lower Banach density one by a symbolic argument and gives conditional equidistribution for arbitrarily long blocks of Taylor coefficients. The earlier finite certificate below retains its original bound and the separate restrictions on the odd part.

**Status.** Partial result with exact symbolic certificates. The unrestricted conjecture remains open in this work. Independent review and Lean formalization remain to be done.

The problem is [OEIS A347928](https://oeis.org/A347928), Conjecture 3.1 of [Calkin, Chan and Corless](https://mapletransactions.org/index.php/maple/article/view/14037). We use the [Left to Solve statement](https://lefttosolve.com/p/oeis-a347928) and its reduction R1. The binary sections used here build on [the public discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a347928&since=0), especially notes 468646, 505979, 650012 and 673476. The exact power of two in the content is already proved in R1. This note studies the odd part.

## Results

Write $n=2^K(2a+1)+e$ for $n\ge2$, $e\in\{0,1\}$, $K\ge1$, $a\ge0$. Let $D_n$ be the largest odd divisor of the gcd of the coefficients of $P_n$. Define

$$
N_n(t)=P_n(2t)/2^{2n-1},\qquad A_j(n)=[L^j]N_n(-1+L).
$$

**Theorem 1.** For every such $n$,

$$
D_n\mid\gcd(2^K-1,155 K n(n-1)).
$$

In particular, for any odd prime $p\notin\{3,7,31\}$ and any power $p^b\mid2^K-1$,

$$
A_3(n)\equiv(-1)^{e+1}\frac{5}{84}K n(n-1)\pmod {p^b}.
$$

Further restrictions, with $v_p$ the usual valuation, are

* $v_3(D_n)\le v_3(K)$. If $6\mid K$ and $n\bmod9\in\{2,4,5,6,8\}$, decrease this upper bound by one.
* $v_5(D_n)\le v_5(K)$ if $n\bmod5\notin\{2,4\}$.
* $v_{31}(D_n)\le v_{31}(K)$ if $n\bmod31\notin\{0,1,8,24\}$.

**Theorem 2.** The set of positive indices where the conjectured content $2^{s_2(n)-1}$ holds has lower Banach density, and hence lower natural density, strictly greater than **99.999%**. The exact rational bound computed below is approximately $0.9999903711439196$.

Explicitly, writing $H$ for this set, the lower bound is uniform over all long intervals,
$$
  \liminf_{L\to\infty}\inf_{M\ge1}
    \frac{|H\cap[M,M+L)|}{L}>\frac{99999}{100000}.
$$
This is a bound for an infinite set. The proof discards every index with $K=18$ or $K>19$, among others. A finite list of commutator words certifies the conditional joint equidistribution of as many as eight successive Taylor coefficients on the hardest classes tested. The density certificate can be checked independently of the general cubic formula.

### Reproducing the proof

In this directory run

```sh
python3 -I certificate.py
python3 -B group_check.py
python3 -B crosscheck.py
python3 -B matrix_sanity.py
```

The first command verifies Theorem 1. The second verifies Theorem 2, using NumPy for exact bounded integer matrix arithmetic. The third compares the Taylor calculations to the defining recurrence on a finite sample. The fourth checks the transitions of every matrix pair against independently generated coefficients. Theorems 1 and 2 each have their own proof below. See also [the short certificate for the density bound](Summary.md).

## 1. Formal series and certificate algebra

The recurrence in the statement gives $G(w)^2=G(w^2)-2tw$ for $G=1-\sum_{n\ge1}N_n(t)w^n$. Put $W=1-w$, $C=W^{-1}$, and $G=1+w-WU$ at $t=-1+L$. The solution at $L=0$ is $1+w$, so $U=\sum_{d\ge1}U_d L^d$. Then

$$
2U=U(w^2)+\frac{2Lw}{1-w^2}+\frac{1-w}{1+w}U^2,
\qquad A_d(n)=[w^n]WU_d.
$$

All coefficients lie in $\mathbb Z[1/2]$. For odd primes the change of variable and normalization are invertible, so each $A_d(n)$ is divisible there by $D_n$.

Write $T f=\sum f_{2i}w^i$, $S f=\sum f_{2i+1}w^i$. A pair $(x,y)$ means $x(w^2)+wy(w^2)$, with product $(xu+wyv,xv+yu)$. The pairs of $W,C,(1-w)/(1+w)$ are respectively $(1,-1),(C,C),(2C-1,-2C)$. The displayed equation gives the pair of $U_d$ recursively, starting with $(U_d/2,[d=1] C)$ and adding half the product of the ratio pair with the degree-$d$ convolution. This gives linear operators on the Laurent polynomial representation with symbols $W,U_1,U_2,\ldots$. Treating them as independent in the checks suffices, as every verified identity specializes to the actual series.

Set $V_{d,0}=T(WU_d)$, $V_{d,1}=S(WU_d)$. Reading the binary digits of $n$ from the right gives

$$
A_d(n)=[w^a] S T^{K-1}V_{d,e}.
$$

The finite polynomial identities in Sections 2 and 3 can be checked by running `python3 -I certificate.py` in this directory. The program uses only the Python standard library. The main identities are described below to make the certificates independently reproducible.

## 2. Linear and cubic terms

For $d=1,3$, the function `decomposition` constructs vectors $B_{ji}$ giving

$$
T^{K-1}V_{d,e}=\sum_{j,i}(2^j)^K K^i B_{ji}.
$$

For $d=1$ take $j=-1,0$, $i=0$. For $d=3$ take $-3\le j\le4$, $i=0$, and add $i=1$ for $j=1,2$. Solve for the vectors using the first two or ten values. Check the initial vector and the identities $TB_{ji}=2^j\sum_{l\ge i}\binom li B_{jl}$ directly. These imply the formula by induction for all $K$.

After applying $S$, the linear term yields $A_1(n)=(-1)^e(2^{-K}-1)$. For the cubic term the projected vectors have denominators dividing $109368=8\cdot9\cdot49\cdot31$ and satisfy

$$
\sum_j S B_{j0}=0,\qquad
\sum_j S B_{j1}=(-1)^{e+1}\frac5{84}
       \big(8C^3+(-10+4e)C^2+(2-2e)C\big).
$$

The coefficient of $w^a$ in the parenthesis is $(2a+1+e)(2a+e)$. Whenever $2^K\equiv1\pmod{p^b}$ and the denominators are units, this is congruent to $n(n-1)$, proving the cubic congruence.

## 3. Exceptional primes and stronger valuations

For the rows below write $K=hr$, $r\ge1$, $s=(-1)^e$. In each row $A_d(n)/r$ is $p$-integral. The table gives its residue modulo $p$. Square brackets denote indicators.

| $p$ | $h$ | $d$ | Residue |
|---|---|---|---|
| 3 | 2 | 3 | $-s$ if $3\nmid r$. Always nonzero, including when $3\mid r$. |
| 3 | 6 | 4 | $s[n\equiv2\pmod 3]$ |
| 3 | 6 | 5 | $-s[n\bmod9\in\{4,5,6\}]$ |
| 5 | 4 | 5 | $2s[n\bmod5\in\{0,1,3\}]$ |
| 7 | 3 | 2 | $6s n(n-1)$ |
| 31 | 5 | 3 | $55s n(n-1)(n-8)(n-24)$ |

Here is the finite verification and why it suffices. For $d=1,\ldots,5$, check $\prod_{j=-d}^{2d-2}(T-2^j)^{m_j}V_{d,e}=0$ for each parity. In order of increasing $j$, the multiplicities are

```
1   1 1
2   1 1 1 1 1
3   1 1 1 1 2 2 1 1
4   1 1 1 1 2 3 3 2 2 1 1
5   1 1 1 1 2 3 4 4 3 3 2 2 1 1
```

Since the constant term is a signed power of two, this supplies $T^{-1}V$ in the same dyadic lattice. Direct projection gives $S T^{-1}V=0$. Let $F(r)=S(T^h)^r T^{-1}V$, with $F(0)=0$, and $b_k=\Delta^k F(0)$ using forward differences. The sequence $b_k$ satisfies a monic recurrence of degree $M=\sum m_j\le29$ with roots $2^{jh}-1$ counted with these multiplicities. Indeed the corresponding polynomial of $T^h-I$ is divisible by the annihilator of $T$ on this vector. Each root is divisible by $p$. The coefficient at distance $i$ from the leading term is therefore divisible by $p^i$. Induction gives $v_p(b_k)\ge k-M+1$ for $k\ge M$, componentwise.

For $k\ge40$ this is greater than $v_p(k)$. For $1\le k\le39$, `differences` computes $b_k\bmod p^4$, enough since $v_p(k)\le3$. All $b_k/k$ are integral at $p$, and vanish modulo $p$ for $k>1$ except $k=3$ in the first row. Newton interpolation now gives

$$
F(r)/r=\sum_{k=1}^r \binom{r-1}{k-1} b_k/k.
$$

The first row has the additional term $\binom{r-1}2 b_3/3$, supported modulo 3 on $3\mid r$. Each surviving vector is a linear combination of $C^i$ for $1\le i\le p$, or $i\le9$ for rows 2 and 3. Coefficients are periodic with respective periods $p$ or 9, since $C^i=(1-w)^{m-i}/(1-w^m)$ in characteristic $p$ when $m$ is a power of $p$ at least $i$. Hence checking one period in `check_small_primes` proves the table.

The first row gives $v_3(D_n)\le v_3(K)$, improved by rows 2 and 3 in the indicated classes. The fifth row gives $v_7(D_n)\le v_7(K n(n-1))$ when $7\nmid n(n-1)$. Otherwise the linear term suffices since $v_7(2^K-1)=1+v_7(K)$ for $3\mid K$. This follows by the binomial theorem applied to $8^{K/3}$. Likewise for 31 when $5\mid K$. These facts, the table and the cubic congruence prove Theorem 1. If an order condition fails, the prime is already excluded by the linear term.

## 4. Conditional equidistribution by commutators

For each $K\in\{1,\ldots,17,19\}$, factor $2^K-1$. Omit the prime 3 if $6\nmid K$. This follows from Theorem 1 or directly from the previously proved R1.H1 and R1.H2. The remaining primes have the following necessary conditions for $p\mid D_n$, as the table in Section 3 and the cubic congruence imply. In the retained set of valuations, $18\nmid K$ and no remaining prime other than 3 divides $K$.

| Prime $p$ | Modulus $m$ | Possible residues $E$ for $n\bmod m$ | First extra degree $d$ |
|---|---|---|---|
| 3 | 9 | 0, 1, 3, 7 | 6 |
| 5 | 5 | 2, 4 | 6 |
| 7 | 7 | 0, 1 | 3 |
| 31 | 31 | 0, 1, 8, 24 | 4 |
| Others | $p$ | 0, 1 | 4 |

For clarity, these conditions can also be checked without any general congruences beyond the results of R1. Let $P_i^*=S T^{K-1}V_{i,e}\bmod p$, so $A_i(n)=[w^a]P_i^*$. For each row used here, `prefilter` checks that the $P_i^*$, $1\le i<d$, are combinations of $C^j$ with $1\le j\le m$. Their coefficients have period dividing $m$, as shown in Section 3. It checks all residues outside $E$ have a nonzero witness. The module `modular.py` implements Section 1 directly over the specified prime field.

We next show that on **each** residual class, the next $b$ Taylor coefficients are jointly uniform in $\mathbb F_p^b$. The following certificate depths $b$ refer to successive degrees $d,\ldots,d+b-1$. A zero means that the preliminary filter alone is used.

| $K$ | Remaining primes in order | Depths in the same order |
|---|---|---|
| 3 | 7 | 7 |
| 4 | 5 | 6 |
| 5 | 31 | 4 |
| 6 | 3, 7 | 8, 6 |
| 7 | 127 | 3 |
| 8 | 5, 17 | 6, 3 |
| 9 | 7, 73 | 5, 3 |
| 10 | 11, 31 | 3, 3 |
| 11 | 23, 89 | 3, 3 |
| 12 | 3, 5, 7, 13 | 6, 5, 4, 3 |
| 13 | 8191 | 0 |
| 14 | 43, 127 | 2, 2 |
| 15 | 7, 31, 151 | 4, 3, 0 |
| 16 | 5, 17, 257 | 4, 3, 0 |
| 17 | 131071 | 0 |
| 19 | 524287 | 0 |

For $b>0$, start with the monomials appearing in the $b$ rows $P_i^*$ for both parities, together with $C,C^2$, and also $C^1,\ldots,C^9$ when $p=3$. Take the closure under the two sections, adjoining the monomials occurring in each resulting expression. These are finite calculations. The largest closure has 524 elements. In the resulting vectors of monomials, the two operators have lower triangular matrices $A,Z$ with nonzero diagonals. The certificate checks these properties explicitly. The row for a monomial is the coefficient vector of its section in the formal monomial list. No assertion of linear independence after specializing to power series is needed.

Let $x_a$ be the column of coefficients at $w^a$ of all these series. Then $x_{2a}=Ax_a$, $x_{2a+1}=Zx_a$. Each state lies in the orbit of $x_0$ under the two invertible matrices. Conversely every point in that finite group orbit is reached by a word of nonnegative length, as inverses are positive powers. The residue of $a$ modulo $p$ can be read from $[w^a]C^2=a+1$. Modulo 9 in characteristic 3 the nine series $C^1,\ldots,C^9$ distinguish all residues, since their span contains $w^j/(1-w^9)$ for $0\le j<9$.

**Translation witnesses.** Use three group elements

$$
g_0=ZA^{-1},\qquad g_1=A^{p-1},\qquad g_2=AZA^{-1}Z^{-1}.
$$

The value of a one-digit word $i$ is $g_i$. Appending a digit $i$ to a word of value $x$ gives $g_i x g_i^{-1}x^{-1}$. For each parity and each successive row, `words` specifies a short word. For example, for $p=7$, degree $d+j$ uses digit 0 followed by $j+1$ ones. All exceptional words are also listed in [the short certificate](Summary.md).

If $g$ is the witness for row $P_{d+j}^*$, `check` verifies by exact matrix multiplication that

1. $g$ fixes the residue rows pointwise.
2. $P_{d+l}^*(g-I)=0$ for every $0\le l<j$, treating the series as row vectors.
3. $P_{d+j}^*(g-I)$ is a linear combination of $C^1,\ldots,C^m$. Its coefficient at $w^a$ is nonzero for every residue of $a$ corresponding to $n\bmod m\in E$.

Inverses of the triangular matrices are computed by powers and checked directly. All matrix products have summands with absolute value at most $p^2$ and at most $N$ terms, with $Np^2<2^{63}$ checked for every dimension $N$. Entries are reduced modulo $p$ at each product. The matrices act as permutations of the orbit. On any fibre with a fixed residual class and any fixed previous outputs, the witness translates the next output by a fixed nonzero scalar of $\mathbb F_p$. Its powers thus visit all $p$ values with equal multiplicity. Applying this successively proves joint uniformity on each fibre.

**Uniformity on intervals.** Random independent binary digits induce a finite irreducible doubly stochastic Markov chain on the orbit, with a self-loop at $x_0$ from the zero digit. It therefore converges to the uniform distribution from each starting state. Each dyadic block of length $2^j$ aligned at a multiple of $2^j$ has fixed higher digits and all possible lower digits. Thus the frequencies on such blocks converge uniformly in the chosen block as $j\to\infty$. Partitioning any long interval into such blocks at a fixed large $j$, plus at most two incomplete blocks, proves uniformity in its starting point. Passing from $a$ to $n$ in any one of the finitely many progressions keeps this uniformity. The base residue classes are themselves uniform, since $2^{K+1}$ is invertible modulo $m$.

Consequently, at most $|E|/(mp^b)$ of each valuation and parity class can have $p\mid D_n$. A union bound avoids independence assumptions across primes. The two parities combined have density $2^{-K}$ at fixed $K$. The cases $K=1,2$ are settled by R1. The exact rational lower bound is the finite sum

$$
\frac34+\sum_{K\in\{3,\ldots,17,19\}}2^{-K}
\left(1-\sum_{p\text{ retained at }K}\frac{|E|}{mp^b}\right)
>\frac{99999}{100000}.
$$

The final inequality is checked using integer fractions. A residual index need not violate the conjecture. The present method has simply left it undecided.

## Scope of verification

The symbolic and finite-state certificates above suffice for the two claims. An additional check using the defining recurrence directly through index 360 for six primes is available in `crosscheck.py`. The two digit maps of all 24 matrix pairs passed the separate direct-series comparison through index 127 in `matrix_sanity.py`.
