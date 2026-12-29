# Arbitrarily many sharp windows at the original measured radii

[Issue 305 and inputs](README.md). Adjoint overlap, D01.2 and C14.2.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. This extension of [Heights](../PositiveRadius/heights.md)
uses the same [PositiveRadius tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c1a25f45a8171aa6b684b414a522be67e27e27d5/n1/research/overlap_adjoint_20261205/PositiveRadius)
`a14f7f480799c02ed0c1d32782157f4a97e6991d`.
The statement below is analytic and conditional on those inputs.

## 1. Which lines may be resolved

Use [Law (1)–(3)](../PositiveRadius/law.md) on the common
undisplaced positive sea, with its original measured birth $t$.
Its $y=x_n$ lies between fixed positive multiples of $1+N$
on each plateau. Use $m=a\rho$, and all $12V_t$ output slots.
Use the ordinary measured rows of [Ordinary](../PositiveRadius/ordinary.md)
with their actual path and profile sums. The question is whether
one can sum an **unbounded** number of resolved slots without the
smaller radii of Heights §4, cases 2 and 3.

On a list of $b$ ordinary arguments in the centered ket, mark
any nonempty subset. Up to

$$
 \left\lfloor\frac{\log(1/a)}{6000\log(y/\rho)}\right\rfloor
 \tag{1}
$$

of the marked positions may use any height. Call these positions
unrestricted. On the other marked positions allow arbitrarily
many assignments with the following support. Resolve the Weyl
components first. Whenever an ordinary pair touches a marked
position and touches no unrestricted one, require one of the
following conditions on its common original singular height $c$.

| Chiralities on that pair | Allowed $c/a$ |
|---|---|
| Opposite | $c/a\le \rho^2/\log y$ or $c/a\ge\log y$ |
| Equal | $c/a\ge\sqrt{\rho\log y}$ |

There is no support restriction on a pair incident to an output
slot. Only ordinary arguments are marked. The remaining unmarked
subword is kept uncut. Equivalently, expand on the first marked
position still present, remove it and its partner, and stop when
no marked positions remain. The support may depend on this partial
matching, including which end is an output. Both marks on one
edge must have equal heights by [Finite (3)](finite.md). Distinct
edges have independent labels and can repeat any height. Allow
arbitrary measurable joint masks of modulus at most one on the exposed
data and the history. In particular a mask cannot inspect a pairing
inside the remaining uncut Pfaffian.

There is a second useful choice. If each restricted marked row
has counting norm at most $C\sqrt a$, the unmarked ordinary
partner may still cost $C\sqrt{a y}$. In this case replace
$\log y$ in both rows of the table by $(\log y)/\sqrt y$.
The upper interval for opposite chiralities then starts at
a **shrinking** physical threshold. The assertion for bounded
rows only requires this bound on the indicated rows.

In both cases, at the **original** fixed total radii of Heights §4,
the sum of the absolute marked contributions including all choices
of positions, exposed matchings, assignments and output monomials
is at most $C_R a^{\varepsilon/4}$ after the period and class delay.
Here $R$ bounds the prescribed radii and $\varepsilon=10^{-9}$
is the exponent in Ordinary (1). The sum uses the full gauge and
auxiliary history, with absolute values before averaging. It
controls the difference that discards just the indicated marked
terms. There is no claim of discarding the rest of the spectrum.

## 2. A height factor on every exposed ordinary pair

Use the unscaled centered entry
$A_c^m(f,h)=f E_c K_m C^{-1} h^T$ of
[Source (3)–(4)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
By [Physical (5)](physical.md) and the zero opposite unit,

$$
 |A_c^m(f,h)|\le
 \frac{c}{d_c^2}\|f E_c\|\|h E_c\|,\qquad
 d_c^2=c^2+m^2(1-c^2)
 \tag{2}
$$

on opposite chiralities, since here $0<m<1$. Between equal
chiralities $K_m^*=\Gamma K_m\Gamma$ gives the same entry as
$K_m$ after projection at both ends. More explicitly, multiply the
second line of [Finite (4)](finite.md) by the inverse on both sides
and restrict to $E_c$. Since $(1-D)(1-D)^* E_c=(1-c^2)E_c$,

$$
 E_c (K_m + K_m^*)/2=m(1-c^2) E_c/d_c^2.
$$

Thus

$$
 |A_c^m(f,h)|\le
 \frac{m(1-c^2)}{d_c^2}\|f E_c\|\|h E_c\| .
 \tag{3}
$$

Write $x=c/a$ in this calculation. After multiplication by $a$
the first price is bounded by $x/\rho^2$ everywhere and by
$1/x$ at $x>0$, using respectively $d_c\ge m$ and $d_c\ge c$.
The second is bounded by $\rho/x^2$ at $x>0$.
Thus the table bounds either scaled price by $1/\log y$.
The bounded-row variant gives $\sqrt y/\log y$.
The sums over projected norms cost $\|f\|\|h\|$ by Parseval.
Using [AP Raw (3)](../overlap_ap_raw_dec25.md), each such pair
therefore has **summed** absolute price at most

$$
                        C_d\,\frac{y}{\log y}.
 \tag{4}
$$

Either orientation works, including a marked position paired
to an unmarked one. On a pair with an unrestricted mark use
$C_d y/\rho$ instead. Pairs with an output endpoint will be
paid separately. The inequalities apply on each history.
Joint restrictions can be dropped after the positive
majorization with the single-pair supports.

## 3. Counting the exposed pairs

Fix an output monomial with $q\le12V_t$ occupied slots.
Let $j$ pairs join two ordinary slots, $h$ join an ordinary
and an output slot, counting only the exposed pairs.
There remain $i=b-2j-h$ ordinary and $q-h$ output slots.
Here $j+h\ge1$. For fixed choices of the marking types, the
number of partial matchings is at most

$$
 \binom b{2j}\frac{(2j)!}{2^j j!}
 \binom{b-2j}{h}\binom qh h!
       =\frac{b!}{i!\,2^j j!}\binom qh.
 \tag{5}
$$

Indeed the next marked position is forced by the remaining list.
Thus its expansion has at most one order for a specified collection
of exposed edges. The count on the left includes collections not
permitted by the marking. One can sum over all marking types
at cost $3^b$ and spin choices at cost $2^b$.
The $j!$ in (5) will sum the growing price (4).

All output monomials, the sum over $h$ in (5), the incidences
to outputs, and any remaining output rows estimated pointwise
can be bounded by factors whose logarithms divided by
$\log(1/a)$ tend to zero. Indeed $q\le C_d\sqrt{\log y}$,
and a single ordinary or output row divided by $\sqrt m$
costs, respectively, $C_d\sqrt{y/\rho}$ or
$\rho^{-1/2}\exp(C S_y(1+\log y))$, with
$S_y=\exp((\log\log y)^2)$. The logarithmic cost including
$e^{C'V_t}$ is at most

$$
 C_{d,C'}\sqrt{\log y}\,
       \big(1+\log(y/\rho)+S_y(1+\log y)\big).
 \tag{6}
$$

Use Law (2) and $0<\theta<1$ for the stated limit. This
payment is made once per list irrespective of $b$.

## 4. Two complementary estimates at the stopping position

Let $k$ be the actual number of unrestricted positions, bounded
by (1). At most $k$ exposed ordinary pairs can require the
larger price. In the following estimates keep
$(C_d y/\log y)^j$ outside and enlarge it by
$(y/\rho)^k$. We use $y/\log y\ge1$.

**If $i\le k$**, distinguish the first exposed edge. Use
[Heights (3)–(4)](../PositiveRadius/heights.md) at its marked
measured endpoint, dropping even the table restriction there.
Its integrated absolute price is at most $C_d a^{1/2000}$
times the other row's bound after division by $\sqrt m$.
Use the pointwise prices above on all other exposed edges.
For the remaining uncut Pfaffian use [Ordinary §4](../PositiveRadius/ordinary.md)
on that single monomial. The exterior power of $mK_m C^{-1}$
has norm at most one. Consequently the Pfaffian costs at most
the product of the remaining row norms divided by $\sqrt m$
per row. The common vacuum $p_m$ occurs exactly once, in the
distinguished expectation. Beyond (4), (5), (6) and fixed
constants per ordinary slot, the cost is bounded by

$$
 a^{1/2000}(y/\rho)^{k+i/2+1}
 \le a^{1/2000-1/4000}(y/\rho)
 =a^{1/4000}(y/\rho) .
 \tag{7}
$$

This includes $i=k=0$, when the first exposed edge still exists.
A possible factor $\sqrt{y/\rho}$ on its other ordinary end
is covered by the final power in (7).

**If $i>k$**, keep the true remaining coefficient with its one
$p_m$. The remaining monomial is bounded by the norm of the
unfiltered ket on those $i$ measured rows. Integrate it by
Ordinary (1), using only pointwise bounds on the exposed factors.
By Law (2), $y/\rho\le a^{-\varepsilon/4}$ after delay. Hence
the extra cost is at most

$$
 (y/\rho)^k [C a^\varepsilon(1+i)^{9/10}]^i
 \le a^{3\varepsilon i/4}[C(1+i)^{9/10}]^i .
 \tag{8}
$$

In (7) and (8) the prices multiply on the same history. No two
integrated gains are multiplied.

## 5. The original radii

For total input radius at most $R$, summing all choices of $b$
labels costs at most $R^b/b!$. Cancel $b!$ in (5).
Absorb the $h$ radius powers by $(1+R)^q$ in (6).
The two remaining sums, extending to every nonnegative $j,i$,
are bounded by

$$
 \begin{aligned}
 \sum_{\substack{j\ge0\\\mathrm{exposed\ ordinary\ pair\ counts}}}
        \frac{(C_{d,R}\,y/\log y)^j}{j!}
 &= \exp(C_{d,R}\,y/\log y),\\
 \sum_{\substack{i\ge0\\\mathrm{remaining\ ordinary\ counts}}}
        \frac{C_{d,R}^i(1+i)^{9i/10}}{i!}
 &<\infty .
 \end{aligned} \tag{9}
$$

The second series converges by the ratio test. The logarithm of
the first divided by $\log(1/a)$ tends to zero. Both branches
(7) and (8) permit a common factor $a^{3\varepsilon/4}$ before
the payments (6), (9) and the last factor $y/\rho$ of (7).
Use at most $a^{-\varepsilon/4}$ for their combined remaining
cost after delay. This proves a centered bound
$C_R a^{\varepsilon/2}$, uniformly in the two marking counts.

Apply [Heights §4](../PositiveRadius/heights.md) to the unchanged
raw contact and operator factors. Their log costs including the
fixed auxiliary budgets are bounded by a constant times
$1+\sqrt y+(1+\log y)^{3/2}S_y$, with the dependence on the
fixed period and radii as there. Use the remaining
$a^{-\varepsilon/4}$ for these costs and choose the common
finite-stage onsets as in Law. Take the ordered pullback first.
Make the assignments on microscopic ordinary arguments after
that pullback. Do not project an equation, its subtraction,
shared noise or the fine unit contact. This proves the stated
bound also for the allowed continuation and test observations.
The argument neither commutes a projection through a blocking
step nor gives an unrestricted number of arbitrary middle heights.
