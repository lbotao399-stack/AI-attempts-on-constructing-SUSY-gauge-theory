# One exceptional set for all sharp cells and physical pair choices

[Issue 305 and input](README.md). Adjoint overlap, D01.2 and U08/U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
This strengthens [Finite (7)](finite.md). Sections 1–3 state the
[Lean result](SeaChoice.lean). Section 4 applies it analytically on
the same positive residual trajectory using the hypotheses of
[Physical §1](physical.md).

## 1. Choices on one physical line

Retain the actual ordered positions and the counting norm of Finite.
For a history at $0<m=a\rho\le1$, let $v,u$ be the two rows on one
line. At each original singular height $c$, keep either, both or
neither of the terms of [Sharp (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md),

$$
 (1-m)v E_c K_m C^{-1}u^T,\qquad v E_c C^{-1}u^T .
$$

The flags can depend on the history, the pairing, the two positions
and this height. They are common to the actual and comparison words.
Taking both gives the raw entry $v E_c D_m^{-1}C^{-1}u^T$. A separate
joint coefficient can depend on **all** the assigned heights. The
choices concern one entry per line. If two readings are to be
reported in separate cells as independent outputs, sum their bounds.
The rule never changes which nonspectral incidences the source
prescription requires.

Put $x=v E_cD_m^{-1}$ and $z=vE_c$. By Finite (4)–(5),

$$
 \begin{aligned}
 \|x\|^2&=\|z\|^2+(1-m^2)\|z K_m\|^2,\\
 \|x-z\|^2&=(1-m)^2\|zK_m\|^2
            \le (1-m^2)\|zK_m\|^2\le\|x\|^2 .
 \end{aligned}
$$

Thus $0,z,x-z,x$ all cost at most $\|x\|$. Projection on the other
end is exact. Calling the selected entry $A_c(v,u)$, we obtain by
Parseval and Cauchy–Schwarz

$$
 \begin{aligned}
 |A_c(v,u)|&\le \|v D_m^{-1} E_c\|\|u E_c\|,\\
 \sum_{\substack{c\\\mathrm{distinct\ heights}}}|A_c(v,u)|
     &\le \|vD_m^{-1}\|\|u\|\le\|v\|\|u\|/m .
 \end{aligned} \tag{1}
$$

For each fixed pair of flags the entry is skew. The unit is also
the raw entry at $m=1$ on the **original** projectors. Keep the
same flags when using skewness to estimate the second changed end.
By [SeaPhysical](SeaPhysical.lean) and [SeaFlags](SeaFlags.lean),
for $R$ bounding each of the four row norms,

$$
 \sum_{\substack{c\\\mathrm{distinct\ heights}}}
    |A_c(v,u)-A_c(v',u')|
 \le R\left(\|(v-v')D_m^{-1}\|+\|(u-u')D_m^{-1}\|\right).
 \tag{2}
$$

## 2. One contribution from each changed position

For an ordered list of $2r$ positions, $r\ge1$, take any fixed
pairing with its actual signs. In its recursion order let $x_i,y_i$
be the two versions of the $i$th signed entry. At a fixed assignment
of heights use [SeaTelescoping](SeaTelescoping.lean),

$$
 \prod_{i=1}^r x_i-\prod_{i=1}^r y_i
 =
 \sum_{\substack{1\le i\le r\\\mathrm{changed\ line}}}
    (x_i-y_i)\prod_{j<i}y_j\prod_{j>i}x_j .
 \tag{3}
$$

Sum the absolute values over independent heights. On a line
$j\ne i$ apply (1) to just the version in (3). On line $i$
use (2). In [SeaIncidence](SeaIncidence.lean), if the last position
is paired with an earlier one, the penultimate position replaces the
earlier one in the remaining list. Its cost moves to that position.
Thus summing (2) counts each original position exactly once, even
when some rows agree. At the $j$th position with rows $f_j,f'_j$
write $F_j=\|(f_j-f'_j)D_m^{-1}\|$. The sum of the pair costs in
(2) is at most $R\sum_j F_j$.

Use any finite grouping of all signed terms with common joint weights
of modulus at most $W$. As in Finite §3 take the absolute values
**after** assembly within each cell and **before** gauge integration.
For the actual draw let $V$ be the sum of those absolute errors in
probability units, so its expectation contains the original single
factor $p_m$. By [SeaEnvelope](SeaEnvelope.lean), on every admitted draw,

$$
 0\le V\le
 (2r-1)!!\,W R\left(\frac{R^2}{m}\right)^{r-1}
 \sum_{\substack{1\le j\le2r\\\mathrm{ordered\ positions}}} F_j .
 \tag{4}
$$

For the empty list the error is zero. Neither the number of distinct
heights nor the number of cell choices occurs in (4).

## 3. Integral and common exceptional history

Suppose each $F_j^2$ is integrable with
$\mathbb E_m F_j^2\le M_j^2$ for $M_j\ge0$. For $M_j>0$ integrate
$2M_j F_j\le F_j^2+M_j^2$. When $M_j=0$, $F_j=0$ almost surely.
The right side of (4) is integrable with integral bounded by

$$
 \boxed{\displaystyle
 (2r-1)!!\,W R\left(\frac{R^2}{m}\right)^{r-1}
 \sum_{\substack{1\le j\le2r\\\mathrm{ordered\ positions}}} M_j .}
 \tag{5}
$$

With the same row moment hypotheses, `sparse_rows` integrates the
variation when it is almost everywhere strongly measurable.
For a normed-space observation dominated in norm by $V$,
`measured_read` requires almost everywhere strong measurability
of that final observation. No
intermediate price, single pairing or spectral label choice must be
measurable to use that implication. No integral is assigned to an
arbitrary nonmeasurable read.

For any $\epsilon>0$ take the measurable hull of the set on which
the right side of (4) is at least $\epsilon$. Its probability is
at most (5) divided by $\epsilon$. On every admitted history outside
this set $V<\epsilon$ simultaneously for all the flags, weights and
groupings described above. The theorem `common_exception` chooses
the set before those data. It assumes the original rows and moment
bounds. A different set of rows requires its own estimate.

When all $M_j=M$, (5) removes the factor $2^{r-1}$ of Finite (7).
For one pair the coefficient of an individual changed end can be
attained. On a kernel line take a unit row $v$, compare it to zero
and choose the unit partner with $C^{-1}u^T=v^*$. The raw difference
is $1/m=\|vD_m^{-1}\|$ on that block. This is a matrix example only.

## 4. Simultaneous growing lists of the original ordinary rows

Fix the period, plateau and observing level in [Physical (1)](physical.md).
Write $u=\lceil N^\theta\rceil$, $v=\lceil\sqrt u\rceil$ and
$\rho=L^{-v}$ there. Use any polynomial number of primitive row
pairs with the same uniform hypotheses of
[Columns (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [Paths (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
These include, in particular, the full fixed output coordinate list
with $B$ compared to $T$, a fixed finite collection of prescribed
$g$ compared to zero and the unchanged rows. Apply the estimates
**after** the internal path and profile sums. Separate spin and
charge partners in this finite list. On each draw set

$$
 A_N=\sqrt a
 \sum_{\substack{j\\\mathrm{primitive\ row\ pairs}}}
       \|(f_j-f'_j)D_m^{-1}\|.
$$

By Physical (2), Cauchy–Schwarz on the true probability and
$\sqrt{x+y}\le\sqrt x+\sqrt y$ for nonnegative $x,y$,

$$
 \mathbb E_m A_N
 \le P_N\left(a+\rho^{-1/2}(L^{-u/8}+a^{2/5})\right).
 \tag{6}
$$

As there $P_N$ denotes a polynomial bound. After constructing
the primitive list, allow any linear combinations with coefficient
absolute sum at most $P_N$ per position, using the same coefficients
in both versions. A position can also be left unchanged. These
outer choices can depend on the draw, since now $R\le\sqrt a\,P_N$
and each $F_j\le P_N A_N/\sqrt a$ pointwise. This order does not put
a path-dependent spectator inside the signed argument for Paths (1).

Take fixed $\alpha>0$, $\lambda\ge0$ with $\alpha+\lambda<1/8$.
Allow every $1\le r\le\alpha\sqrt u$ and $W\le L^{\lambda u}$.
For a single polynomial $P_N\ge1$ enlarged before taking powers,
(4) bounds the error for **every** such choice by

$$
 (2r-1)!!\,2r\,L^{\lambda u} P_N^2
       (P_N^2/\rho)^{r-1} A_N .                                   \tag{7}
$$

Use the largest allowed $r$ in this nondecreasing expression.
For any $0<\delta<1/8-\alpha-\lambda$ its expectation is at most
$L^{-\delta u}$ after delay. Indeed $(2r-1)!!\le(2r)^r$,
$(r-1/2)v\le \alpha u+\alpha\sqrt u$ and
$\sqrt u\,\log(1+N)/u\to0$. Also $a=a_s L^{s-N}$ and
$u/N\to0$, so $a^{2/5}$ and $a$ are each at most $L^{-u/8}$
eventually. The base-$L$ logarithm of the bound obtained from
(6)–(7) is therefore at most

$$
 - (1/8-\alpha-\lambda)u+C\sqrt u\log(1+N)
 \le -\delta u .
$$

Consequently, outside one measurable set of probability at most
$L^{-\delta u/2}$, all those errors are strictly less than
$L^{-\delta u/2}$ on admitted histories. Take the measurable
hull as in §3. This uses one common list of primitive rows and
does not sum over a continuum of choices. For a finite signed
assembly of contact patterns, use the bound on the **sum** of
the absolute multiplier budgets in place of $W$ and the same
largest allowed $r$.

This growing-order statement concerns the comparison error. The
bound on $W$ must still hold. The cited fixed-order operator
expansions do not themselves supply such a growing-order bound
for arbitrary composite lists. Grouped high values, the low
limit and the order of limits retain the scope of Physical §3.
No actual full-space kinetic gap or exactly massless sharp
comparison is claimed.
