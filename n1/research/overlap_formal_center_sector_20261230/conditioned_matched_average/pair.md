# A first-moment bound at every support size

Use [exchange](exchange.md) (S1)–(S5), in particular the actual
single-sector posterior given a prefix, without observing that
sector's other links. The estimate below is conditional on **any**
good prefix history of [local](local.md) (B1) for each field.
The reserve is all $d'=d-m+l$ unused labels. Write $U_0$ for
the uniform measure on $q^l$ readings. Under the pure conditional
reference the $d'$ labels are independent uniform. Its tilted
density $w$ on the labels of one sector satisfies
$$
       E w=1,\qquad E w^2\le e^{C D},\qquad D=V s_* .
$$
Here $E$ without a subscript uses the pure uniform labels. This
follows from (B1) by contraction, including the hard determinant
and the fixed event.

Draw $S$ uniformly among ordered $l$-subsets of the reserve.
Here $S$ denotes just the suffix. Write $p^l$ for the tilted
density on these labels against $U_0$, depending on $S$. Let
$p_{=k}^l$ be its projection onto Walsh characters nonconstant
on exactly $k$ distinct labels. If $l s_*=o(1)$, then for
$1\le r\le l$
$$
 \sum_{k=r}^l E_S\|p_{=k}^l\|_{L^1(U_0)}
               \le (C\sqrt{l s_*})^r .                            \tag{J1}
$$
The constant is independent of $r$ and $q$. In particular the
contribution from pairs costs $O(l s_*)$ here. This is an
averaged absolute estimate, requiring no cancellation between
different designs. It does not bound the density uniformly in
its readings.

## 1. A test on the uniform product space

Fix $k\ge1$. Use any real $|\varphi_S|\le1$ on the selected
readings, allowed to depend arbitrarily on the design and known
posterior. Let $\varphi_{S,A}$ be its component on exactly
the label set $A$, zero unless $A\subseteq S$. These components
use the orthogonal product decomposition into constants and
one-coordinate mean-zero spaces. Define
$$
 a_k=\binom lk/\binom{d'}k,\quad
 h_A=E_S\varphi_{S,A},\quad
 F=\sum_{|A|=k}h_A,\quad W=\sum_{|A|=k}h_A^2 .
$$
For every set $I$ of $i\le k$ labels and every choice of their
values, there is a pointwise partial square-sum bound
$$
 \sum_{A\supseteq I,\ |A|=k}
          E_{A\setminus I} h_A^2
         \le a_k(4l/d')^i.                                       \tag{J2}
$$
Here $E_J$ averages just the indicated labels. Indeed
$h_A^2\le a_k E_S\varphi_{S,A}^2$ by the inclusion
probability and Cauchy, where $E_S$ on design-dependent
expressions averages the design. For a fixed design containing
$I$, apply $\prod_{j\in I}(1-E_{\{j\}})$ to $\varphi_S$, then
fix the values on $I$. The supremum is at most $2^i$. In the
remaining variables, the components on the distinct supports
$A\setminus I$ are precisely $\varphi_{S,A}$ evaluated at
these fixed values. Their squared norms thus sum to at most
$4^i$. The probability of containing $I$ is at most
$(l/d')^i$. This proves (J2), including $I=\varnothing$.

Take an even integer $p\in[D, D+2]$, eventually $p\ge2$.
In expanding $E W^u$ for $1\le u\le p/2$, fix the first
$u-1$ supports and condition on their union $B$ of size
at most $k(u-1)$. For the last sum separate $I=A\cap B$,
then bound by (J2), dropping the restriction of no further
intersection **after** integrating the remaining variables of
each term. This gives
$$
 E[W\mid\text{labels on }B]
       \le a_k\sum_{i=0}^k\binom{|B|}{i}(4l/d')^i
       \le a_k e^{4k p l/d'} .
$$
Nonnegativity permits iteration, so
$\|W\|_{p/2}\le a_k e^{4k p l/d'}$.

## 2. From squares to the signed sum

Each $h_A$ is centered in each of its own variables. We use
$$
          \|F\|_p\le (C\sqrt p)^k \|W\|_{p/2}^{1/2}.               \tag{J3}
$$
Randomly and independently color each label with one of $k$
colors. Retain only sets using every color. Each survives with
probability $k!/k^k\ge e^{-k}$. It suffices by averaging and
the triangle inequality to prove the bound on each colored sum,
absorbing $e^k$.

In a fixed color, condition on all other colors. The sum groups
by this color's labels into independent centered summands.
Replace each summand by its difference with a conditionally
independent copy, increasing the $L^p$ norm by Jensen. Multiply
these symmetric differences by independent fair signs and
use the triangle inequality to split off the copies. This
bounds the original norm by twice that with one independent
sign per label of this color, multiplying every incident
term. Repeat for every color. Condition now on the labels.
The resulting sum has one sign from each color in every term.
For one color the $L^p$ norm of a linear sign sum is at most
$C\sqrt p$ times the Euclidean coefficient norm by the
subgaussian bound $\cosh x\le e^{x^2/2}$ and tail integration.
Iterate in the colors, using
$\|(\sum_i f_i^2)^{1/2}\|_p\le(\sum_i\|f_i\|_p^2)^{1/2}$
at every step. This leaves the square sum of the surviving
$h_A$, bounded by $W$. This proves (J3).

Finally
$$
 E_S U_0[\varphi_S p_{=k}^l]=E[w F].
$$
This follows by self-adjointness of the projection and then
averaging over the design. By interpolation
$\|w\|_{p/(p-1)}\le\|w\|_2^{2/p}=O(1)$.
Apply Hölder and (J3), using $a_k\le(l/d')^k$ and
$p l/d'=O(l s_*)$. This gives a bound
$(C\sqrt{l s_*})^k$. Choose $\varphi_S$ as the sign of
$p_{=k}^l$ on each design and sum a geometric series.
This proves (J1).

## 3. Weighting by the other sector

For $l\le m_*$ we can preserve the full other density in this
argument. Use the suffix densities $p_X^l,p_Y^l$ of (S4)
with both prefixes good. Then
$$
 \sum_{k=r}^l E_S U_0[p_X^l\,|p_{Y,=k}^l|]
       \le (C\sqrt{l s_*})^r .                                    \tag{J4}
$$
In particular the weighted cost of all support sizes greater
than $k$ in the proof of (S6) gives
$$
 E_m\|E_m[U(X)\mid S_{\rm full},Z]-(QU+v_k)\|_{\rm AC}
           \le C l\log N\,(C'\sqrt{l s_*})^{k+1}                  \tag{J5}
$$
for $1\le k< l\le m_*$, with zero error if $k=l$.
Here $S_{\rm full}$ includes the prefix. For growing $k$
one can discard bad histories directly by the $2R$ posterior
error bound on (S6), costing $O(R e^{-cV s_*})$, absorbed
even at $k=l-1$. The proof of (S7) handles signed projections.
In particular $l=m_*,k=1$ costs
$O(\beta^{2a-1/2}(1+\log\beta)^{33})$. For $a<1/4$ the
single-link error vanishes even when $2a+b\ge1/2$.
At $a=1/4$ use two-link tables. With $k=2$ the cost is
$O(\beta^{5a/2-5/4}(1+\log\beta)^{99/2})=o(1)$ for all
allowed $a,b$.

To prove (J4) replace the test $\varphi_S$ in §1 by
$p_X^l\varphi_S$, still with $|\varphi_S|\le1$, and use $w$
from $Y$. The one change in (J2) is
$$
 \sum_{A\supseteq I,\ |A|=k} E_{A\setminus I}h_A^2
       \le 2a_k(4l q^2/d')^i .
$$
Indeed with $I\subset S$ the pointwise bound on the new test is
$q^i p_X^{S\setminus I}$ by marginalization and positivity.
The same bound applies with any of the $I$ variables averaged
out. Applying their centering operators and fixing their values
therefore costs at most $2^i q^i p_X^{S\setminus I}$.
As in (J2) sum squares by orthogonality over the remaining
variables. Conditional on $I\subset S$, the other labels are
a uniform subset of $d'-i$ labels. The original posterior
marginal on those $d'-i$ labels still has the same second
moment bound by contraction, since **no** values of $I$ are
conditioned on in $p_X^{S\setminus I}$. Thus (P1)'s support
argument gives mean square $\le(1+C\alpha)^{l-i}\le2$ for that
factor. This proves the new partial square bound.

Accordingly the recursion yields
$\|W\|_{p/2}\le 2a_k e^{4k p l q^2/d'}$.
Since $l s_* q^2=o(1)$ by $a+2b<1$, this costs only a
constant to the power $k$ in the previous calculation.
Apply (J3) and dualize as before to prove (J4). No product
structure between the two sectors after matching is required.
