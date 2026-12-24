# High moments of one column lifted from the entire tower

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2, C17 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the target](overlap_connected_target_dec24.md) at
**88f366fba927e1efaf89e323b692966e2442fe48**.
In [the coherent column](overlap_joint_roots_dec24.md),
blob **02da315a26f728eb4f15e10f4606a220dd4fd56d**,
take the actual nested partitions, one lower corner per cell.
Each $f_{n,X}$ has site norms at most one and the deterministic
weights have sum of squares at most one. At level $r$ set
$$
 v_{3^r}=\sum_{\substack{X\\\mathrm{roots\ at\ level}\ r}}
                  w_{3^r,X}v_{3^r,X},\qquad
 b_r^2=\sum_{\substack{X\\\mathrm{roots\ at\ level}\ r}}
                  |w_{3^r,X}|^2 .
$$
For $v$ the sum over the levels, with the original counting norm,
at all $0\le m\le1$ and all even thermal tori of the target,
$$
 \boxed{\displaystyle
 \big\|\|v\|\big\|_{L^p(\mathbb P_m)}
        \le C\sqrt{1+\log p},\qquad 2\le p<\infty .}                 \tag{1}
$$
Only the gauge symmetry and the geometry enter. The bound holds
already on every single gauge orbit with its Haar probability.

## 1. A level separation

Hold the field fixed. Average over an independent Haar rotation at
each site. Remove the common fine transformation from the vector
norm. As in coherent column §1, every row now depends only on its
root rotation, acting on the datum at that root. This is true for
a path crossing another root or the thermal seam. A single adjoint
rotation has mean zero.

At levels $r$ and $s=r+l$ with $l>0$, disjointness within each
level gives $\|v_{3^r}\|\le b_r$ and $\|v_{3^s}\|\le b_s$.
If the fine root $X$ is in the coarser cell of root $Y(X)$,
the whole fine cell lies in it. Its inner product contribution
has modulus at most
$$
      3^{4r}3^{-2r-2s}|w_{3^r,X}w_{3^s,Y(X)}|
                  =9^{-l}|w_{3^r,X}w_{3^s,Y(X)}|.
$$
For $X=Y(X)$ the sum of these upper bounds is at most
$9^{-l} b_r b_s$ by Cauchy–Schwarz. Condition now on **all**
level-$s$ root rotations. For $X\ne Y(X)$ the contributions
are independent centered random variables by nesting. The sum
of their squared bounds is at most $9^{-2l} b_r^2 b_s^2$.
For either real component the conditional exponential moment at
real $t$ is bounded by
$\exp(t^2 9^{-2l} b_r^2 b_s^2/2)$ by the bounded centered
variable inequality. Optimizing the two tail tests and
integrating the resulting Gaussian bound gives
$$
 \left\|\langle v_{3^r},v_{3^{r+l}}\rangle\right\|_{L^p}
             \le b_r b_{r+l}\min(1,C\sqrt p\,9^{-l}).              \tag{2}
$$
The estimate also covers $b_r b_{r+l}=0$.

## 2. Summation and a test of the logarithm

For each $l$ the sum of $b_r b_{r+l}$ over available levels
is at most one. By (2),
$$
 \big\|\|v\|^2\big\|_{L^p}
 \le 1+2\sum_{\substack{l\ge1\\\mathrm{level\ differences}}}
                 \min(1,C\sqrt p\,9^{-l})\le C'(1+\log p).
$$
Split at $\lceil\log_9(1+C\sqrt p)\rceil$ and use the geometric
tail. Gauge invariance gives (1), with the same proof after any
fixed unitary spin action or conjugation.

A deterministic bound independent of depth would be false.
On the free field choose one side-$3^J$ cell, a unit real spin
and color vector and that same datum at every descendant site.
Use $w_{3^r,X}=3^{2(r-J)}/\sqrt{J+1}$ for every descendant
at $0\le r\le J$, zero elsewhere. The level budgets are
$1/(J+1)$ each. In a lift avoiding the seam every component
column is constant there after transport and the resulting
norm is $\sqrt{J+1}$. On the gauge orbit, if all $3^{4J}$
site rotations in this cell move the color vector by at most
$1/2$, projection on the original vector after removal of the
common fine rotation gives norm at least $\sqrt{J+1}/2$.
This has probability at least $c^{3^{4J}}$ for fixed $c>0$.
Taking $p=3^{4J}$ gives an orbit lower bound
$c\sqrt{J+1}/2$. This tests the order in (1) for a uniform
orbit estimate. It is not a lower estimate on the thermal
probability of a free neighborhood.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
