# Absolute variation in all singular values of the actual Wilson source

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01, D02 and D04.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the masses and fields](wilson_clover_target_dec23.md)
and [mixed (1)–(2)](wilson_clover_mixed_dec23.md) through
**981efeb82ea2c67b2cc5bc729a489aaa49123b2e**.
This calculation uses arbitrarily sharp disjoint singular
bands all the way to zero. No inverse of the Wilson operator
on a zero mode is meant.

## 1. A finite signed measure for one ordinary coefficient

Write $D=D_W(m)$. The actual antisymmetric matrix is
$CD$ with unitary spin charge $C$. In its skew normal
form take a unitary $Q$ with
$$
 CD=Q\left(\bigoplus_{j\ {\rm pairs}}s_j J\right)Q^T,\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
                    0\le s_1\le\cdots\le s_{6N^4}.
$$
Use [the skew form in transport §3](../transport_bounds_20261216/wilson/README.md).
The columns of $\overline Q$ are right singular vectors
of $D$ since $(CD)^\dagger CD=D^\dagger D$.
For $2k$ selected ordinary tags let $V$ have rows $v_i^T$,
before multiplication by $\sqrt a$. For a subset $I$ of
$k$ pairs let $\overline Q_I$ contain their columns in
paired order. In **source** order the coefficient of
the ordinary factor is the sum of
$$
 \boxed{\displaystyle
   \frac{\det Q}{\operatorname{Pf}(C)}\,a^k
       \left(\prod_{\substack{j\notin I\\{\rm pairs}}}s_j\right)
                      \det(V\overline Q_I).}                        \tag{1}
$$
Indeed the vacuum has factor
$(-1)^{6N^4}=1$ in $\operatorname{Pf}(-CD)$. On nonzero
slots the ordinary source exponent has skew matrix
$-aVD^{-1}C^{-1}V^T$, so each inverse pair contributes
$+J/s_j$ in the displayed basis. Expand the exterior
power in disjoint pairs. Alternatively replace every
zero $s_j$ by a common positive number in this same basis
and take it back to zero in the **undivided** polynomial.
Terms at a zero of the vacuum can survive precisely by
including every zero pair, subject to the remaining
determinant. Field order introduces its separate permutation
sign. The original corrected polynomial with equations
is this ordinary factor multiplied by
$\exp(-\xi^T M\zeta)$ with equation and ordinary tags
$\xi,\zeta$ respectively, by the equation identity at
the original matrix. The identity is polynomial and also
holds at singular fields.

For each term of (1) record the unordered list of the
$k$ selected singular values, retaining multiplicities.
Group equal lists. This defines an atomic complex measure
for each ordered coefficient. Its grouped masses do not
depend on the chosen basis. In an equal positive singular
space the skew two-form is fixed by the matrix restricted
to that space, so its exterior powers are fixed. On a
zero space the entire space must occur and a unitary
basis change cancels between the two determinants.
Equivalently use the spectral projections at each distinct
positive value and the full top exterior power at zero.
Measurability follows on each multiplicity stratum also
by projecting successive coordinate vectors and orthonormalizing,
choosing the partner by the skew form at positive singular
values. Passage to any partition into bands pushes this
measure forward and cannot increase total variation.
The empty ordinary factor is concentrated at the empty list.

## 2. A summable estimate

For the signed mass interval take $b=m+h_0-d\ge0$ and
$d=g^{13/6}$ of [signed (1)–(5)](wilson_subdivision_signed_dec23.md).
The original $J_{2k}$ there, tested on the first $2k$
paired dual vectors of $\overline Q$ with unit norms,
has modulus exactly
$\prod_{j>k,\ {\rm pairs}}s_j$ by (1) with unit
site factors. This also holds with deficient rank, with
both sides zero if there are too many zero pairs.
Accordingly with $C_2$ of signed (3),
$$
 \frac1{Z_1}\int\sup_{0\le k\le6N^4}
   (d/C_2)^k\prod_{\substack{j>k\\{\rm pairs}}}s_j\,
                    d\mu_{\rm g}\le A_N                             \tag{2}
$$
after increasing $C_2$ if needed. Use $\tau=0$ and the
counting norm in that estimate. On $G^c$ the right side
can be replaced by $C\delta_N$ by its **same pointwise
majorant** in §3 and (5) there. On $G$ the bound follows
pointwise with right side $p$ before integration by
$s_1\ge d/4$ and $C_2\ge4$.

Let $B_v$ bound the counting norms of the $v_i$ on a field.
One has
$$
  \sum_{\substack{|I|=k\\\text{pair subsets}}}
                       |\det(V\overline Q_I)|
      \le \frac{k^k}{k!} B_v^{2k}\le e^k B_v^{2k},\qquad k>0 .     \tag{3}
$$
In fact replace $V\overline Q$ by any matrix of $2k$
rows with norms at most $B_v$, grouped into column pairs.
Let $b_j$ be half the sum of the squared norms of the
two columns in pair $j$. By Hadamard on the **columns**
and the arithmetic-geometric mean inequality, each
determinant is bounded by $\prod_{j\in I,\ {\rm pairs}}b_j$.
Summing gives at most
$(\sum_{j\ {\rm pairs}}b_j)^k/k!$ by nonnegativity.
The sum in parentheses is half the squared Frobenius
norm, hence at most $kB_v^2$. Use $k!\ge(k/e)^k$.
For the original matrix unitarity preserves the row norms.
The empty determinant is one. In particular the bound
still works with arbitrary nonnegative weights absorbed
into the columns if one uses the resulting row norms.

Use total variation of the coefficient measures, multiplied
by the product of the occurring nonnegative tag radii of
total sum at most $R$, and sum over label subsets. Call
this norm $\|\cdot\|_{r,\mathrm{var}}$. Write $Z$ for
the undivided corrected polynomial, its measures marked
as above. For the entire part with more ordinary than
equation tags,
$$
 \boxed{\displaystyle
 \frac1{Z_1}\int\|Z-p\,e^{-\xi^T M\zeta}\|_{r,\mathrm{var}}
                    \,d\mu_{\rm g}
                  \le C_R\,a/d .}                                  \tag{4}
$$
Indeed the sum of products of $2k$ ordinary radii is
at most $R^{2k}/(2k)!$. Equations (1)–(3) give the
pointwise majorant in (2) times
$\cosh(R B_v\sqrt{e C_2 a/d})-1$ for all nonempty lists.
This is at most $C_R (a/d) B_v^2 \exp(C_R B_v\sqrt{a/d})$.
The mixed exponential costs at most $\exp(C R B_v)$:
its order $l$ determinant of inner products is bounded
by $B_v^{2l}$ by the two exterior norms, and the two
subset sums supply $(l!)^{-2}$. Sum using
$\sum_{l\ge0}z^{2l}/(l!)^2\le e^{2z}$ for $z\ge0$.

On the event of mixed §1 one can take $B_v=C$. On
the rest take $B_v=C\sqrt\beta$. On $G$ use the
passing-field majorant and the exponentially small
probability in mixed (2) for failure there. On $G^c$
use (2) here with its exceptional bound. In each error
the factor $\beta\exp(C_R\sqrt\beta)$ is absorbed.
This proves (4). The pointwise bounds before integration
also allow the supremum over profiles and finite lists
in (4), using separability at each finite tag count.

In particular the absolute coefficient mass from **any**
shrinking physical window, for example terms containing
$s_j/a\le\beta^{-1/40}$, is bounded by (4). Even a choice
of bounded weights depending jointly on all selected
singular values and all links is allowed. This argument
uses neither normality of $D$ nor cancellation between
small and large singular values. The positive minimum
singular value on the passing event belongs to the stated
mass interval. It need not persist at the Wilson Ward root.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
