# Summable errors at arbitrarily many thermal joins

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c74f7919453ea491c2e0432fc31a4f865dfb2f6d**.

Use the original [thermal law and interval tests (1)–(6)](overlap_scale_intervals_dec22.md)
at **03989f23d6795f49a72a2a3810ff9e00021f84d1**. In (5) take
$q$ a power of two. Thus $k=\lfloor N/q\rfloor\ge24d$ and
$m=e^{-t}$. On a homogeneous tree take one common leaf length
$a=k$ or $k+1$ and one exact integer level $l\ge1$. Include all
the tests there. Use zero mass for every joined response $W$ and
keep the cut function $g$ of [the end calculation (3)–(5)](overlap_doubling_ends_dec22.md)
at its original comparison mass $m$. The common split at a
joining end ensures admissibility there for every contributing
pair. At the two exterior mirrors of a reflected double the
crossing plaquettes are identities. Retain finite slice costs.

Write
$$
 H=A\ell^2/\beta,\qquad H_0=A\beta^{-1-1/3000},\qquad
 H_1=A\beta^{-1-\kappa},\quad\kappa=1/100000 .
$$
Join two equal children of $n$ leaves each at one common end
using $J$ of [single join (2)](overlap_doubling_join_dec22.md).
Here $n$ denotes the number of leaves, not the number of slices.
Keep the pair precisely on the following event $\mathcal E_n$:
$$
 \log J\ \ge\
 \begin{cases}
       -C_2 l H,& n<\beta^9,\\
       -l A n^{7/8},& n\ge\beta^9 .
 \end{cases}                                                        \tag{1}
$$
Use fixed sufficiently large $C_2$. The final closure of two
equal halves uses both common splits and **no** restriction.
Write $K$ for $J$ or the final two-interval ratio of single
join (1), $g_{\rm tot}$ for the sum at the one or two new cuts,
and $\mathcal E_n$ for the whole space at closure.

For any probability on such children having passed their own
internal tests, at the indicated fixed common splits, take two
independent samples $X,Y$ with that law. Then
$$
 \boxed{\begin{aligned}
  K e^{-g_{\rm tot}}&\le e^{C l B_n},\qquad
  \mathbb E[\mathbf1_{\mathcal E_n}K e^{-g_{\rm tot}}]\ge e^{-C l B_n},\\
  B_n&=\begin{cases}
         H_1\ell,&n<\beta^9,\\
         A n^{7/8},&n\ge\beta^9 ,
       \end{cases}\qquad
  \sum_{\substack{n\ge1\\\mathrm{powers\ of\ two}}}\frac{B_n}{n}
                                      \le C H_1\ell .
 \end{aligned}}                                                      \tag{2}
$$
Neither the independent draws nor the test (1) are imposed on
the original mass-$m$ thermal integral.

## 1. The first levels

When $n<\beta^9$ all previous nodes satisfy the first restriction.
Use [tree §§1–2](overlap_doubling_tree_dec22.md) with maximum
depth $r=\lceil9\log_2\beta\rceil$. Its inverse threshold is
$h/[8(r+1)]$ with $h=c\tau d$ from the interval tests. This tends
to infinity, $k/h\to\infty$, and the total rank cost beyond the
initial split is at most
$$
                 C l A\ell^4/(\beta\tau d)=o(l A\tau^3).
$$
Indeed $d\tau^4=\lceil\beta^{3/4}\rceil\ell^{33}\beta^{-3/2}$.
The proof keeps the same exceptional output for a row and the
same exceptional input for a column. Its trace error is therefore
at most $C l A\tau^3=o(l H_0)$, and the multiplier comparison
uses only the exterior leaves. The weighted trace in tree §3
is at most $C n l A\le C l A\beta^9$. These are the precise
end hypotheses for the [lower integral (1)](overlap_doubling_integral_dec22.md).
It proves both inequalities of (2) at these levels, with its
fixed $C_2$ and $H_0\le H_1\ell$.

## 2. The frequency estimate at any height

Consider any node $Y$ made from $n$ leaves with (1) at its
internal nodes. For a power of two $b\ge2$, split its individual
leaves at depth $b$ as in tree §3. Denote the resulting pieces
by $I$. The determinant cost in tree (3) is bounded by
$$
 C\sum_{I\ {\rm pieces}}\|W_I\|_1+
             \log\frac{\prod_{I\ {\rm pieces}}|\det b_I|}{|\det b_Y|}
                       \le C n l A(1+\log b)^2 .                    \tag{3}
$$
Indeed the leaf terms already have this bound. Each internal
join adds $-2\log J$. There are $n/(2u)$ nodes with child size
$u$ at that level, so the first case of (1) costs at most
$C n l H$ in all. The second costs at most
$$
 n l A\sum_{\substack{u\ge\beta^9\\\mathrm{powers\ of\ two}}}
                       u^{-1/8}\le C n l A\beta^{-9/8}.
$$
This argument uses only the restrictions on the children already
constructed and has no unknown induction constant.

For $P_j$ the projection on absolute half-integer frequencies
through $j$, tree §3 with (3) now gives
$$
       \|(1-P_{\lceil C_4 b^4\rceil}) W_Y\|_1
                  \le C n l A(1+\log b)^2/b .                       \tag{4}
$$
To specify the uniformity, the joining multiplier in that proof
uses a difference of two doubled stencils of norm at most 14
on all the pieces together. The end injection is isometric,
and the columns at distance at least $b-1$ have joint norm
$C e^{-c b}$ in the comparison of outside rows. Each short
piece uses [frequency trim (4)–(5)](overlap_frequency_trim_dec20.md)
at $b\le N$, with rank cost $C A/b$ per piece. For $b>N$ the
leaf test $S_X\le l a(1+\log N)$ gives the rank cost at most
$C A a(a+S_X)/b^4\le C l A/b$ as in tree §3. The inverse with
log budget (3) costs at most $C n l A(1+\log b)^2/b$ in rank
at retained norm $e^{\epsilon b}$ for fixed small $\epsilon>0$.
All other trace estimates sum over at most $3n$ pieces. The bound
$q\le\beta^3$ in the previous tree was used after (4) for the
final weight and in its low-level induction. Neither use is
needed for (4).

Take now the smaller Fourier weight
$\Lambda'(v)=(1+|v|)^{1/16}$. We claim
$$
       \boxed{\displaystyle
       \|\Lambda' W_Y\|_1\le
                 C l A n^{17/20}(1+\log n)^2 .}                    \tag{5}
$$
Take the least dyadic $b_0\ge\max(2,n^{1/5})$. Below its
cutoff the rank is at most $C A b_0^4$ and the norm of $W_Y$
is at most one. The weight costs $C b_0^{1/4}$. Each shell
from $b$ to $2b$, $b\ge b_0$, costs at most
$C n l A b^{-3/4}(1+\log b)^2$ by (4). Summing gives (5)
since $b_0^{17/4}\le C n^{17/20}$ and
$n b_0^{-3/4}\le n^{17/20}$. The estimate holds also in the
reversed coordinates by applying the same argument to the
reversed tree, with its inherited reversed tests. In particular
the adjoint weight on the other side is allowed, either by the
reversal formula of the end calculation or by normality of $W_Y$.

## 3. Independent integration at the upper levels

Use the matrices $R,Z$ of single join (2) or their two full
averages in the final closure. Thus $K=|\det(R Z^{-1})|^{1/2}$.
The additions in $R-Z=U_X+U_Y$ are separate, one per child.
For a single end these are the upper-right and lower-left
differences with the stated sign, adjoint and factor $1/\sqrt2$.
For closure they are the two $\Delta$'s. On the appropriate
direct sum let the weight be the same $\Lambda'$ on each copy.
By (5) and $\Delta_X=-2\mathrm i E_+ W_X Q_{\rm H}$,
$$
   \|\Lambda' U_X\|_1+\|\Lambda' U_Y\|_1
      \le C l A n^{17/20}(1+\log n)^2=:D_n,\qquad
      \operatorname{Tr}(\Lambda')^{-32}\le C A .                    \tag{6}
$$
The end projections and fixed rotations preserve absolute
frequency. The trace count is the convergent series with
exponent two, including the $O(A)$ spatial and spin slots.
The background inverse $Z^{-1}$ has a common bound. At a repeated
sample $R^{-1}$ also has a common bound by the diagonal
calculation of single join §2 or unitarity at closure. Hence
$$
    |\det(RZ^{-1})|\le e^{C D_n},\qquad
             |\det(R_{XX} Z_{XX}^{-1})|\ge e^{-C D_n}.              \tag{7}
$$
The second estimate uses the trace bound on
$(Z_{XX}-R_{XX})R_{XX}^{-1}$ in the inverse determinant.

To apply [frequency minors (1)](overlap_frequency_minors_dec20.md)
at two samples, partition by the multiplication symbols of
[crossing (2)–(4)](overlap_crossing_weight_dec20.md). Use the
whole symbol of the child even when only one end is needed.
Its angular Fourier entries are bounded by
$C e^{-c(|j|+\operatorname{dist}(x,y))}$ uniformly in its time
length by the Wilson gap. This gives at most $e^{C A}$ classes
with sample coordinates of moduli at most $r_i\le1/2$ and
$\sum_{i\ {\rm coordinates}}\sqrt{r_i}\le C A$. In fact use
the exponentially decreasing radii in crossing §1 about any
representative, choosing their constant small enough that
the two changes in $Z$ on the complex unit polydiscs are
together less than half the reciprocal reference inverse norm.
For a starred entry take the conjugate of its sample coordinate
as the real-sample value of a new complex variable, or include
both lists. This doubles at most the count. Exponential
summability gives operator-norm convergence under finite
restriction. Neumann inversion at the repeated representative
gives the required bounded holomorphic inverse on both lists,
also for a one-end compression. No continuation of the physical
response $U_X$ in its own variables is required.

Thus the two-sample determinant
$\det[1+(U_X+U_Y) Z^{-1}]$ satisfies all hypotheses there with
$p=32$ and budget $C(D_n+A)$. The final paragraph of that proof
applies to the full diagonal bound (7) by increasing Fourier
projections. Keeping only pairs in one common class costs at
most $e^{C A}$ in the lower comparison since the sum of squared
class probabilities is at least $e^{-C A}$. Consequently
$\mathbb E K\ge e^{-C D_n}$. This does not require invertibility
at distinct pairs.

At either new cut $|g|\le C l H$ by the inherited individual end
tests. For $n\ge\beta^9$ we have
$$
   \frac{D_n+lH}{l A n^{7/8}}\le
                 C (1+\log n)^2 n^{-1/40}=o(1)
$$
uniformly. The rejected integral of $K e^{-g_{\rm tot}}$ in
the one-end case is at most $\exp(-l A n^{7/8}+C l H)$.
This proves the two high-level estimates of (2). The sum in
(2) follows from the geometric bound after (3) and
$A\beta^{-9/8}=o(H_1\ell)$. In particular no bound proportional
to the full number of leaves is charged at every height.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
