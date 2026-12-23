# Mean-square localization in the original massless overlap law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap D02 at C14, D01 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December UTC.
Use the [original law](overlap_valence_target_dec23.md) and
[lines (1)–(2)](overlap_valence_lines_dec23.md), including
$d=\beta^{-1/16}\ell^{20}$ and the indicated masses.

## 1. Individual blocks, including equal sites

Take a matrix $T$ as in lines §1. Write $B=Q_b T Q_b^T$ for
its compression on a prescribed width-$b$ grid. Let $k$ be a
ternary divisor of $b$ with $u=b/k\ge\beta^{3/2}$.
Each cell $X$ has $M=k^4$ children $Y$ of width $u$.
At the **same** fine links use
$$
   H=Q_u T Q_u^T,\qquad
   H_X=\frac1{3M}
    \sum_{\substack{Y\subset X\\\mathrm{children}}}
                    \operatorname{tr}_{\rm color}H_{YY}.
$$
The partial trace keeps the four spin components.
For any two cells $X,Z$ of the parent grid,
$$
 \boxed{\displaystyle
 \mathbb E_0\|B_{XZ}-\mathbf1_{X=Z}(H_X\otimes1_{\rm color})\|_{\rm HS}^2
                         \le C\left(k^{-4}+k^{19/2}d\right).}         \tag{1}
$$
In particular if $b\ge\beta^2$, use the largest power of three
$k\le d^{-2/27}$. It divides $b$ eventually and $u\ge\beta^{3/2}$.
The square root of (1) is then at most
$$
                  C d^{4/27}
                    = C\beta^{-1/108}\ell^{80/27}.                  \tag{2}
$$
All constants are independent of the number of cells. This
bounds the absolute error even against arbitrary bounded
functions of the **full** fine links. It is not a statement
that the equal-cell spin matrix is zero.

To prove (1), assume $k^{19/2}d<1$, since otherwise the
contraction bounds suffice. Exact composition gives
$$
           B_{XZ}=\frac1M
           \sum_{\substack{Y\subset X,\ Y'\subset Z\\\mathrm{children}}}
                       g_Y H_{YY'} g_{Y'}^T ,
$$
where $g_Y$ is the original color transport to the parent
root with its spin seam signs. Each path is monotone and has
at most $4(k-1)$ positive width-$u$ edges in the lift.
Expand a squared matrix entry of the difference in (1).
Every term contains at most four paths on at most $16k$
different edges and two entries of $H$ or its conjugate.
Expand the intermediate color indices, keeping the finite
spin dimensions. The absolute scalar coefficient sum apart
from these entries and bounded rotations is at most
$C(M+1)^2$. In each term use lines (2) on this particular
list of edges. The error over all terms is at most
$C M^2 k^{3/2} d$. This use of lines (2) needs no factorization
of the two entries inside the massless integral.

Reassemble the sum with one common independent Haar array of
width-$u$ links in the upper paths, leaving all entries $H$
at the original links. The separate marginal integrations
agree with this array term by term. By the [Haar forest
calculation §4](overlap_cell_covariances_dec12.md),
blob **2c920e6a003d6610950c14e98af1182521cee77f**, all nonroot
rotations are independent Haar adjoint matrices on this
array. One root per parent has identity transport. Signs on
a parent crossing the thermal seam can be taken to the
edge of the parent by conjugating the child rows first.
The diagonal color trace is unchanged. Equivalently each
nonroot rotation can carry a fixed sign in the following
second moment.

For diagonal children the nonroot mean is the partial trace
divided by three, times color identity. Before division by
$M$, independence bounds the variance sum by $C M$ and the
one missing root average costs $C$. For the off-diagonal
terms, any nonroot index occurring exactly once kills the
moment. In the square with neither endpoint a root the two
unordered pairs must therefore agree. Terms with one root
can pair only with another term having the same nonroot
and a root. There are at most two roots available. Terms
with both endpoints roots are bounded in number. Thus the
off-diagonal second moment before division by $M^2$ is at most
$$
 C\left(1+
 \sum_{\substack{Y\subset X,\ Y'\subset Z\\\mathrm{children}}}
                         \|H_{YY'}\|_{\rm HS}^2\right)
                       \le C(1+12M)
$$
by coisometry and $\|T\|\le1$. This proves (1) and the
choice in (2) balances $k^{-4}$ with $k^{19/2}d$.

## 2. Arbitrarily extended deterministic rows

Let $\Delta$ be the difference of the full matrix $B$ and
the site-diagonal comparison in (1). If the matrices $T$
transform covariantly under fine gauge rotations, then
for any deterministic unit-or-smaller rows $f,h$ on the full
parent grid,
$$
               \boxed{\displaystyle
          \mathbb E_0 |f\Delta h^T|^2\le C d^{8/27}.}                \tag{3}
$$
Here and below use the choice of (2). Indeed $B_{XZ}$ transforms
with the two root rotations even when the number of roots
grows. The color trace in $H_X$ is gauge invariant.
Averaging the square over independent root rotations kills
every term with a singleton root. In the product of two
diagonal entries use Cauchy–Schwarz in probability and
$\sum_X\|f_X\|\|h_X\|\le1$ on the site list. For two
off-diagonal entries the unordered root pairs must agree.
Their coefficient sum is bounded by
$$
    \sum_{\substack{X,Z\\\mathrm{parent\ sites}}}
      \left(\|f_X\|^2\|h_Z\|^2+
            \|f_X\|\|h_Z\|\|f_Z\|\|h_X\|\right)\le2 .
$$
A diagonal and an off-diagonal entry cannot contribute
together. Use (1) on each block. This proves (3), keeping
both complex orders. The second moment is taken before
a spectator is added. The resulting absolute first moment
bound permits any bounded spectator after the contraction.
For a bounded number of sites, (1) alone allows gauge-dependent
coefficients on those sites.

## 3. A different estimate below the long-line range

Write $\kappa=1/100000$. For a deterministic unit row $f$
on any prescribed grid, now including $b=1$,
$$
 \boxed{\displaystyle
       \mathbb E_0\| f Q_b R_m\|^2
          \le C_{\delta}\left(b^4\ell^2\beta^{-3-\kappa}
                                                +N^{-\delta}\right).} \tag{4}
$$
The same bound holds with $R_m^\dagger$ and for
$1-D D_m^{-1}$ after changing the constant. Take the projection
$P$ of $|D|$ through $N^{-\delta/2}$. The [exponential count (3)](overlap_scale_sources_dec22.md),
blob **c54c5084872eaafc2c6c740c82cc9ef74b60fae9**, at zero mass
gives $\mathbb E_0\operatorname{Tr}P\le C_\delta V\ell^2
\beta^{-3-\kappa}$. Normality and $|D_m|\ge|D|$ give
$R_m R_m^\dagger\le P+N^{-\delta}$. The expectation of
$Q_b P Q_b^T$ is block diagonal by independent gauge rotations
at the roots. Each diagonal block has trace at most the expected
trace of $P$ in the corresponding fine cell, by coisometry
and cell support. Translation invariance makes the latter
$b^4/V$ times the expected full trace. The identity
$1-D D_m^{-1}=(R_m-m)/(1-m)$ gives the last assertion.

Thus for $b\le\beta^{3/4}$ the root mean square in (4)
tends to zero, including at equal sites. At $b$ of order
$N$ this proof loses four powers of the width. Conversely
(1) at large width controls the off-diagonal part but retains
a random spin matrix on the diagonal. Neither proof drops
that contribution at physical resolution.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
