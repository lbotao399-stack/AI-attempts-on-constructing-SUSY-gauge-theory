# The cost of one more separated pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/401ff31e12cc2f579e0b2ba52b2d1dea205c90a4).
[Projected moment criterion](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-arbitrary-sharp-composite-residual-projected-moment-criterion-dec29.md)
from [PR 1502](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1502).
The new results below are conditional on the indicated spatial
inequalities. No grade change.

## 1. Setting and spatial test

Use all the hypotheses and conventions of
[Selection §1](../mass_gap_d01_growing_rank_spatial_tests_20261229/selection.md) and
[Hierarchy §1](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md).
We work on the original massless $SU(2)$ adjoint Majorana
half-overlap. Keep the fitted gauge collar and Wilson weight,
positive orientation and exponent, all four antiperiodic spin
seams, periodic links, angle zero and trivial imposed center.
Use the common trajectory, coupling and zero-energy selections,
preceding schedule and strengthened terminal plateau, including
the [November paper](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 118–120 assumptions, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.
The cutoff limit here is at one selected period $d=3^i$ and
one fixed observation level $s$, with $J,L$ fixed. Retain
the prescribed order of choices and later period limit. Write
$$
 q=a/\beta_N,\quad
 [Y]=\mathcal Z^{-1}\int Y\,d\mu,\quad
 u=\lceil N^\theta\rceil,\qquad 0<\theta<1.
$$
The integration includes the full gauge and auxiliary history
before the vacuum. $P_N$ denotes polynomial costs in
$1+x_N\asymp 1+N$. We also allow $C_*=P_N Y_N^C$ with
$Y_N\ge1$ and $\log Y_N=o(u)$, for fixed powers. These
classes are closed under fixed products. The same $\mathcal Z$
is used once throughout, even on singular fields.

Use the original centered scalar word $W$ in
[Edges §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
All its arguments are displayed. $I$ is empty or one complex
row $f$ of the actual discrepancy $F=B-T$, with its original
normalization. Call the chirality of this row plus, swapping
the names of the signs if necessary. With no mark one can
choose either orientation. Every ordinary argument has an
extra factor $\sqrt q$. Thus the positive mixed form on
ordinary arguments is the matrix
$$
 Z=qX=L_+\,\operatorname{diag}\left(q\sqrt{1-c^2}/c\right)L_-^T.
$$
The paired block unitaries and signs are included in the
columns, which are orthonormal on each side. Zero singular
blocks may be suppressed. The transposes are literal. For
example the minus column read by a plus row $x^\dagger$ is
$Z^T\bar x$. At zero height the entire kernel top is
compulsory. No inverse is put on that top.

Fix a maximum $m_0$ on the ordinary argument count. On a
measurable event $\mathcal A$ take thresholds
$$
 0<t<b,\quad t\le \tfrac12,\quad t\le C a,\quad
 G=q/t\le C_*,\quad H=q/b,\quad D=q/(2t).
$$
Write $E_\pm$ for the two parts of the physical target
$[0,t)$ and $P_\pm$ for those of $[0,b)$, always using
whole heights. Take $b\le1$. Endpoints at $t$ can instead
be included in the target provided the same change is made
in its complement. Let $0<h\le 1/64$, $0<\nu\le1$, with
$h^{-1},\nu^{-1}\le C_*$. Require the following two tests.

1. Every unit vector of $E_+$ and every unit vector of
   $P_-$ has counting norm at least $\nu$ outside **each**
   union of at most $3m_0+6$ periodic physical balls of
   radius $64h$. This is a subspace condition, including
   any kernel, with the norm on all site, spin and color
   coordinates of that sign.
2. Take $b/t\ge128\,\nu^{-4}$, or equivalently
   $64H\le\nu^4D$.

There is no restriction on the number or distribution of
heights between $t$ and $b$. The second test concerns the
chosen windows. It makes the spatial condition on the minus
side stronger. In particular one cannot enlarge $b$ while
silently keeping the same escape constant. For a fixed
physical threshold $t=a c_0$, both windows can have fixed
physical width if the indicated inequalities hold at those
widths. The test permits a polynomially shrinking $h$.
Only the two specified spaces enter. For changing slots of
either sign, check the corresponding orientations.

Let $R$ be the common **complex** dimension of the positive
target on one side and $k$ the complex kernel dimension on
the plus side. When the total kernel dimension exceeds
$m_0+1$, all scalar words at the orders under consideration
vanish. Hereafter omit those draws, so $k\le m_0+1$.
This reduction also applies to the doubled words used for
complete moments, with $m_0$ chosen as in [Sharp §1](sharp.md).

## 2. What a separated pair buys

Define $\Psi_{p,r}(I)$ as the Hilbert norm of
$W(I;\cdot)$ on $p$ ordinary plus and $r$ ordinary minus
complex coordinate arguments, **restricted** to site tuples
with all mutual distances at least $h$. Include every
ordered coordinate with the given signs. The restriction
does not involve $I$. Use the same exterior order throughout,
up to the known signs. Put $m=p+r$. By
[Hierarchy §5](../mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md) and
[Endpoint (1)](../mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md), on each draw
$$
 \Psi_{p,r}(I)\le h^{-m}\Phi_m^0(I),\qquad
 [\Phi_m^0(\varnothing)]\le C_m,\qquad
 [\Phi_m^0(f)]\le P_N L^{-u/8}.                                     \tag{1}
$$
Indeed each clipped distance on the restricted coordinates
is at least $h$. Select the empty output from that estimate.
For varying thresholds or spatial constants one may use
uniform lower bounds on $h,\nu$ and uniform upper bounds on
the stated costs in taking the bracket.

Let $n=\lfloor d/(8h)\rfloor$ and $J_0=n^4$. For $m+2\le m_0$
and
$$
                 \nu^2R\ \ge\ 32 J_0(2m_0+2)                         \tag{2}
$$
we prove the pointwise inequality
$$
 \boxed{\quad
    \frac{\nu^4 D\sqrt R}{32}\,\Psi_{p,r}(I)
                       \le\Psi_{p+1,r+1}(I).\quad}                 \tag{3}
$$
In particular the factor $\sqrt R$ produced by a
Hilbert–Schmidt high block can be paid at the next order
for large $R$. Below (2), $\sqrt R$ itself costs only
$C_{d,m_0}h^{-2}\nu^{-1}$. This covers $R=0$.

## 3. Domain of the new row

Fix one old separated tuple of individual coordinates and
write its scalar value as $w$. Delete balls of radius $2h$
around its sites, writing $\Omega$ for the remaining sites.
Partition the torus into half-open boxes of side $\ell=d/n$,
$8h\le\ell\le16h$. Use the concentric half-side interiors
with a consistent half-open convention. Use all sixteen
translations by $0$ or $\ell/2$ in the four axes. Each
point belongs to the interiors of exactly one translated
grid. Their boundaries stay at distance $\ell/4$ from the
outer box boundaries.

For orthonormal columns $l_i$ of the positive target plus
space, the sum of squared norms on $\Omega$ is at least
$\nu^2R$. Pick the translation retaining at least
$\nu^2R/16$ of this trace on the allowed interiors.
For each box $C$ take the plus space $U_C$ supported on
its interior intersected with $\Omega$ and impose
$$
           x^\dagger K_+=0,\qquad x^\dagger Z e_j=0
                  \quad(j\text{ an old minus coordinate}).
$$
Here $K_+$ is a matrix of plus kernel columns and $e_j$ is
the standard coordinate column. These are complex orthogonality
constraints. They cost at most $k+r$ dimensions per box.
Because $\sum l_i l_i^\dagger$ is an orthogonal projection,
each lost unit direction costs at most one in the trace.
With $U=\bigoplus_C U_C$,
$$
 W_0=\sum_{i=1}^R\|\Pi_U l_i\|^2
       \ge \nu^2 R/16-J_0(k+r)\ge \nu^2 R/32 .                      \tag{4}
$$
$U_C$ here is a testing space for a **new** pair.
The smaller spaces used for estimating old tensors in
[Sampling](sampling.md) will be different.

## 4. A far block at high rank

For a matrix $A$ let $|A|_R$ be the square root of the sum
of squares of its first $R$ singular values, padding by
zero as necessary. Equivalently this is the supremum of
$\|A V\|_{\rm HS}$ for contractions $V$ with $R$ columns.
In a singular basis the diagonal weights of $VV^\dagger$
are at most one and their sum at most $R$. Taking the first
singular vectors gives equality. It follows also that
$|A^\dagger|_R=|A|_R$, this quantity is subadditive and
$|A|_R\le\sqrt R\,\|A\|_{\rm op}$.

Let $Z_0$ be the restriction of $Z$ to $P_+,P_-$ and
$Z_H=Z-Z_0$. In the conjugate domain $\bar U$ put
$$
       A=\mathbf1_\Omega Z_0^T|_{\bar U},\qquad
       J=\mathbf1_\Omega Z_H^T|_{\bar U},\qquad K=|A|_R .
$$
Before the output restriction, testing the adjoint on the
$R$ positive target minus columns gives squared mass
$\sum_i(q\sqrt{1-c_i^2}/c_i)^2\|\Pi_U l_i\|^2\ge D^2W_0$,
by the transpose convention. Every image before restriction
belongs to $P_-$. Restriction therefore loses at most the
factor $\nu$ from below on any trial frame, giving
$$
             K\ge\nu D\sqrt{W_0}\ge\nu^2D\sqrt R/8 .                \tag{5}
$$

Keep only the matching outer boxes to form
$A_{\rm near}=\sum_C\mathbf1_C A\Pi_{\bar U_C}$.
For any contraction $V$ with $R$ columns set
$V_C=\Pi_{\bar U_C}V$. On each image column of $A V_C$,
the part outside $C$ has at least $\nu$ times the restricted
norm. Indeed apply the spatial test before restriction to the
old balls together with one ball containing $C$, whose
diameter is at most $32h$. Thus
$$
 \|A_{\rm near} V\|_{\rm HS}^2
  \le(1-\nu^2)\sum_C\|A V_C\|_{\rm HS}^2
  \le(1-\nu^2)K^2.                                                  \tag{6}
$$
For the last step average $\|A\sum_C\epsilon_C V_C\|_{\rm HS}^2$
over independent signs. The mixed terms vanish and each
signed domain matrix is still a contraction. Equivalently
use the deterministic sign choice of [Blocks.lean](Blocks.lean).
There is **no box count** in (6).

The matching part of $J$ has operator norm at most $H$ by
orthogonality on both sides, as does $J$ itself. Write
$\mathcal F=(A+J)-(A+J)_{\rm near}$. The triangle inequality,
(5), (6) and the window ratio yield
$$
 \begin{aligned}
 \|\mathcal F\|_{\rm HS}
   &\ge |\mathcal F|_R\\
   &\ge (1-\sqrt{1-\nu^2})K-2H\sqrt R\\
   &\ge (\nu^4 D/16-2H)\sqrt R\ \ge\ \nu^4D\sqrt R/32 .              \tag{7}
 \end{aligned}
$$
Only the broad minus space required escape in this step.
The high operator never had to have small full Hilbert norm.

## 5. Use the original word

Choose orthonormal columns $x$ in each $U_C$. Add the
ordinary row $\sqrt q\,x^\dagger$, and an ordinary minus
coordinate $\sqrt q\,e_y^T$ in $\Omega$ outside $C$.
The new plus row cannot take a kernel position, pair with
an old minus, or pair with the mark of its own sign.
Expanding the centered word at that row gives exactly
$$
                  \pm w\,x^\dagger Z e_y .
$$
This identity also holds for $w=0$. Each such pair is
separated from all old coordinates, and from each other by
at least $\ell/4\ge2h$. Bessel on the new plus argument in
the disjoint interiors shows that the sum of squares over
the allowed new physical coordinates is at least
$|w|^2\|\mathcal F\|_{\rm HS}^2$. Then sum over the old
ordered tuple, keeping the two new positions distinguished.
This proves (3) with no factorial or vacuum denominator.
The choice of grid and annihilating columns can depend on
the old tuple. Only the original measurable sums survive.
