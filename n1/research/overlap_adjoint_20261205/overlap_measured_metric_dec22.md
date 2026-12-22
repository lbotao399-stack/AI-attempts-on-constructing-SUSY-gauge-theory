# Freezing the link costs inside the physical overlap integral

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **3999cbbf7c2e255828b6650988f9ef320b6b4492**.

## 1. The positive extension

Use [physical density §§1–3](overlap_aligned_density_dec22.md)
at **5ea58ca2e54445de0e05dd7fbf87551404759f98**. Keep its massless
adjoint half overlap $D$, chirality $\Gamma$, smooth gauge product
$w$ against probability Haar $dU$, periodic links and spatial spin,
antiperiodic time and single Majorana. Use $N=32b$, $b=3^i$,
$\beta/\log N$ in a compact positive interval and the same fixed
terminal grid. The coisometry $Q=Q_b$ has $r=12\cdot32^4$ rows,
$c_b=(1-b^{-1})/2$, $t=(bc_b)^{-1}$ and
$$
 A=D+tQ^TQ,\qquad T_b=c_b^{r/2}|\det A|^{1/2},\qquad
 Z_T=\int T_b w\,dU .
$$
Use the auxiliary floor $N^{-8}\le\mu\le1$, fixed during
differentiation. For the Hermitian matrix $\Gamma D$ put
$$
 K=\Gamma D+\mathrm i\mu,\qquad
 \mathcal R=(D^\dagger D+\mu^2)^{-1}=K^{-1}K^{-\dagger}.
$$
Here $K^{-\dagger}$ denotes the adjoint of the inverse. With
the exponential endpoint multipliers $B_e$ and actual face
margins $s_f$ of physical density (4), write
$$
 D_e=\operatorname{Tr}(B_e^2\mathcal R),\qquad
 d_e=1+\beta+D_e+\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}.
                                                                    \tag{1}
$$
The multipliers are $\exp(-c\,\mathrm{dist}(x,e))$ at site $x$,
with distance to the nearer endpoint and $c>0$ sufficiently small.
Use $s_f=\operatorname{Tr}(U_f)/2-\cos(4\arcsin(1/480))$ on
the original open support. For raw left angular velocities $z_e$
on positive links use the squared norm
$$
       \|z\|_d^2=\sum_{\substack{e\\\mathrm{positive\ links}}}d_e|z_e|^2 .
$$

Let $m=\lceil(1+\log N)^2\rceil$. At fixed $U$ take $m$
independent complex columns $g_j=K^{-1}\xi_j$ with standard
complex Gaussian $\xi_j$ of density $\pi^{-12N^4}\exp(-\|\xi_j\|^2)$.
Independently take a real normal $u_f$ of mean $\log s_f$ and
variance $1/m$ at each face. Denote their joint conditional
density in Lebesgue measures $dg\,du$ by $H$. Thus
$$
 \log H=\mathrm{const}+m\log |\det K|^2
    -\sum_{\substack{1\le j\le m\\\mathrm{columns}}}\|K g_j\|^2
    -\frac m2\sum_{\substack{f\\\mathrm{faces}}}(u_f-\log s_f)^2 .
                                                                    \tag{2}
$$
In particular $T_b w H\,dU\,dg\,du/Z_T$ has exactly the physical top
marginal in $U$, including at vacuum zeros. For fixed $g,u$ set
$$
 \widehat D_e=\frac1m\sum_{\substack{1\le j\le m\\\mathrm{columns}}}
                   \|B_e g_j\|^2,\qquad
 \widehat d_e=1+\beta+\widehat D_e+
            \sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}e^{-3u_f}.
                                                                    \tag{3}
$$
These numbers stay fixed on every gauge orbit used below.

At each $U$, simultaneously on all links, faces, columns
and scalar components, impose
$$
  \tfrac12\le\widehat D_e/D_e\le2,\qquad
  |u_f-\log s_f|\le1/4,\qquad |(Kg_j)_i|\le1+\log N.                 \tag{4}
$$
For every fixed $B>0$ their conditional failure probability
is at most $C_B N^{-B}$ uniformly in $U,\mu$. Indeed one
$\|B_e g_j\|^2/D_e$ is a convex combination of independent unit
exponentials by unitary diagonalization. Its moment generating
function is at most $(1-v)^{-1}$ for $v<1$ by convexity,
including negative $v$. Chernoff with $v=1/2,-1$ gives an
exponent $-c m$ for either tail of the average. The other
two tails have Gaussian bounds and the number of tests is
polynomial. On (4) there is a fixed $C$ with
$C^{-1}d_e\le\widehat d_e\le C d_e$ for every link.
This also holds for nested fixed relaxations, increasing $C$.

## 2. Differentiation at fixed samples

Take a real link motion $U_e(v)=\exp(v z_e)U_e$.
For every fixed $j\ge2$, on these relaxations,
$$
     \boxed{\displaystyle
        \left|\frac{d^j}{dv^j}\log H\right|_{v=0}
        \le C_j(1+\log N)^4\|z\|_d^j .}                             \tag{5}
$$
The absolute value here is of the derivative at zero.
There is no claim of a small first derivative. Smooth cutoffs
for (4), equal to one there and zero outside the relaxation,
have derivatives of order $j\ge1$ bounded by
$C_j(1+\log N)^{C_j}\|z\|_d^j$. A displacement of norm $o(1)$
in the initial metric keeps (4) in the next relaxation.

Here are details. Normalize $\|z\|_d=1$. By the sign contour
and the [endpoint estimates §§2–3](overlap_aligned_density_dec22.md),
a $j$-th derivative of $K$ is a sum over ordered chains
$e_1,\ldots,e_l$, $1\le l\le j$, with positive orders
$n_1+\cdots+n_l=j$. Each matrix between the first and last
multipliers $B_{e_1},B_{e_l}$ has norm at most
$$
 C_j\prod_{\substack{1\le i\le l\\\mathrm{chain\ positions}}}|z_{e_i}|^{n_i}
     \prod_{\substack{1\le i<l\\\mathrm{successive\ positions}}}
        e^{-c\,\mathrm{dist}(e_i,e_{i+1})}.                          \tag{6}
$$
One may decrease $c$ in the intervening bounds. For the
determinant term in (2), $\|B_e K^{-1}\|_{\rm HS}=\sqrt{D_e}$
and the adjoint bound holds in either order. Thus
$\|K^{(j)}K^{-1}\|_{\rm HS}\le C_j$ at every positive order.
For example, group the last weighted endpoint
$\sqrt{D_e}|z_e|$ after the other velocity factors have
been bounded by one, convolve by the summable exponentials
and use the bounded sum of squares of the first multipliers
to sum the outputs in Hilbert–Schmidt norm. A trace of two
or more such factors is bounded by two Hilbert–Schmidt
norms and operator norms. For a single factor in a log
derivative of order $j\ge2$, use the trace pairing of
the two endpoint factors, retaining one velocity at each
end. The two norms in the counting estimate are
$\|z\|_2$ and $\|\sqrt{D_e}z_e\|_2$, each at most one.
For $l=1$ these are two powers at the same link. This gives
the uniform bound before the factor $m$ in (2).

For the column term in (2) one has on the relaxation
$$
 \sum_{\substack{1\le i\le m\\\mathrm{columns}}}\|B_e g_i\|^2
       \le C m D_e,\qquad
 \sum_{\substack{1\le i\le m\\\mathrm{columns}}}\|B_e K g_i\|^2
       \le C m(1+\log N)^2 .
$$
The second bound uses the summable squared multiplier.
For every $j\ge1$ the first gives
$\sum_{i\ \mathrm{columns}}\|K^{(j)}g_i\|^2\le C_j m$
by the same chain and output estimate, with the column
index in the output Hilbert space. This handles two
differentiated sides. When one side is undifferentiated,
use both displayed estimates in (6) with one velocity
at each end. Cauchy–Schwarz in the columns followed by
the two counting norms just used gives $C_j m(1+\log N)$.
For the face term of (2) a derivative of order $j\ge1$
of $\log s_f$ costs at most
$C_j(\sum_{e\in\partial f\ \mathrm{links}}|z_e|/s_f)^j$.
The sum of squares of the quantities in parentheses is
bounded by (1) and bounded incidence. For orders $j\ge2$
the product rule and (4) give a total at most $C_j m$.
This proves (5), also for mixed derivatives by polarization
when the raw generators stay constant on the angular orbit.

The derivative of order $j\ge1$ of $D_e$ costs $C_j D_e$
by the inverse rule with $B_e K^{-1}$ first. Hence
$\log(\widehat D_e/D_e)$ has bounded positive derivatives.
For each scalar entry of $K g_i$ they cost at most
$C_j\sqrt m$ by the preceding square estimate. Use the
two signs of the log ratios and margin differences,
and the normalized squared moduli of the column entries.
Smooth their maxima as in [physical density §4](overlap_aligned_density_dec22.md)
with parameter $C(1+\log N)$ and fixed slack between
relaxations. Derivatives incur only powers of $1+\log N$
since the exponential weights are normalized. These
relative estimates also prove stability by integration,
using $\sqrt m/(1+\log N)\le2$ and metric comparison
[real rotations (3)](overlap_collective_metric_dec19.md)
with [cubic margins §2](overlap_collar_rotations_dec20.md).
They work until first exit from the larger bounds, precluding
that exit at sufficiently small initial length. In particular
no lower bound on any individual $s_f$ is required.

## 3. A spectral window without a trace assumption

Write $M=A^{-1}$ where $T_b>0$. For this section start
on $8\mu\|M\|\le1$, with operator norm only. In increasing
order $\sigma_{r+1}(D)\ge8\mu$ by rank interlacing.
Consequently there is a fixed family of $r+1$ disjoint
positive-width closed intervals in $[1,2]$, at least one
of which misses the spectrum of $|D|/\mu$. Fix one empty
interval $[s_0,g]$ and the rank $k\le r$ below it. Use
$$
 G=\Gamma D/\mu,\quad J=(1+G^2)^{-1/2},\quad
 P=\mathbf1_{\{|G|\le s_0\}},\quad
 \widetilde D=D(1-P)+P,\quad p_{\rm hard}=|\det\widetilde D|^{1/2},
 \qquad F=|\det(A\widetilde D^{-1})|^2 .
$$
The aperture and rank remain fixed on nested relaxed
windows after decreasing the gap. Throughout them
$$
   T_b=c_b^{r/2}p_{\rm hard} F^{1/4},\qquad F\le N^C .
$$
Initially $F\ge N^{-C_1}$. Indeed the $k+r$ smallest
singular values of $A$ are at least $8\mu$ and the
product on the other slots bounds the corresponding
product for $D$ after omitting its largest $r$ slots
and smallest $k$ slots, by rank interlacing. The
largest omitted slots are at most one. This is
[physical density (3),(8)](overlap_aligned_density_dec22.md)
with the singular-value bound in place of the
Hilbert–Schmidt bound. Only the initial set needs
$8\mu\|M\|\le1$.

For later use the smooth window cutoff also works
without any assumption on $\operatorname{Tr}J^2$.
Take a nonnegative smooth $\psi$ equal to one on a
smaller closed gap for $J^2$ and supported in the
open original gap. For $q=C(1+\log N)$ use
$$
                 q^{-1}\log\operatorname{Tr}\exp(q\psi(J^2)).
$$
It exceeds the largest eigenvalue of $\psi(J^2)$ by
between zero and $\log(12N^4)/q$. Choose $C$ large
and transition between $1/4$ and $1/2$, keeping just
the component with $k$ eigenvalues above the smaller
gap. This rank is locally constant on the support.
The derivative of positive order $j$ costs
$C_j(1+\log N)^{C_j}\|z\|_d^j$. Indeed derivatives
of $J^2$ are bounded in operator norm by the inverse
products above. Fourier inversion for $\psi$ gives
the same estimate for $\psi(J^2)$ since its transform
has all absolute power moments. In the differentiated
trace exponential, use Schatten Hölder with exponent
$1/v$ on each $\exp(v q\psi(J^2))$ of positive duration
$v$. The durations add to one. This leaves a single
undifferentiated trace, cancelled in the logarithmic
derivatives. A small initial displacement preserves the
gap on a fixed separating circle by the inverse identity
as in physical density §2.

The product $w p_{\rm hard} H$ therefore has the logarithmic
bounds of physical density (7) at orders at least two with
an additional factor $C_j(1+\log N)^4$. In its proof
the only low determinant and differentiated projection
terms have rank bounded in terms of $j,r$, and the
hard inverse estimates use the local endpoints (1).
The squared derivative sums (9)–(10) there use no global
trace bound either. The only moves in that application
are of vanishing initial length in (1). The auxiliary
samples merely freeze a choice of angular directions
in a normalized integral. Equation (5) has no uncontrolled
term proportional to the number of links or samples'
scalar components.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
