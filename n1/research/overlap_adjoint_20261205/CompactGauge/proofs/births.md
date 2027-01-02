# Elementary tags on the same measured history

## Noise in the left-source polynomial

Use the [physical ternary chain](block.md) on the
interacting summands, distinct from the auxiliary
history ending at $t$. At $h=3^k\le n/32$ take
$v_h=(ah)^2 Q_h^T f_h$ with deterministic counting data.
Use the following sums of tags and budgets,

$$
\begin{array}{c|c}
 (ah)^{3/2}\sqrt h\, f_h^T Q_h D\lambda
     &\sum_{\substack{h\\\mathrm{widths}}}(ah)^4\|f_h\|^2\le1\\
 (ah)^{5/2} f_h^T\chi_h
     &\sum_{\substack{h\\\mathrm{widths}}}(ah)^4\|f_h\|^2\le1,\
      \sum_{\substack{h\\\mathrm{widths}}}(ah)^5\|f_h\|^2\le1 .
\end{array}
$$

Use the last budget on noisy rows only. The measured
ordinary mean is $\sqrt a\,v_h^T\lambda$. Include the
within-cell profiles of [the summed estimate](rows.md)
on these centered paths without new noise. For either
kind of tag one can instead take the columns $v$ with
entries $a^2$ times the local columns of [the moment
calculation](moments.md), the rays or fixed positive
width grid transports with bounded deterministic spin
and color data on compact boxes. Include the two direct
digit orders of [the measured means](means.md) and
the following two additional paths. Use the common grid
of physical widths $3^j/32$. For a site offset
$(x_1,x_2,x_3,x_4)$ take the four straight runs in
order $1234$ or the six in order $231414$ of lengths

$$
 x_2,\quad x_3,\quad (x_1-P)_+,\quad (x_4-P)_+,\quad
 \min(x_1,P),\quad \min(x_4,P),\qquad
 P=\lceil\beta_{\rm bare}^{14}\rceil .
$$

On identified sheets use one common $P$. Use the
actual signed spin transport in every column. There
is no spin sign on a fundamental gauge product.
For sums of the families charge the sum of their
budgets as norms, taking the square roots of squared
budgets. On the center use [the coherent norm](free.md).

Write $\xi,\eta,\zeta$ for the ordered left sources on
equation, ordinary and auxiliary rows respectively.
Let $F$ have equation rows $a^{-1/2}v_p^T$, $V$ have
ordinary rows $v_q^T$ and $B=B_t$ be the auxiliary
column product. Keep the subtraction
$-\xi^T FDC^{-1}F^T\xi/2$ of [the equation test](spectral.md).
For the sum of the width components of each noisy row put

$$
\begin{aligned}
 M_{pq}&=v_p^T C^{-1}v_q,\qquad
 u_{q,l}=\sqrt{a3^{l-1}}
 \sum_{\substack{k\ge l\\\mathrm{noisy\ widths}}}v_{q,3^k},\\
 N_{pq}&=\sum_{\substack{l\ge1\\\mathrm{births}}}
                 u_{p,l}^T C^{-1}u_{q,l},\qquad
 Z_c=\exp(\xi^T M\eta+\eta^T N\eta/2).
\end{aligned}
$$

Here $N$ in the source form is the noise matrix.
Pull the birth at $l$ back to fine coordinates by
$Q_{3^l}^T$. The isometry in the charge pairing and
composition $Q'Q_h=Q_{3h}$ give $u_{q,l}$ by the
factor $1/3$ in the one-step covariance and all
later dilations. At widths $h,h'$ the multiplier is

$$
 a\sum_{\substack{1\le l\le\min(k,k')\\\mathrm{common\ births}}}
          3^{l-1}=a(\min(h,h')-1)/2 .
$$

The minus in ordered noise covariance is canceled by
the exchange of two odd letters in the left sources.
There is no equation birth. Completing the square
at positive mass with $D_m$ also in the subtraction,
then using polynomial continuation on the undivided
functional, gives the mixed term even at rank loss.

By [the centered ket identity](frame.md), keeping
$T=\Phi(\Psi_\Pi;B^T\zeta)$, the reading with all
contacts touching the output removed is

$$
 \mathcal Y_t=Z_c e^{a\eta^T VC^{-1}V^T\eta/2}
       \Phi(\Psi_\Pi;\sqrt a\,V^T\eta+B^T\zeta).
$$

To restore raw rows multiply by the appropriate terms of

$$
 \exp\!\left(\xi^T FC^{-1}B^T\zeta+
       \sqrt a\,\eta^T VC^{-1}B^T\zeta+
          \zeta^T BC^{-1}B^T\zeta/2\right).
$$

This is an identity of polynomials before integration
over links. In particular the whole saturated coefficient
is included even when $T$ has zero empty component.

## Orbit norms

At fixed fine and auxiliary data rotate the connected
colors independently at all fine sites, acting also on
the transmitted roots. After removing the output and fine
actions, a path column uses just its root rotation. A
local row loses its rotation. For the descending columns,

$$
 \big\|\|v_p\|\big\|_{L^q(\mathrm{rot})}\le C\sqrt q\quad(q\ge2),
 \qquad \sum_{\substack{l\ge1\\\mathrm{births}}}\|u_{p,l}\|^2
                    \le(\sqrt3-1)^{-2}.
$$

Indeed at one root the absolute cross product of widths
$h,h'$ costs their two weights times
$(\min(h,h')/\max(h,h'))^2$ by the intersection volume.
This geometric matrix has row sum $1+2/(9-1)=5/4$.
Consequently the independent centered root contributions
have squared supremum bounds summing to at most $5/4$.
The expected norm is bounded by its second moment to
power $1/2$. Each rotation changes the norm by at most
twice its root bound. Successive conditioning gives
a centered exponential moment at most $\exp(C z^2)$
at real $z$, since a bounded difference of range length
$b$ has tilted variance at most $b^2/4$. Integrating
twice and using the Gaussian tail proves the first
estimate. For births apply the triangle inequality to
translates of $((a3^k)^{5/2}\|f_{3^k}\|)_k$ with
multipliers $3^{-(k-l+1)/2}$, giving the second
pointwise. No edge independence is involved.

Let $T_m$ denote a coefficient before the two exponential
factors, on $m$ ordinary rows. With $d$ the whole
interacting color dimension on the base, its output norm
satisfies

$$
 \big\|\|T_m\|\big\|_{L^2(\mathrm{rot})}
     \le C_d^m \big\|\|T_m\|\big\|_{L^1(\mathrm{rot})}.
$$

After removing the unitary action it has total degree
at most $m$ in the adjoint entries. At one site take
the degree-$j$ polynomial space orthogonal to lower
degrees. Its kernel has constant diagonal by translation
and dimension at most $\binom{j+d^2-1}{d^2-1}$.
Choose $0<\rho<1$ so the sum of these upper bounds
times $\rho^{2j}$ over $j\ge1$ is at most $1/16$.
Multiplying each such space by $\rho^j$ sends a
mean-zero scalar $f$ to $u$ with
$\|u\|_\infty\le\|f\|_2/4$. For constant $c$,

$$
 \|c+u\|_4^4\le |c|^4+
 \tfrac6{16}|c|^2\|f\|_2^2+
 \tfrac4{64}|c|\|f\|_2^3+\tfrac1{256}\|f\|_2^4
 \le (|c|^2+\|f\|_2^2)^2 .
$$

This contraction from two to four tensorizes by
Minkowski, moving the inner two-norm past the outer
four-norm. Its inverse through total degree $m$
costs $\rho^{-m}$ in two-norm. Interpolation between
one and four gives the claim with $\rho^{-2m}$
for a scalar. Sum the squares and move the Hilbert
norm inside the one-norm to obtain the same bound.
For the octet the entry count here is $64$.

## Absolute series before graph projection

Use the sum of Hilbert norms of output coefficients
times products of their label radii, denoted by
$\|\cdot\|_r$, with total radius at most $R$ per kind.
For any fixed $C'$ after delay,

$$
 e^{C'A_t}\mathcal Z_{\rm ref}^{-1}
   \int\|\mathcal Y_t-Z_c T\|_r\,d\mu\le C_R a^{\epsilon/2}.
$$

On the subfamily without local columns the exponent
can be $\epsilon$. The exponential coefficients on
$b$ slots are Pfaffians of a skew form on two copies
for the mixed block, one per birth and one for the
fine contact. The mixed off-diagonal is $C^{-1}$,
with negative transpose below. Use $u_l$ in birth
copies and $\sqrt a\,v$ in the last copy. The form
has operator norm one. Squaring the Pfaffian and
bounding the determinant on the exterior power gives
the product of the row lengths. Hölder at $2b$ or
$4b$ on each orbit bounds the two- or four-norm by
$[C(\sqrt{1+b}+\sqrt y)]^b$. The $\sqrt y$ is needed
only on local columns. Deleting the fine contact
gains $a$ by integrating its derivative with at most
$b^2$ choices of paired rows.

For $m\ge1$ additional rows apply Schwarz in the same
orbit, the last two-to-one inequality and
[the all-degree bound](rows.md) by invariance.
For $m=0$ use the contact gain with $K'_t$. Summing
disjoint choices of sizes $b,m$ costs at most
$(2R)^{b+m}/(b!m!)$. The series with growth
$(1+m)^{9m/10}$ converges at every radius, and
the exponential estimate costs at most $C_R e^{C_R\sqrt y}$
by splitting its two terms. Since
$\log(1/a)=\log(1/a_0)+(y-x)/B_g$ this proves the
assertion.

In particular for the centered descending rows alone
and their births the coefficient norm of $Z_c$ has
fourth orbit norm bounded by

$$
 A_R=\sum_{\substack{b\ge0\\\mathrm{degrees}}}
             (2R)^b [C\sqrt{1+b}]^b/b!.
$$

This holds also after integration against any invariant
probability and for conditional averages in the corresponding
integrated norm by Jensen. It uses one actual set of
links for all repeated products, including the
[zero-digit loops](network.md).
