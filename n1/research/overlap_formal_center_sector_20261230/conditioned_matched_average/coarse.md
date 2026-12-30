# An exterior spectral space valid for all interiors at once

Use CF = conditioned_first_defect at
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`, matching (T1)–(T4),
CE = conditional_excess_counts at
`93a114007a00833e22d218fd022e851dee9551d4` and their source pins.
Keep the two exact index events and their clipped laws at $t$,
the same gauge restrictions at every height, and the definitions
of $U,V_2$ there. We give two estimates. First the unsampled
links determine a common small space for entire families of soft
spectra. Then (on the matched law) even the part of that space
on whole growing neighborhoods of the sampled links costs a
vanishing amount in the first comparison after the allowed
(T4) growth factor is removed. Both results allow
the interiors to vary over their full conditional ranges.

Take one member $X$ of the matched pair and any sampled
$m$-link set $S$. All operators use the full spin space of
complex dimension $d_f=12V$. Write $D_X$ for the original
four-AP massless adjoint half-overlap, $A_X=D_X^*D_X$. For the
absolute index $2k_X$, put $B_X(x)=\min(xI,(I-A_X/t^2)_+)$.
For $l=1,2$ use
$$
 U_l(X)=\tfrac14\operatorname{Tr}_{\mathbb C} B_X(x)^l
                                  - k_X x^l/2 .                    \tag{E1}
$$
These are respectively $U,V_2$ by CF/coarse (W2).
Every accidental quartet is retained. The first term includes
the entire forced kernel, so the correction is needed even inside
the matched comparison.

## A common space and the matched rank

Choose any admitted completion $X_0$ of the exterior off $S$,
depending only on that exterior and $S$. For instance take a first
strictly admissible point of a fixed countable dense list of interior
tuples, on exteriors having one such completion. This suffices
almost surely by positivity and openness. In another gauge one may
transport a choice or average over gauge frames. The reference
need not have the index of the sampled field. Its law is never
substituted in either integral.

Fix $B\ge 30$. There is an exterior-determined orthogonal
projection $P$ satisfying **simultaneously for every admitted
completion** $X$
$$
 \begin{aligned}
  \|(1-P)\mathbf1_{[0,2t]}(|D_X|)\|&\le N^{-B},\\
  \operatorname{rank}P&\le N_X(5t)+C_B m\log^2 N ,               \tag{E2}
 \end{aligned}
$$
where $N_X(v)=\operatorname{rank}\mathbf1_{[0,v]}(|D_X|)$.
This does not require small link variations, any hypothesized
spectral regularity or matching of indices.

For the proof let $H_0$ denote the **Hermitian** mass-one Wilson
kernel at $X_0$ in this note, and $E$ the coordinate space on
all endpoints of links in $S$, of dimension at most $24m$.
By the sign series of A/marked_locality 16–90 and the collar gap
of A/overlap334-gap-review, with $a=C_B'\lceil\log N\rceil$ a
sufficiently large integer, write
$$
 D_X-D_{X_0}=L_X+J_X,\qquad \|J_X\|\le N^{-B-12},
 \qquad \operatorname{ran}L_X\subset
 \mathcal K=\sum_{i=0}^{2a}\Gamma H_0^i E .
$$
In fact subtract the degree $2a+1$ truncations and telescope
every power with the reference kernel on the **left** of the
changed stencil. Its image lies on the same endpoints regardless
of the interior. The AP signs do not vary. This is the common
space refinement of PI/determinant (D3).

Let $P_0=\mathbf1_{[0,4t]}(|D_{X_0}|)$, $R_0=1-P_0$.
Use for $P$ the projection onto
$$
 \operatorname{ran}P_0+
       \sum_{j=1}^{b} D_{X_0}^{-j} R_0\mathcal K ,
       \qquad b=C_B''\lceil\log N\rceil .                          \tag{E3}
$$
Inverses are only on $R_0$. All spaces are Borel by finite matrix
calculus with support projections, including at rank changes.
For a unit eigenvector $v$ of normal $D_X$ at $|\lambda|\le2t$,
$$
 R_0v=-(D_{X_0}-\lambda)^{-1}R_0(L_X+J_X)v .
$$
The inverse on $R_0$ is bounded by $1/(2t)$. The $L_X$ term
is within $C 2^{-b}/t$ of (E3) by its Neumann expansion, since
$\|L_X\|\le 3$. Bound the other term by $N^{-B-12}/(2t)$.
As $t^{-1}\le N^2$ eventually, summing squared errors over at
most $12V$ orthonormal eigenvectors gives the first inequality.
The added dimension is $O_B(m\log^2 N)$. By min–max on
$\ker L_X$, $\operatorname{rank}P_0\le N_X(5t)+\dim\mathcal K$.
This proves (E2).

In the normalized matched measure $\Omega_m/P(m)$, write
$M=V\beta^{-3-1/100000}$ and $J_*=M/\log N$.
For every fixed $c>0$ at all nodes of (T1),
$$
 \Pr\{\operatorname{rank}P>cJ_*\}\le e^{-c' M},\qquad
 E\operatorname{rank}P=o(J_*) .                                  \tag{E4}
$$
Indeed CE/defects (C4) extends to $5t$ under the very same
law at $t$. Each quaternion line with singular height at most
$5t$ gains at least $(b_*/(5t))^2$ in the ratio of products
from $t$ to the comparison floor $b_*$ there. Apart from $2k_X$
forced zeros these lines account for four complex slots each.
The log of the expected ratio is at most $o(M)$ by the same
inputs. Apply the exponential moment bound and use
$\log(b_*/(5t))\asymp\log N$. The matched density costs at
most $q^m/P(m)=e^{o(M)}$ by [probes](probes.md) (P1).
Also $m\log^2 N=o(J_*)$. Integrating this tail using the
deterministic dimension proves the assertion. For a growing-cutoff
version, one may choose $c_N\downarrow0$ sufficiently slowly that
$c_N\ge 1/\log N$ and the input $o(M)$ is $o(c_N M)$.
Then the same proof bounds the tail above $c_N J_*$ by
$e^{-c'' c_N M}$, still negligible after any fixed polynomial
loss. These are rank bounds only. No order-one estimate is extracted from pressure.

## Computing the weights and traces on that space

The reduction preserves hard determinant costs with relative
accuracy. Split $A_X$ by $P,1-P$ and denote the hard compression
by $F_X$ and the Schur complement on $P$ by $G_X$. Then
$$
 \begin{aligned}
 F_X&\ge 4t^2(1-N^{-2B})I,\\
 \widehat C_X&=(\det F_X\det\max(G_X,t^2 I))^{1/4},\\
 0&\le \log(C_X(t)/\widehat C_X)\le C V N^{-2B}.                \tag{E5}
 \end{aligned}
$$
Here $C_X(t)$ uses the full original singular list once per skew
pair. The first bound follows by taking adjoints in (E2) on
$1-P$. For every increasing slot $a_i\le t^2$ of $A_X$ the
corresponding slot $g_i$ of $G_X$ lies between $a_i$ and
$a_i/(1-N^{-2B})$. The lower inequality holds at all slots of
$G_X$. Indeed lift vectors by their energy-minimizing hard
part for the lower bound, and project the first $i$ eigenvectors
onto $P$ for the upper, using (E2) throughout their span.
Apply this proof also to $A_X+\epsilon I$ with its own Schur
complement. For $\epsilon>0$ the ordinary determinant identity
holds with positive factors. In the clipped ratio only the
differences of $\log_+(t^2/a_i)$ and $\log_+(t^2/g_i)$ at the
regularized eigenvalues remain, each between zero and
$-\log(1-N^{-2B})$. The hard eigenvalues all exceed the floor.
Pass to zero by continuity of the clipped quantities. In
particular there was no replacement of the hard determinant
by a constant or a pseudodeterminant identity assuming the
kernel lies exactly in $P$.

In (E1), replacing $A_X$ by $G_X$ and taking trace on $P$
changes either observable by $O(V N^{-2B})$ in AC norm. Indeed
the cut endpoints change by $O(N^{-2B})$ in each affected
slot and the derivatives are nested indicator functions times
$l x^{l-1}$. Retain the same forced correction. Accordingly even
if both weights and observables are computed this way, the
normalized readings of CF/matching (T4) change by at most
$O(V^{s+1}N^{-2B})$ for $s=1,2$, using the normalized likelihood
bound from (E5) and the AC product inequality. Normalize after
forming the full matched measure when using the approximants,
as they may depend on the design. The gauge fields,
raw ranks and matching indicator themselves are unchanged.

## A spatial contribution estimate for the first reading

There is also an estimate on the actual spatial trace, without
substituting a Schur matrix. Let $D_S$ denote the site projection
on the radius-$\ell$ neighborhoods of all endpoints of $S$ in
periodic graph distance. For the normalized matched expectation
$E_m$ at $m=m_j$ put
$$
 \ell=\lfloor\beta^{5/8}\rfloor ,\qquad
 \theta=1/2+a+b<1
$$
with $a,b$ now the two design exponents of (T1). Then
$$
 E_m\|\operatorname{Tr}(D_S B_X(\cdot))\|_{\rm AC}
      \le C\beta^{-1/100000}(1+j)^\theta .                         \tag{E6}
$$
Here and below $X$ can be either field.

In fact for any design-independent positive matrices $T_e$
on a field, indexed by the $d=V/8$ possible labels with
$\sum_e T_e\le A I$, one has
$$
 E_m\operatorname{Tr}\left[\sum_{e\in S}T_e\,
             \mathbf1_{[0,t]}(|D_X|)\right]
      \le C A m q\,\beta^{-4-1/100000} .                            \tag{E7}
$$
Use the conditional design law of [probes](probes.md) (P1).
Except at an exponentially small cost there are at least
$d/(2q)$ matching labels on the pair, and the design samples
uniformly among them. Each inclusion probability is then at
most $2mq/d$. Use the frame bound and $E_m N_X(t)=O(J_*)$
from the same tail as (E4). On the exceptional set use $A d_f$.
The proof also permits frames depending on both fields before
the design. For (E6) use the sum of neighborhood projections
with $A=C(1+\ell)^4$. Positivity makes the AC norm equal its
endpoint value. Since $m_j\le C\beta^a(1+j)^2$ and
$1+j\le C\beta$, the resulting bound
$C\beta^{a+b-3/2-1/100000}(1+j)^2$ gives (E6).

One may control the Wilson paths to distance $C\log N$ in a
different norm. For each label take $T_e=\sum_{k=0}^{n}
 p_k(H_X)^* E_e p_k(H_X)$, with $E_e$ the endpoint projection,
$n=O(\log N)$, $H_X$ the actual Hermitian Wilson kernel and
$p_k$ any polynomials of degree $k$ bounded by one on
$[-7,7]$, for instance scaled Chebyshev polynomials.
Then $A=C(n+1)$ by the spectral theorem. Even the projector
onto eigenvalues at least $\beta^{-1}$ of $\sum_{e\in S}T_e$
costs at most $C\beta^{-1/2}(1+j)^\theta$ in (E6)'s AC norm
of the trace, by multiplying (E7) by $\beta$. This is a weighted
visibility estimate. It does not bound the projector onto the
entire span of Wilson powers with no singular value threshold.

To combine (E2) and (E6), restrict the space in (E3) to the
complement of the neighborhoods, taking $P'$ to be the
projection onto $(1-D_S)\operatorname{ran} P$. For every $v$,
$$
 \|(1-P')v\|^2\le \|D_S v\|^2+\|(1-P)v\|^2
$$
by testing against $(1-D_S)Pv$. Thus
$$
 E_m\|\operatorname{Tr}[(1-P') B_X(\cdot)]\|_{\rm AC}
       \le C\beta^{-1/100000}(1+j)^\theta .                        \tag{E8}
$$
Use an eigenbasis of $A_X$ at the endpoint as before. The
very same argument applies on excluding the thresholded
Wilson-frame projector instead of $D_S$, if constructed at a
design-independent field such as $X$. Only the spatial
exclusion gives the preceding exterior-only prescription
without such field dependence.

In particular in the first matched integrand we may replace
the trace in (E1) by $\operatorname{Tr}(P'B_X)$ on each field,
in its own exterior space. This costs $o(1)(1+j)^\theta$ in
normalized AC units. Rare large ranks in (E4) can also be
omitted at exponentially small cost even after the deterministic
dimension multiplier. This calculation retains the full
determinants and does **not** use $P'$ in (E5). Near-null
columns can be essential to the weights despite the small
trace error in (E8). For the second comparison (E8) alone
does not pay the covariance with the remaining trace.

What remains is the matched difference of the two trace
compressions on exterior-determined spaces of rank $o(J_*)$,
including their known index corrections. The spaces can differ
between fields and the compressed kernels still depend on the
interior links. This is a contribution bound for (T4), without
a claim that this remaining comparison, (C7)–(C9) or the
physical insertion bound holds.
