# The clipped cost of the fixed removals

Write $\mathcal A^*=\{\nu=2\chi r\}$ and
$\mathcal U=\mathcal A^*\setminus\mathcal A$. Use the original
PI/repair (R1) removals. For $T=\mathcal I,\mathcal A^*,\mathcal A,\mathcal U$
and $0<y\le1$ put
$$
 Q_T(y)=\int_T w_k(y)\,d\mu_B,\qquad
 w_k(y)=y^{-k}\prod_{i=1}^{6V}\max(y,\sigma_i),
$$
$k=h$ on $\mathcal I$ and $r=h+2$ otherwise. Define at zero
by continuity. Keep every accidental zero and every hard factor.

Assume PI/geometry (G1)–(G2), PI/determinant (D1),(D3)–(D5),
the fitted $\liminf\beta/\log N=3/\pi^2$ with $\beta\asymp\log N$,
and the fixed eligibility tests with $\theta=0$,
$\eta_N,\epsilon_N=o(1)$, for both minimal signs. Use all
connected masks through $10\log N/\log\log N$ links with PI's
adjacency and/or its Dirichlet boxes with $o(\beta)$ links
uniformly. The following holds also for subunions,
$$
 \boxed{\qquad Q_{\mathcal U}(y)
      \le N^{-51/100+o(1)}Q_{\mathcal I}(y)
                       \qquad(0\le y\le1).\qquad}                  \tag{T1}
$$
The height and both flux and spin representatives agree in the
two integrals. This includes the **unscaled** protected product
at zero and, at one, the corrected pure index weights. Eligibility
uses the original inverse price at a minimal witness even at
positive floor. This gives no frequency conditional on protection.

Compared with PI/repair (R2) we control the hard product after
clipping in both directions needed for a fiber comparison.
We reduce the entropy cost from $3\alpha/8$ to $\alpha/8$
at size $\alpha\log N/\log\log N$ without a condition on
exterior energy. This improves the least-axis sweep in
A/irregular_charged_masks §3 without importing the additional
hypothesis of its §4.

## Counting independent face variables

Take any mask $S$ of $m<N$ links and fix its exterior. Let $k_0$
count components of the graph of **fixed** edges which are trees
with at most four vertices, including isolated vertices. Use
product Haar on the masked links.

* For gauge-invariant integrands one may prescribe $k_0$ pivot
  links at their witness values and integrate the other
  $d=m-k_0$ links against product Haar.
* For $\mathcal P$ the faces touching the mask, for some $b$
  depending only on the mask and every real $u\ge1$,
  $$
    \int e^{-u E_{\mathcal P}}\,dU_S\le(C u^{-3/2})^b,\qquad
                    d-b\le m/12.                                  \tag{T2}
  $$

For the first claim contract each counted component and
identify all other vertices to a common root. That root exists
since $m<N$ and $N$ is large. Mask edges connect this graph.
Choose a rooted spanning tree. Each counted component allows an
arbitrary site rotation at one vertex, transported on its
fixed tree to preserve every fixed edge. Set each pivot in turn
using the rotation at its child, with the parent's already
known. Conditional on the pivot variables the remaining links
undergo fixed left and right translations. Their product Haar
law is unchanged. Gauge covariance uses the real site adjoint
action with the AP signs untouched.

For the second claim use the full $m$-variable integral,
independently of those pivots. Choose a signed sweep axis $\mu$.
Start at a slice with all transverse edges fixed, available
since $m<N$. At each step the lower transverse links are known.
Form the graph of the **fixed transverse** links on the upper
slice. In each component root a forest at the sites with
fixed incoming axial edges. If there are none, choose one
root and expose its incoming edge at unit Haar cost. This
last kind of component costs one loss. For every nonroot
incoming edge use the mixed face on the transverse forest
edge to its parent. The previously exposed incoming link,
lower transverse edge and upper fixed edge are known. Finally
use the mixed face immediately below each masked upper
transverse edge. All the faces used are distinct, including
at the final step returning to the starting slice. Each
replacement by a corrected face is a conditional Haar
translation and possibly inversion. A reversed sweep just
uses inverses of the axial links. Drop the unused deficits
and apply the one-face Haar bound PI/repair (R6). This gives
$b=m-b_\mu$ where $b_\mu$ is the number of losses.

Here is a bound averaged over the eight signed sweeps. Inside
a fixed-edge component of size $n$ charge each loss equally
to its transverse component's $l$ vertices. A vertex pays
$1/l$ only when **all** incoming links in that transverse
component are masked. Both signs of a single axis can charge
the vertex only when $l=n$, since then there is no fixed
edge in that axis incident to the transverse component.

On a counted tree, removing its fixed edges in one axis,
say $e$ such edges, gives $1+e$ transverse components. If
$e>0$, each can cost at most one across both signs. Otherwise
the tree costs two. Summed over axes this costs at most
$n-1+4+4=n+7$. Subtract eight for its pivot. The remainder
is at most $n-1\le(6n+2)/3$, where $6n+2$ is the sum of
masked degrees there.

On any other component $n\ge4$ by absence of triangles, and
$n=4$ requires a cycle. At a vertex let $d_v$ be its masked
degree and $f=8-d_v$ the number of fixed neighbors. If $f\ge2$
let $s$ axes have one fixed incident link and $a$ axes have
both incident links masked. Then $s+2a=d_v$. Single axes can
charge at most $1/f$ each since at least $f-1$ neighbors lie
in the transverse component. Each double axis costs at most
$\max(1/(f+1),2/n)\le1/2$. The total is at most
$$
                  s/f+a/2\le d_v/3 .                              \tag{T3}
$$
For $f=2$ use $s\le2$ and $d_v=6$. For larger $f$ the
inequality follows term by term. If $f=1$ then $n\ge5$.
The single axis costs at most one. Each other axis costs
at most $\max(1/l,2/n)$. At most one can have $l=2$, since
the unique fixed neighbor has a second fixed edge and this
must point along the omitted axis for the pair to be isolated
in its slice. Thus the total is at most
$1+1/2+2(2/5)=23/10\le7/3$. The case $f=0$ has already
been counted. Now $\sum_v d_v=2m$, so
$\sum_\mu b_\mu-8k_0\le 2m/3$. A minimizing signed axis
proves (T2). No face independence is asserted for the
interacting gauge measure.

## A comparison retaining the clipped product

Let $Y$ be a minimal witness with index $2\tau h$, $\tau=\chi$
if $h=0$, $c_h(Y)>0$ and $\mathcal P_{S,\chi}(Y)\le N^{\epsilon_N}$.
Put $f=\mathbf1_{\{\tau\ne\chi\}}$ in this section.
On the chirality $M_\chi=(1-\chi\Gamma)/2$ set
$A_Z=M_\chi D_Z M_\chi$ restricted there, the real-field
compression of $D_Z^\dagger D_Z$. Put $B=\max(A_Y,y^2)$ by
spectral calculus. For $y>0$ by CE/defects (C1) and
PI/determinant (D5), for a protected filling $X$,
$$
 \sqrt{\det\max(A_X,y^2)}=w_r(y;X),\qquad
 \sqrt{\det B}=y^{2f} w_h(y;Y).
$$
For $f=1$ the witness has exactly two complex kernel slots
on this side. Nonreal pairs give equal heights in each
chirality. Unit slots cost one.

Write $A_X-A_Y=K L K$ with $K=K_S$ and $L$ the compressed
weighted difference in PI (D3). This $L$ is Hermitian, with
$s_j(L)\le l_j=C_0 e^{-c_0j/m}$. In positive order
$A_X\le B+K|L|K$ and the right side is at least $y^2 I$.
Compare **ordered eigenvalues** and multiply. PI (D4) gives
$$
 \frac{w_r(y;X)}{y^{2f} w_h(y;Y)}
      \le\prod_{j\ge1}(1+l_j s_j(KB^{-1/2})^2)^{1/2}.              \tag{T4}
$$
This does not use operator monotonicity of the floor.

The first $2f$ factors cost at most $C y^{-2f}$. After
these slots, decreasing singular values are bounded by those
of $K(A_Y^+)^{1/2}$ by rank interlacing and contraction on
the kernel complement. These are the unregularized directional
values in PI (D1), up to zero padding. Since $l_j$ decreases,
$$
                    w_r(y;X)\le C N^{\epsilon_N} w_h(y;Y).          \tag{T5}
$$

We also need to **integrate** a lower estimate at the witness.
Use the gauge-fixed free directions above, or the Dirichlet
forest of PI/repair §3 in that case. Let $Y(z)$ multiply
all their right Lie logarithms of size at most
$\beta^{-1/2}$ by the same scalar $z$, exponentiating at $Y$.
Let $E$ be an orthonormal frame of the $A_Y$ eigenvalues
strictly greater than $y^2$. The determinant
$$
 p(z)=\det(E^\dagger A_{Y(z)}E)/\det(E^\dagger A_Y E)
$$
is holomorphic through a disk of radius $c\sqrt\beta$ by
PI (D3),(D7) using the compression of $D$, never its
complex-argument adjoint product. Use one for empty determinant.
Its modulus on the disk is at most $\mathcal P_{S,\chi}(Y)^2$
by PI (D4), since restricting $K(A_Y^+)^{1/2}$ to the retained
eigenvectors cannot increase singular values. On the real
unit segment we still have the minimal index. By comparison
with the top eigenvalues and flooring the remaining slots,
$$
      \frac{w_h(y;Y(u))}{w_h(y;Y)}\ge |p(u)|^{1/2}
                          \qquad (0\le u\le1).                    \tag{T6}
$$
Here $y^{2f}$ cancels on both sides including at any new kernels.

Use PI/repair (R4)'s log integral argument on this disk with
$\log |p|$ divided by two after removing the zeros. Its bound
on the average negative log is $O((1+\log N)/\log\beta)$
in the sense of a lower bound on the mean log. Jensen gives
$2\int_{1/2}^1 |p(u)|^{1/2}du\ge N^{-o(1)}$.
Contracting the $3d$ real variables by $u$ costs at most
$2^{3d}$. As in PI (R5), on these balls all affected chords
are $O(\sqrt{\eta_N}+\beta^{-1/2})$ and the sum of their
deficits increases by at most
$C\sqrt{m\eta_N/\beta}+Cm/\beta$. Thus the denominator
integral on the fiber is at least
$$
 w_h(y;Y)\,\beta^{-3d/2}
       \exp(-\beta E_{\mathcal P}(Y)-o(\log N))
$$
after suppressing common exterior factors and the Wilson
constant on affected faces. This argument also works with no
free directions.

## Integrating the union

In the numerator PI (G2) forces
$E_{\mathcal P}(X)-E_{\mathcal P}(Y)\ge48\pi^2/25-2\eta_N$
on the entire protected fiber. Use (T5) and (T2) at
$u=\beta/\log\beta$ and use the gap in the remaining
$\beta-u$ powers of the Wilson factor. The convolution
costs at most a constant per face. Dividing by the preceding
lower bound gives the uniform log ratio
$$
 \le -\beta\,48\pi^2/25+
     \tfrac32(d-b)\log\beta+\tfrac32 b\log(\beta/u)
       +o(\log N).
$$
The term $u E_{\mathcal P}(Y)$ is absorbed since
$E_{\mathcal P}(Y)\le\eta_N$. For the connected masks
$\tfrac32(d-b)\log\beta\le (10/8+o(1))\log N$
and the next term is $o(\log N)$. For the boxes use
$b=d$, $u=\max(1,m)$ and the exact sweep of PI/repair §3.
Then both losses together are $o(\log N)$ by $m=o(\beta)$.
No bound is needed on how many different witnesses exist.

Integrate over exteriors with their own weights. There are
at most $N^{4+o(1)}$ placements and shapes by PI/repair §3.
Thus the worst exponent is
$$
                  4+10/8-144/25=-51/100 .
$$
This proves (T1) including both signs. Its uniformity permits
passage to $y=0$ at each fixed cutoff by bounded convergence
since the normalized weights are at most one. No index or
gauge law was changed along that passage.

## Effect on the first-node probabilities

Put $D_*=Q_{\mathcal A}(t)/Q_{\mathcal I}(t)>0$.
The cost of applying any nonnegative estimate from the full
protected event to the retained probability is bounded by
$$
       \eta_{\mathcal A}^{-1}
        =1+Q_{\mathcal U}(t)/Q_{\mathcal A}(t)
        \le 1+N^{-51/100+o(1)}/D_* .                               \tag{T7}
$$
For matched marginal estimates first return to the respective
native marginals by [local](local.md) (L16). For a test bounded
in absolute value by $B$, the change of its matched expectation
on conditioning the full protected experiment on retention
is at most $C B\min(1,N^{-51/100+o(1)}/D_*)$, since this
conditioning is exactly the retained experiment. In particular
the full $\beta$-ball cost bound $B=C\beta^4$ is affordable if
$D_*\ge N^{-1/2}$. A signed score of size $V$ does not have
this guarantee. For much smaller $D_*$, the estimate (N1) still
applies with (T7). Small clipped odds alone do not control the
difference of the two integrated excess counts in PI (O1).
