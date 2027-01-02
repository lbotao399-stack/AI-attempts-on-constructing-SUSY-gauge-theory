# Derivatives on separated fine bonds

## Differentiating the complete output

Keep [the positive gauge measure, $T_{I,s}$ and $K_s'$](variation.md)
at real zero mass. Use the same $y=x_N$, $a=a_N$,
$\epsilon=10^{-9}$ and $H_s=M_{0,s}\le a^{-1/10}$. For
$m$ microscopic coordinates, $k$ distinct bonds, $q$
event probes and one unit left derivative on each bond
we need

$$
 \mathcal Z_{\rm ref}^{-1}\int_{\mathcal B}
  \|\partial_1\cdots\partial_k T_{I,s}\|\,d\mu
 \le K_s'[C(1+m)^{13/100}y^{2\epsilon}]^m
            y^{-k/16} e^{-c'_j S_y^2 q}.
$$

Use separation $10H$ between the $k+q$ specified locations
and from $I$ at either endpoint. The two ranges used here are

$$
\begin{array}{c|c}
 H & m+k+q\\ \hline
 \lfloor a^{-1/100}\rfloor &\le a^{-1/2000}\\
 \lceil\sqrt y\rceil &\le y^{1/100}.
\end{array}
$$

A distinction from a derivative of the full weight matters.
Hold every auxiliary field and tag and all other fine links
fixed. Differentiate the actual ket and substitution only.
Directions bounded by the local chart constants can be
chosen after differentiation. Include these constants in
the delays.

A site through a ratio $R$ has column sum in block operator
norm at most $R^{-5/2}e^{|z|/2}\le R^{-5/2+1/100}$ by the
uniform first box modulo $R$, [the wave](fit.md) and
orthogonality. A first-step bond derivative has only
$C'_j$ possible entries by the raw tree and smooth clip
at the fixed repaired output. It has the same downstream
column sums. Two separated derivatives of a single entry
vanish. In particular for the whole product $B_s$, passing
to coordinate sums only at its two ends,

$$
 \sup_i\|(B_s)_{\cdot i}\|_1+
       \sum_{\substack{i\\\mathrm{fine\ coordinates}}}
               \|\partial_e(B_s)_{\cdot i}\|_1
 \le C'_j M_{s,N}^{-5/2+1/100}\le C a^{9/5}.
$$

No derivative of the Borel choices on the held output is
taken. In external coordinates a differentiated entry wedges
the column variation and inserts $X_{{\rm op},i}$ just after
$I$. The signs of moving this coordinate to each position
are the minor expansion. With several derivatives the minors
sum over injections. Exterior multiplication by one column
has norm at most its length, hence no factor counting the
dimension of the open output is needed.

At all remaining derivatives use the original polynomial
identity in [the paired representation](frame.md). A block
$J$ of a partition of derivatives inserts
$\lambda^T C(\partial_J D)\lambda/2$. Restore **only**
the contacts meeting these new raw letters, including
a wedge of a column of $B_s C^{-1}$ when one meets the
output. In field order the phase by homogeneous degree
has modulus one. For the differentiated sign use a fixed
contour about the positive band of $H_W$. Exponential
conjugation by distance with small constant changes this
finite-range operator by less than half the contour distance,
so the resolvent has both exponential sums with a smaller
rate. A differentiated Wilson hop costs a bounded adjoint
matrix on its bond. Different bonds require distinct hops.
Each ordered product between two endpoints therefore has
envelope $C^{1+|J|}e^{-c l}$ for the walk length $l$ through
these bonds. Half the rate sums both endpoints.

The contribution of nonsingleton blocks or endpoints
outside $H$ of their singleton bond is bounded in norm by

$$
 K'_s\exp[-c'H+C(1+m+k+q)\log(2+m+k+q+y)] .
$$

Indeed on all remaining letters use the zero lengths of
[the site estimate](variation.md), dropping event tests.
Repeated centered coordinates give zero. The number of
partitions, contact selections and orders is bounded by
the indicated exponential. The output wedges have the
column bound. Both $H$'s dominate this positive exponent
and $(k+q)S_y^2$ eventually, since $S_y=y^{(\log\log y)^2/\log y}$.
Thus this error can use half the desired margin.

## The local equation cancellation

Let $R=\lceil y^{1/32}\rceil$ in this calculation only.
If there is no bare flag within $5R$, fix a radial tree
at the evaluation point. Sorting plaquettes gives link
errors $C R^2 t_N$ through $4R$. Conjugate the differentiated
hop at the evaluation point without differentiating this
tree. For the free inverse off the origin the symbol is

$$
 1-i\gamma\cdot\sin p/(\omega(p)+k(p))
$$

in [the free conventions](history.md). Near zero its derivatives
of order $l$ cost $C_l |p|^{-1-l}$ by rationalization.
On a dyadic annulus of radius $u$, five integrations by
parts bound the kernel by $C u^3(1+u|x|)^{-5}$.
The sum gives $|G(x)|\le C(1+|x|)^{-3}$. This free
inverse is a locally integrable Fourier multiplier.

For $K=C\partial D$ keep the two endpoints $u,w$ within
$R/16$ of this bond, bounding the rest first by its
$Ce^{-cR}$ envelope on the local site estimate. Take a
smooth cutoff $\chi$ equal to one through $1/3$, zero from
$1/2$, and write on the lifted box

$$
 G_R(u,z)=G(u-z)\chi(z/R),\qquad
 \lambda_u=(G_R D\lambda)_u+(B_R\lambda)_u,\qquad B_R=1-G_R D .
$$

Here $G_R$ has row sum at most $C R$. The row sum of
$B_R$ is bounded by $C$, its part through $R/8$ costs
$C(R^3t_N+e^{-cR})$ and the tail past $H$ costs $Ce^{-cH}$.
For the free part commute the cutoff through $D(1)$,
costing $C/R$ times its first exponential moment. At a
near endpoint the connecting hop must cross the cutoff
margin. For the perturbation keep the changed hop in
the resolvent identity through $2R$ at cost $CR^2t_N$
in the row sum, with exponentially small outside part.
The free period images have the same tail by the contour.
Use the actual resolvent for the tail past $H$. Replacing
the two resolvents and the differentiated hop in turn
also bounds the change in $K$ on the two near endpoints
by $C(R^2t_N+e^{-cR})$ in total absolute sum. Fixed local
component corrections have been trivialized on this box,
which does not alter any endpoint contraction.

The equation on the first endpoint pairs with the second
by $-G_R C^{-1}$ in field order, by integration by parts
on the **undivided** Berezin product. The internal scalar
after summation is $\operatorname{Tr}(K G_R C^{-1})/2$
with the two near restrictions. Its free term vanishes
because the only color matrix other than identities is
the skew adjoint generator, of trace zero. The error is
$C(R^2t_N+e^{-cR})$ using the kernel supremum. Equations
in separate boxes can also pair by $-D C^{-1}$, which
costs the preceding distant error including the two
row sums. A contraction with the output costs
$C R a^{9/5}$, and a second output contraction is retained.
There is no local equation hit on $I$ or on another
column derivative. A surviving far $B_R$ pair has distance
at least $R/16$. An internal contact of this pair requires
the near part or the omitted tail. In a flagged box use
both original letters with all contacts and identify one
of at most $C R^4$ possible flags.

Apply the site estimate once to the entire expansion.
For $I$ take the first-family weights with zero lengths,
and for the added separated pairs take the largest $l$
with $K_* b^2 M_{N-l,N}\le R/16$. Each additional group
has bounded size and is separated by at least $6H$.
In the second range, at parent dilation at least $cH$
the extra contribution in the parent condition is at most
$C y^{1/100+\theta/32-\lambda/2}$, bounded. In the first
range use the larger-separation bound there. With
$L_{\max}=\max_{1\le i\le N} L_i$, the price per derivative
is at most

$$
 C y^{2\epsilon}\big[(C b^2 L_{\max}/R)^\theta+
        R^3t_N+e^{-cR}+(1+R)a^{9/5}\big]
       +C R^4 y^{4\epsilon}e^{-c'_j S_y^2}.
$$

Products of the single-box alternatives sum independently
after their interactions at distance $H$ have been bounded.
In particular no factorial is charged to the leading product.
Since $\theta/32-2\epsilon>1/16$ and
$R^3 t_N\le C y^{-13/32} S_y$, this is below
$y^{-1/16}/2$ eventually, including the allowed chart
costs. Specified events retain their own reduced exponent.
The distant errors give the stated inequality, including
the case of no derivatives by the site bound itself.
