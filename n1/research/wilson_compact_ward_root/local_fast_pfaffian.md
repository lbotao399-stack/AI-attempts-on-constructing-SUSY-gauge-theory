# A block-supported reduction of the signed Pfaffian on every gauge field

At bare mass $m=-a$, $0<a\le1/2592$, keep the four-dimensional adjoint Wilson matrix $D=W-a+K$ with the original thermal seam. Here $W$ is its positive covariant Wilson term and $K$ its skew-adjoint spin hopping term. The [existing full-volume selective Schur calculation][global] keeps the spectral subspace of $W$ below $2a$ and controls its source rows. We localize the choice of subspace on the very same gauge configuration. On the running mass $a=A/\beta$ this eliminates all but at most $C_A V/\beta^2$ spin-color rows with an oriented positive fast Pfaffian. Each retained subspace has support in one box. The following bounds hold before any gauge integration, including on configurations for which the physical Pfaffian vanishes.

## The block subspaces and their gaps

Take $L=\lfloor a^{-1/2}\rfloor$ and $N\ge2L$. Partition each coordinate circle into intervals of lengths between $L$ and $2L$. Use the product boxes, cutting the partition at the thermal seam. In each box use the covariant Neumann operator $W_{\rm box}$ formed from the internal Wilson bond forms alone, each bond contributing one half the squared covariant difference. Their direct sum satisfies $W\ge W_{\rm box}$ as quadratic forms. The active kinetic shifts of $D$ still cross the box boundaries and the physical seam.

In a scalar free interval of length $n$ the Neumann eigenvalues are $1-\cos(\pi j/n)$ for $0\le j<n$, from the discrete cosine eigenbasis. At time $L^2$, the one-dimensional heat trace is at most
$\sum_{j\ge0}\exp(-j^2/2)$ since $n\le2L$ and $1-\cos x\ge 2x^2/\pi^2$ there for $0\le x\le\pi$. The four-dimensional free trace is the product of these traces. For every magnetic field the covariant heat kernel on a box is dominated in color operator norm by the scalar Neumann kernel. To see this add $4I-W_{\rm box}$ in the exponential series for $e^{-uW_{\rm box}}=e^{-4u}e^{u(4I-W_{\rm box})}$. Its off-diagonal walks carry unitary color factors with positive scalar weights. At the boundary the missing degree contributes a nonnegative diagonal stay weight. Taking absolute norms gives the scalar series term by term. Consequently the number of color eigenvalues at most $4a$ per box is bounded by the same absolute integer $M$ on every field: take the ceiling of $3e^4[\sum_{j\ge0}e^{-j^2/2}]^4$, since $aL^2\le1$.

Split $[2a,3a]$ into $M+1$ equal intervals. At least one midpoint is at distance $a/[3(M+1)]$ or more from the real spectrum: the open neighborhoods of that radius about the midpoints are disjoint, and all relevant eigenvalues belong to $[0,4a]$. In each box choose the first such midpoint. Let $P$ be the direct sum of the spectral projections below these midpoints, tensored with the four-spin identity, and $E=I-P$. The choices depend only on internal links and are gauge invariant. With $V=N^4$,

$$
 \operatorname{rank}P\le 4M V/L^4,\qquad
 W_E=EWE|_{\operatorname{ran}E}\ge2aI,\qquad
 \operatorname{Re}D_{EE}=W_E-aI\ge W_E/2\ge aI.                    \tag{1}
$$

On flat fields there are at least three constant color modes per box before including spin. The number of retained rows scales with the number of boxes even on this example. The global and slice-wise choices of the [earlier reduction][global] need their own projectors; the rank order in (1) already held for the global one.

## Source integrals, sign and distance

The projections are real in adjoint position space, spin independent, and commute with the unitary spin charge matrix $C$ and $\gamma_5$. Restriction to $E$ preserves $\gamma_5$-Hermiticity and skew symmetry of $CD$. Interpolate the compressed Dirac matrix from $I$ to $D_{EE}$ on this fixed subspace by a straight segment. Its Hermitian part stays strictly positive by (1). Its determinant is real by $\gamma_5$-Hermiticity, hence positive along the segment. The continuous ratio $\operatorname{Pf}(C_E D_{EE})/\operatorname{Pf}(C_E)$ squares to that determinant and equals one at the start. Thus the fast normalized Pfaffian is strictly positive.

Order fast rows before retained rows, retaining the original charge Pfaffian as the orientation denominator. Skew Gaussian elimination then gives exactly

$$
 \frac{\operatorname{Pf}(CD)}{\operatorname{Pf} C}
 =\frac{\operatorname{Pf}(C_E D_{EE})}{\operatorname{Pf} C_E}
   \frac{\operatorname{Pf}\big(C_P[D_{PP}-D_{PE}D_{EE}^{-1}D_{EP}]\big)}
        {\operatorname{Pf} C_P}.                                     \tag{2}
$$

Changing basis cancels between numerator and denominator. Completing the Grassmann square shifts the fast field by $D_{EE}^{-1}D_{EP}$ times the retained field (the substitution in the old field has a minus sign). All undivided source coefficients follow by expanding the original source after the shift and contracting its remaining fast rows with $(C_ED_{EE})^{-1}$ in their original order. This uses only the fast inverse and holds at zeros of the retained Pfaffian.

For fixed site rows there is a better estimate than $1/a$. Accretivity of $W_E^{-1/2}D_{EE}W_E^{-1/2}$ gives $\|W_E^{1/2}D_{EE}^{-1}W_E^{1/2}\|\le2$. In quadratic forms
$EW_E^{-1}E\le 2(W_{\rm box}+2aI)^{-1}$ by inverse order on the fast subspace and the exact spectral projection of $W_{\rm box}$. At every site the diagonal heat norm of each box is at most $C[(1+u)^{-2}+L^{-4}]$: the squared normalized cosine eigenvectors are at most $2/n$ per axis, the scalar exponential sums are bounded by $1+Cn/\sqrt{u}$ for $u\ge1$, and the covariant comparison above applies. Integration with $e^{-2au}$ gives a bound $C(1+1/(aL^4))\le C'$ independent of $a,N$. It bounds the squared weighted norm $\|W_E^{-1/2}Er\|^2$ of a unit site row $r$. Also $\|Pr\|^2\le C/L^4$ by the same heat kernel at $u=L^2$. Finally $\|W_E^{-1/2}EDP\|\le C$: for the $W$ term use its positive form and $\|W\|\le8$; for $K$ use its adjoint and the original Wilson gradient inequality $\|Kv\|\le C\|W^{1/2}v\|$. The shifted row therefore has bounded norm, and two undivided source rows have bounded regular fast contraction. The remaining source integral with the retained Pfaffian is still present in full.

The inverse is also local in the box labels. Complete $D_{EE}$ to $EDE+P$ on the whole space. Its norm inverse is at most $1/a$. If $d$ is the nearest-neighbor periodic distance to one box, conjugation by $e^{\theta d}$ commutes with both block projections. Only the Wilson hops crossing a box boundary change. Splitting each of the eight directed hops into internal and crossing parts bounds the perturbation norm by $8(e^\theta-1)$. Take $\theta=\log(1+a/32)$ and apply the resolvent identity. Between boxes $i,j$ this gives

$$
 \big\|(E D_{EE}^{-1}E)_{ij}\big\|
 \le (2/a)\exp[-d(i,j)\log(1+a/32)].                                \tag{3}
$$

Here the embedding $E D_{EE}^{-1}E$ denotes the inverse on fast rows, extended by zero on retained rows. The Schur matrix in (2) and shifted sources inherit (3) with the adjacent boxes of each external hop included. This length is in box units.

The positive fast factor itself has a box-local logarithm. On the fast subspace put $M_f=D_{EE}^\dagger D_{EE}$ and $r=(9-a)/(9+a)$. Its spectrum is in $[a^2,81]$. Parameterize $M_f=(9+a)^2(1+2rX+r^2)/4$, so the self-adjoint $X$ has spectrum in $[-1,1]$. With $T_n(\cos u)=\cos(nu)$ the Chebyshev polynomial, the real part of the convergent series for $\log(1+r e^{iu})$ gives

$$
 \log\frac{\operatorname{Pf}(C_E D_{EE})}{\operatorname{Pf} C_E}
 =\frac{\dim E}{4}\log[(9+a)^2/4]
 +\frac12\sum_{\substack{n\ge1\\\mathrm{Chebyshev\ degrees}}}
       \frac{(-1)^{n+1}r^n}{n}\operatorname{Tr}_E T_n(X).
$$

Here $\dim E$ is the dimension of the fast range. The trace may be summed by its diagonal box blocks. The degree-$n$ term at a box uses links at most $2n$ boxes away, including links internal to the visited boxes, since each factor of $M_f$ takes two steps at most. The identity on the fast range is the block projector itself. A box term is bounded by its fast dimension times $r^n/(2n)$. After degree $J$ the total error is at most $6V r^{J+1}/[(J+1)(1-r)]$. This gives the gauge-invariant bosonic logarithm of the eliminated fermions on arbitrary real compact links.

## Local dependence on the gauge links

At any real field freeze its chosen midpoint in each box. A rectangular spectral contour with left edge at $-a$, right edge at the midpoint and imaginary parts $\pm a$ has length at most $12a$ and distance at least $c a$ from the spectrum for an absolute $c>0$. Complexify each link in a local analytic group coordinate, continuing backward transports by inverses. A maximum coordinate change $\rho$ on any number of links changes the operator norm of each Wilson stencil and box stencil by at most $C\rho$, by bounded degree. Neumann series on the contour make its Riesz projection analytic and bound its change by $C\rho/a$ for $\rho\le c' a$. The constant is independent of the number of boxes since their sum is direct. A link inside one box affects only its local projection; a link across boxes affects none of them.

On $\rho\le c'' a^2$ with a sufficiently small absolute $c''$, the change in $EDE+P$ is at most $a/4$. Its inverse is analytic, with norm at most $2/a$. Conjugating with the preceding box weights only changes crossing hops, now multiplied by the bounded continued projections. Decreasing the absolute coefficient in $\theta=\log(1+c''' a)$ gives (3) with prefactor $4/a$ throughout this smaller complex neighborhood. Cauchy's integral formula thus supplies, for derivatives of order $j$ along any one unit-bounded link direction, the same distance decay with prefactor $(4/a)j!(C/a^2)^j$. These are local analytic descriptions for fixed admissible contours. If a midpoint is reselected on another chart, the intermediate fast and retained factors can change, while their product and the complete source polynomial in (2) give the same original integral. The signed normalization of the retained block, its interacting gauge average and the physical Ward mass still require control.

When a global derivative is needed *after* reinserting the retained rows, use the finite cover by open midpoint-gap charts on each box with a slightly smaller margin. A smooth partition of unity subordinate to this finite cover exists on the compact product of link groups. Averaging it over the compact site gauge group preserves support in these invariant open sets, smoothness and its sum one. Use the product of the box weights. On every active chart the fully reintegrated undivided source polynomial equals the same original polynomial by (2). Consequently terms in which either of two ordered original supersymmetry variations differentiates the chart weights cancel by differentiating their sum one, also at a zero of the signed vacuum. This identity applies to the reintegrated polynomial. The retained Grassmann spaces can have different dimensions on different charts.

[global]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/four_dimensional_selective_schur.md
