# Scalar magnetic spectrum at side 20

Run **python3 -I -B planes.py** for [the exact replay](planes.py). It uses
Python integers and rational fractions. This is a finite mathematical proof
with a rational computation. The scalar part of one charged line enters here.

## Signed plane and clock basis

The input is the [Cartan witness input](RUN.md)
at local commit d091dda70d87269f13d7a7a43aacafcb099b07cf.
Use upperM, strand, angle, cartanPhase, lineFrame, magnetic_shift and
magnetic_line_cycle from MagneticLift, CartanPhase, CartanColor, ColorLine,
MagneticShift and MagneticCycle. The assembled YM modules
YM/CF/Lattice/Frame.lean (advance, seam, hop and shift),
YM/CF/Operator/Blocks.lean (jump) and YM/CF/Operator/Gap.lean
(WilsonFrame.lap) fix the **forward** neighbor and factor of one half.

Take $N=20$, $m=N^2=400$, $\theta=2\pi/m$, $q=e^{-i\theta}$,
$\alpha=0$ and label $(1,0,0,0,0,1)$ in the order $01,02,03,12,13,23$.
Its signed lift has $M_{01}=M_{23}=1$ and all other strict upper entries
zero. Column $(0,0)$ has character $e^{-2is}$ on fundamental half-angle $s$.
In either plane $(x,y)=(x_0,x_1)$ or $(x_2,x_3)$ use representatives
$0,\ldots,19$, reducing function arguments modulo 20. The half-angles
are $-20y[x=19]\pi/400$ and $x\pi/400$. With $q^{200}=-1$ for each AP seam,
$$
 (Uf)(x,y)=q^{(200-20y)[x=19]}f(x+1,y),\qquad
 (Vf)(x,y)=q^{x+200[y=19]}f(x,y+1).
$$
Both shifts are unitary. They satisfy $UV=qVU$. The powers $U^{20}$
and $V^{20}$ multiply by $q^{200-20y}$ and $q^{200+20x}$ respectively.
In particular $U^{400}=V^{400}=I$. The checker verifies the orientation,
cycles and failure of the cycles when the corresponding seam is dropped.

For $0\le n<400$ set
$$
 w_n(x,y)=20^{-1/2}[y+n\equiv10\pmod{20}]
     q^{nx+200\lfloor(y+n)/20\rfloor}.
$$
Each has norm one and $Uw_n=q^n w_n$, $Vw_n=w_{n+1\bmod400}$.
At the $x$ wrap the extra factor is $q^{200-20(y+n)}=1$ on the support.
At the $y$ wrap replacing $y+1\bmod20$ by $y+1$ adds one to the floor,
giving the AP sign. Replacing $n=400$ by $n=0$ drops $400x+4000$ from
the exponent. The checker verifies both identities on the entire moving
support. The 400 vectors are orthonormal since they are normalized
eigenvectors of a unitary for distinct eigenvalues. In this basis
$$
 Ue_n=e^{-i\theta n}e_n,\qquad Ve_n=e_{n+1\bmod400}.
$$
Complex conjugation gives the opposite charged line. The basis is
used here only for spectra.

## Tridiagonal blocks

Set $L_{\rm p}=2I-(U+U^*+V+V^*)/2$. Its diagonal is $2-\cos(k\theta)$
and its two cyclic off-diagonals are $-1/2$. Reflection $e_k\mapsto
e_{-k\bmod400}$ commutes with $L_{\rm p}$. The even basis consists of
$e_0$, $(e_k+e_{400-k})/\sqrt2$ for $1\le k\le199$, and $e_{200}$.
The odd basis uses the corresponding differences with the same
normalization and omits both fixed points. The diagonal stays unchanged
on each range. In the even block the squared off-diagonals on edges
$0$–$1$ and $199$–$200$ are $1/2$. All others in both blocks are $1/4$.
The replay checks the cyclic adjacency on unnormalized sums and
differences. A diagonal change of basis preserves each product of
opposite entries.

## Exact comparisons

To enclose $\pi$, use $\pi=16\arctan(1/5)-4\arctan(1/239)$.
Indeed $(5+i)^4(239-i)$ has equal positive real and imaginary parts.
Its argument $4\arctan(1/5)-\arctan(1/239)$ lies in $(0,1)$,
hence equals $\pi/4$. Alternating sums with 32 and 33 terms give
lower and upper arctangent bounds. Round the resulting bounds for
$\pi$ outwards on the grid $10^{-34}$.

For $1\le k<100$ both argument bounds for $k\pi/200$ lie in $[0,2]$,
where cosine decreases. At the upper argument use the cosine series
through degree 38 as a lower bound, and at the lower argument through
degree 40 as an upper bound. Both omitted tails alternate with decreasing
magnitudes. Use exact values at $k=0,100$ and $\cos(\pi-x)=-\cos x$
to complete the table. The final integer cosine endpoints have
denominator $S=10^{28}$. All widths are at most $2/S$.

Replacing every cosine by its upper endpoint gives a lower matrix
in Hermitian order. Its lower endpoint gives an upper matrix.
For either matrix let $a_k/S$ be its diagonal and $b_k$ its off-diagonal
joining the current index to the preceding one. At a cut $t/S$, start
from $p_{-1}=0,p_0=1$. Append rows in order by the recurrence
$$
 p_{r+1}=(a_k-t)p_r-S^2 b_k^2 p_{r-1}.
$$
The absent first edge multiplies zero. These are the leading principal
determinants of the scaled shifted matrix by tridiagonal expansion.
The checker rejects every zero pivot. Symmetric elimination is a congruence
to the diagonal of ratios $p_{r+1}/p_r$. Thus the number of sign changes
is the number of eigenvalues strictly below the cut. At every cut both
comparison matrices are nonsingular and have identical counts. Eigenvalue
monotonicity then puts the true eigenvalues strictly on the same sides
of the cut.

| Open interval | Counts below left endpoint (even, odd) | Counts below right endpoint (even, odd) |
|---|---|---|
| $(0.00783857043051974991,0.00783857043051974992)$ | $(0,0)$ | $(1,0)$ |
| $(0.02348492913763953376,0.02348492913763953377)$ | $(1,0)$ | $(1,1)$ |
| $(0.03906978373653869037,0.03906978373653869038)$ | $(1,1)$ | $(2,1)$ |

In particular the plane ground level $\lambda_0$ is simple,
$0.0078<\lambda_0<0.0079$, $\lambda_1>0.023$ and
$\lambda_1-\lambda_0>0.015$.

## Tensor conclusion

The original four coordinates separate because the two half-angles
in each plane depend only on that plane. With basis
$w_n(x_0,x_1)w_r(x_2,x_3)$, the shifts in order are
$U\otimes I,V\otimes I,I\otimes U,I\otimes V$.
The full scalar Wilson Laplacian is $L=L_{\rm p}\otimes I+I\otimes L_{\rm p}$.
Its eigenvalues are pairwise sums. For a unit plane ground vector $g$,
let $P$ be the rank-one projection onto $g\otimes g$.
The scalar ground energy $2\lambda_0$ is simple and its next distinct
energy $\lambda_0+\lambda_1$ has multiplicity two. Hence
$$
 L\ \ge\ 0.0156 I+0.015(I-P).
$$
On spinors tensor this inequality with the spin identity. Scalar
simplicity alone gives no nullity statement for the half-overlap.
