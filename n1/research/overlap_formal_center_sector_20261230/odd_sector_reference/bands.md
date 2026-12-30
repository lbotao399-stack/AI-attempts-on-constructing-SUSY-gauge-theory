# Uniform charged reference at arbitrary accumulated width

Use [the conventions](README.md). The input is the actual smooth
odd field of F/anchors (2) and the free and transported band
estimates of A/occupied_bands (1)–(5),171–218 and
A/occupied_curvature §2. We give the extra spectral and site
estimates needed here. They are for one family of fields. No
assumption about a typical gauge sample enters this section.

## 1. Smooth field and retained rank

For each of the 28 binary alternating forms of rank four take
the skew integral lift $K$ with entries $0,\pm1$ and
$\operatorname{Pf} K=1$ specified in F/anchors §2. In its coordinate
cut take $\alpha=0$ and
$$
 Q_\nu(x)=\exp(-i\sigma_3\phi_\nu(x)/2),\qquad
 \phi_\nu(x)=\frac{2\pi}{n^2}\sum_{\mu<\nu}K_{\mu\nu}x_\mu
    -\frac{2\pi}{n}\mathbf1_{x_\nu=n-1}
                    \sum_{\rho>\nu}K_{\nu\rho}x_\rho .
$$
All links are genuine periodic variables. The corrected
plaquette chords are zero or $2\sin(\pi/(2n^2))\le\pi/n^2$.
Color 3 is neutral with four AP signs. The other two color
lines have opposite charges in the smooth represented bundle.
Use link signs to move this representative to the chosen scaled
cuts, pulling the spectators back. Such changes leave the signed
adjoint operator unchanged. The fixed-$n$ field at a coarse level
has the same dimensionless prescription as the microscopic
reference on a torus of that side.

Write $P=P_M(Q)$ for the occupied projection with accumulated
width $M$, $D_P=P_-+\Gamma P$, $\Gamma=P_+-P_-$, and
$H_P=D_P^\dagger D_P$. The physical bare case $M=1$ uses the
positive projection of the actual Wilson matrix. For $M>1$ use
the sign projection of the transported free involution in bands
§3, including every image and signed endpoint. Both are
quaternionic. At free momentum $p$,
$$
 D_P(p)=i\rho_M\gamma\cdot p+O(|p|^2),\qquad
 H_P(p)=d_M(p)1,\quad
 d_M=(1+v_M\cdot v_M)^{-1},\qquad
 \rho_M=(2M\theta_M)^{-1}\in[1/4,1/2].                              \tag{6}
$$
Here $v_M,\theta_M$ are bands (1)–(3). The actual comparison
uses the smooth choice $\theta_M=1/M$. The estimates also work
for the box symbol. At the origin take the smooth extensions.
In particular $d_M(p)=\rho_M^2|p|^2+O(|p|^3)$ with common
derivative bounds of every fixed order. These statements follow
from the projection formula and bands (4)–(5), with positive
Wilson square-root branch. The common graph bound off zero gives
$d_M\ge c\ell$, $\ell(p)=\sum_\nu(1-\cos p_\nu)$ on the torus.

At the smooth field the rank of $P$ equals the bare rank. Indeed
the equal-displacement homotopy in bands 171–218 uses only the
small **represented** plaquette errors and the unitary signed
hops. On the cover the sign $(-1)^{B_p}$ disappears in the
adjoint. Sorting a pair of paths of the same lifted displacement
never changes their AP sign. Hence the proof of equality applies
including the transported Wilson endpoint. Use **only** this
equality from bands (6), replacing the untwisted congruence there
by A09 on the corrected support. F/anchors (2) gives exactly
one zero pair for the bare field for all sufficiently large
even $n$, so the rank imbalance from plus is $+2$ or $-2$.
Indeed $D_P$ has kernel
$(P_+\cap\ker P)\oplus(P_-\cap\operatorname{ran}P)$ in subspace
notation. The dimensions in the order second minus first give
$\operatorname{rank}P-\operatorname{rank}P_+$ by the projection
of $\operatorname{ran}P$ to plus. This forces at least two zeros
at every width.

## 2. Ellipticity with an additive error at the curvature scale

Let $\mathcal V$ transport a smooth symbol by its Fourier series
along the signed paths of bands §3. Use reverse-symmetric choices
for adjoints. Every fixed finite product with uniformly bounded
second absolute Fourier moments differs from the transport of
its product by $O(n^{-2})$ in both matrix sums. A swap costs
$2\pi/n^2$ at most. The number of swaps is at most the square
of the total length. This argument works for matrix symbols too.
For $M>1$ the sign correction to the transported free involution
is $O(n^{-2})$ by the square estimate and the inverse square-root
series. For $M=1$ use the actual Wilson resolvent. On the free
positive contour the transported free resolvent is an approximate
inverse with $O(n^{-2})$ error by the product estimate, since the
free gap gives a common strip. Correct it by a Neumann series and
integrate. This is the single-lattice argument in curvature §2.
In both cases $H_P=\mathcal V(d_M)+O(n^{-2})$ in operator norm.

Here positivity of a scalar symbol needs care after transport.
Decrease $c>0$ so that $d_M-c\ell$ has a uniformly positive
Hessian on a fixed ball about zero and is uniformly positive
off any smaller ball. On that ball write
$$
 d_M(p)-c\ell(p)=p^T B_M(p)p,\quad
 B_M(p)=\int_0^1(1-t)\nabla^2(d_M-c\ell)(tp)\,dt .
$$
The matrix square root has common bounds on every fixed
derivative by compact spectral separation. Use smooth real
cutoffs $\chi_0^2+\chi_1^2=1$, the former supported strictly
in that ball and the latter away from zero. The four entries
of $\chi_0 B_M^{1/2}p$ and the function
$\chi_1\sqrt{d_M-c\ell}$ now give a sum of squares with common
second absolute Fourier moments by integration by parts.
Transport the squares as products, absorbing the errors.
For the signed Laplacian
$\mathcal L=\mathcal V(\ell)=\nabla_Q^\dagger\nabla_Q/2$ this gives
$$
              H_P\ge c\mathcal L-C n^{-2}1 .                        \tag{7}
$$

There is a common $c_0>0$ such that the third singular value
of $D_P$ is at least $c_0/n$. Otherwise there are $n\to\infty$
and widths with three orthonormal vectors satisfying
$n\|D_P u\|\to0$. By (7), $\|\nabla_Q u\|=O(n^{-1})$.
Use local smooth frames in the represented bundle as in F/anchors
§2. Piecewise constants $n^2 u$ have bounded local physical
difference quotients after cutoffs, since frame links are
$1+O(n^{-1})$. Their multilinear interpolants are bounded in
$H^1$ and differ from them by $O(n^{-1})$ in $L^2$. Compactness
on finitely many charts gives three orthonormal strong limits
with the specified transitions.

To identify the limits, sample a smooth test by
$J_n f=n^{-2}f|_{\rm grid}$ in those frames. Then
$$
     nD_P^\dagger J_n f
        =-\rho_M J_n\not\nabla f+O_f(n^{-1}).                      \tag{8}
$$
Indeed the constant and first Fourier moments are precisely the
value and $1/i$ times the derivative at zero in (6) for the
adjoint symbol. Along a transported path, covariant Taylor
expansion has first-order increment the displacement contracted
with $\nabla f/n$ and remainder $O_f((1+\text{length})^2/n^2)$
before sampling normalization. This follows by telescoping the
edge expansions and comparing transported first derivatives
with their starting values. The charged links here are exact
edge transports, including transitions. The common second moments
pay the error in Hilbert norm and the projection correction
above costs $O_f(n^{-2})$ before multiplication by $n$.
Thus (8) is uniform even when $M$ increases without bound.
Duality and $\rho_M\ge1/4$ put all three limits in the continuum
kernel. F/anchors §2 computes that kernel to have dimension two,
using the neutral AP gap and one ground spin per charged line
with $|\operatorname{Pf}K|=1$. This contradicts orthonormality.

## 3. Site columns and stationary displacement

Permit a link ball of radius $n^{-4}$ about $Q$, and write $P$
now for the band at the perturbed links. For the stationary
statement assume the good threshold admits this ball and read
all local curvatures with the corrected signs. Let
$C_s=(1-P)G_sP$ be the actual stationary graph on these good
links as in A/occupied_stationary 64–81,149–165. Then
$\|C_s\|\le C_L n^{-2}$. Indeed each row has at least one
curvature, each local plaquette costs $O(n^{-2})$, and any
full-period row costs $O_L(e^{-c_L n})$ with bounded compact
curvature coordinates. Use the same bound in both matrix sums.
The change of the band from $Q$ is $O(n^{-4})$ in these sums
by the uniform path moments and resolvent expansions. Denote
by $P'$ the orthogonal projection onto $(1+C_s)\operatorname{ran}P$.
This space is quaternionic at real arguments. Its projection
differs from $P_M(Q)$ by $O_L(n^{-2})$ in operator norm by
the graph formula. The rank is unchanged. The kernel lower
bound by rank and the singular-value perturbation estimate
thus give exactly one zero pair and gap $\ge c_0/(2n)$ above
it for $D_{P'}$. Also (7) still holds for $H_{P'}$ with the
same $\mathcal L$ and a larger constant.

Write $A^\dagger$ for adjoint and $A^+$ for Moore–Penrose
inverse here. The gap and (7) imply
$$
 H_{P'}^+\ \le\ C_L(H_{P'}+(C+1)n^{-2}1)^{-1}
           \ \le\ C_L(c\mathcal L+n^{-2}1)^{-1}.                   \tag{9}
$$
The first inequality is scalar spectral calculus, including
zero. The second uses order inversion. Every site diagonal on
the right is bounded uniformly. For $0<t<1$ use the contraction
bound on the heat operator, and for $t\ge1$ use
$C t^{-2}$ for the diagonal of $\exp[-t(c\mathcal L+n^{-2}1)]$
and integrate. This follows either from the absolute path
comparison with periodic scalar heat in A/plaquette_low_mode_count,
or by bounding its diagonal by
$C e^{-t/n^2}(n^{-4}+t^{-2})$ with the Fourier Gaussian sum.
All constants here are independent of $M,n$.

Let $Z_\pm$ be the chiral zero subspaces of $D_{P'}$ and put
$R_\pm=P_\pm\ominus Z_\pm$ in subspace notation. The reference
plane for exterior algebra is
$\mathcal F=R_+\oplus Z_-$. The graph $Y$ from $R_+$ to $R_-$
of the regular occupied summand is extended by zero elsewhere.
For compressed operators $Q_+=P_+P'P_+$ and
$Q_-=P_-(1-P')P_-$ on their respective chiralities,
$$
 H_{P'}=Q_+\oplus Q_-,\qquad
 Y^\dagger Y=Q_+^+-\operatorname{pr}_{R_+},\qquad
 YY^\dagger=Q_-^+-\operatorname{pr}_{R_-}.
$$
These follow on a mixed two-line block of A/occupied_words §2
by $Y=s/c$, $s^2+c^2=1$. Unit and null lines give zero.
Equation (9) now bounds both site column and site row Euclidean
norms of $Y$ by a constant, even though its operator norm can
be of order $n$. For the letter weight chosen before the delay,
one can take the site constant **independent of $L$**. To see this
apply (9) first at $Q$ with no stationary displacement. The
constants then use only the common band bounds and the fixed
28 fields. For the perturbed $P'$ it suffices to compare the
graphs on site vectors as follows.

Set $B=P_M(Q)$ and $K_0=H_B$, $K_1=H_{P'}$. For every vector $u$,
$$
 \langle u,K_0 u\rangle\le2\langle u,K_1 u\rangle
                     + O_L(n^{-4})\|u\|^2
$$
by the bound on the difference of the two Dirac operators.
Thus $K_1$ satisfies (7) with $c/2$ and a constant independent
of $L$ once $n$ is large at fixed $L$. The gap constant is
already common. Applying (9) again proves the assertion.
The absolute column sums of the **undressed** slot projections
$P,1-P$ are also bounded by a common constant by the same single
lattice strip and correction estimates. This is the projection
used to evaluate the regular log. The displaced projection $P'$
is used only to choose a frame for its ket.
