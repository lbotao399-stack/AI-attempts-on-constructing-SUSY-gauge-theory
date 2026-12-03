# Multipoint subtraction on all collision diagonals

Fix a finite ordered roster of the calibrated local clover–Majorana jet sources on [sequence (J1)](local_jet_sources.md). The following prescription gives, for every compact smooth multipoint test, absolute convergence to a rotation-covariant continuum distribution and a finite-cutoff arbitrary-rotation defect of order $a^2$. The counterterms are finite sums of original signed coefficients times jets of the test on pair diagonals. This prescription permits oversubtraction and assigns finite parts jointly to a specified roster. Compatibility with a prescribed system of local renormalized products, factorization at separated clusters, Ward contact identities and the interacting physical hierarchy remain open.

Let $s$ be the number of slots. For $s=1$ use the unmodified one-slot comparison in (J1). For the empty roster the reading is the constant $1$. For $s\ge2$ let $\sigma$ be the total engineering dimension, counting $3/2$ per gluino, $2$ per clover and $1$ per covariant derivative. For finite mixtures take the largest such dimension. Odd total gluino degree has zero reading by parity. Retain the original internal Wick subtractions and anisotropic mixing tensors of (J1).

## Finite equivariant jet subtraction

For $x=(x_1,\ldots,x_s)$ put $b=s^{-1}\sum_i x_i$, $y=(x_1-b,\ldots,x_s-b)$ in the Euclidean relative space $V=\{y:\sum_i y_i=0\}$, and $F(x)=f(b,y)$. Use a common lifted chart with its spin frame. For $P=(i,j)$ let $\Sigma_P=\{y:y_i=y_j\}$, $\Sigma=\bigcup_P\Sigma_P$, and $\pi_P:V\to\Sigma_P$ the orthogonal projection. This replaces $y_i,y_j$ by their midpoint and fixes all other slots. Set $d_P=|y_i-y_j|/\sqrt2$, $d=\min_P d_P$ and $J=\binom{s}{2}$. On $V\setminus\Sigma$ define
\[
 \delta=(\sum_P d_P^{-2})^{-1/2},\qquad
 w_P=\frac{\eta(d_P/\delta)}{\sum_Q\eta(d_Q/\delta)} .
\]
Choose a fixed smooth $0\le\eta\le1$, equal to one for arguments $\le\sqrt J$ and zero for arguments $\ge2\sqrt J$. Since $d/\sqrt J\le\delta\le d$, the denominator is at least one. Each selected anchor satisfies $|y-\pi_Py|=d_P\le2\sqrt J\,d$. The weights are smooth even at ties of positive pair distances.

Fix a physical collar length $l>0$ and a smooth $0\le\theta\le1$ that is one on $[0,1]$ and zero on $[4,\infty)$. Put $\chi=1-\prod_P(1-\theta(d_P^2/l^2))$. This is smooth everywhere, equals one for $d\le l$, and vanishes for $d\ge2l$. Choose integer $M\ge\lceil\sigma\rceil+2$. For $y\notin\Sigma$ define
\[
 \mathcal E_M f(b,y)=\chi(y)\sum_P w_P(y)
     \sum_{h=0}^M\frac{D_y^h f(b,\pi_Py)[(y-\pi_Py)^{\otimes h}]}{h!},
 \qquad \mathcal R_M f=f-\mathcal E_M f. \tag{U1}
\]
Set $\mathcal E_M f=f$ and $\mathcal R_M f=0$ on the entire union, including its intersections. Relative derivatives keep $b$ fixed. All position rotations and slot permutations permute the pair projections and weights. The full symmetric Taylor tensor transforms naturally. Thus (U1) commutes with the simultaneous physical Spin(4) action and with graded reordering when the roster and labels are permuted together. It also commutes with simultaneous translations. This finite version of a Whitney jet subtraction is already equivariant.

On the support of $\chi w_P$, the anchor displacement is at most $4\sqrt J\,l$. A nonzero jet requires $(b,\pi_P y)$ in the test support. Thus a fixed enlargement of the support in relative coordinates contains every subtraction; the center does not move. Take the orbit in a common compact ball and include a bounded guard for the local source stencils and angular difference stencil. The expanding (J1) torus contains it for sufficiently large $n$.

## Estimates at overlapping diagonals

For $j=1,2$ off $\Sigma$, $|D^j d_P|\le C_j d_P^{1-j}$. For $A=\sum_P d_P^{-2}$ one has $|D^j A|\le C_{s,j}d^{-2-j}$ and $d^{-2}\le A\le Jd^{-2}$. Hence $|D^j\delta|\le C_{s,j}d^{1-j}$. In a term where the pair cutoff or its derivatives contribute, $d_P\le2\sqrt J\,d$. Differentiating the ratio $d_P/\delta$, the cutoff, and the positive denominator gives $|D^j w_P|\le C_{s,j}d^{-j}$. Terms outside a given cutoff vanish, including its derivatives.

On $d\le l$ the residual is a weighted sum of Taylor remainders. Put $v_P=y-\pi_P y$. The remainder for this anchor is
\[
 \frac1{M!}\int_0^1(1-t)^M D_y^{M+1}f(b,\pi_P y+t v_P)
                   [v_P^{\otimes(M+1)}]\,dt .
\]
Each relative derivative hitting a $v_P$ loses at most one power of $d_P$. Derivatives hitting the evaluation point pass through a bounded linear map, including when the anchor moves. Center derivatives cost no distance powers. Combining this with the weight bounds proves for $j\le2$
\[
 \|D^j\mathcal R_M f(b,y)\|\le C_{H,M,s,l}\|F\|_{C^{M+3}}
                  \bar d^{M+1-j},\qquad \bar d=\min(1,d).
 \tag{U2}
\]
On $d\ge l$ ordinary smooth bounds suffice on the compact envelope. Original position derivatives are fixed linear combinations of relative and center derivatives.

## Signed coefficients and their support

Let $K_n(x)$ be the physically scaled original signed normalized tensor at the lattice tuple $x$, including its exact values at coincidences. Let $K_\infty$ be the continuum differentiated massless Wick tensor off $\Sigma$. Define
\[
 T_n^M(F)=a^{4s}\sum_x K_n(x)\cdot(\mathcal R_M f)(b,y),\qquad
 T_\infty^M(F)=\int_{x:\,y\notin\Sigma} K_\infty(x)\cdot
                      (\mathcal R_M f)(b,y)\,d^{4s}x. \tag{U3}
\]
The center and relative coordinates are used inside the test operation only. Both measures in (U3) use the original position coordinates. The center and the relative coordinates need not be independent grid points.

The exact difference from the raw finite reading consists of its $a^{4s}K_n(x)\cdot F(x)$ on tuples with $y\in\Sigma$, together with
\[
 a^{4s}K_n(x)\cdot\frac{\chi(y)w_P(y)}{h!}\,
 D_y^h f(b,\pi_P y)[(y-\pi_P y)^{\otimes h}],
 \qquad y\notin\Sigma,\ \ P=(i,j),\ \ 0\le h\le M, \tag{U4}
\]
summed over all the indicated indices. At fixed cutoff this is a finite linear combination of jets on the collision set. Equal evaluation points can be grouped. The input is a smooth physical test, so half-grid midpoints are permitted. If its compact support is disjoint from $\Sigma$, all these diagonal jets vanish and (U3) retains the original reading. The coefficients use the original gauge integration and signed Majorana normalization, including singular configurations. They can depend on all spectators and on the roster. Support on the union of diagonals alone gives no consistency with a local generating action, other finite parts, or insertion and removal of spectator fields.

## Uniform estimate and rotations

On a bounded compact envelope, whenever all lattice centers differ one has $\min_{i<j}|x_i-x_j|\ge a$. The estimates used for the [two-slot bounds (D4)](two_slot_extension.md) give
\[
 \|K_n(x)-K_\infty(x)\|
  \le C_H a^2\bar d^{-\sigma-2}+C_{H,B}a^B,\qquad
 \|D^j K_\infty(x)\|\le C_{H,j}\bar d^{-\sigma-j}\quad(j\le2). \tag{U5}
\]
Here $B$ is any fixed positive power. For the multipoint first inequality, expand the local Wick products and use the [marked signed comparison](mixed_clover_rosters.md). Each cross contraction of dimension $e$ has size at most $C_H\bar d^{-e}$ and error $C_H a^2\bar d^{-e-2}$ plus an arbitrarily high power of $a$: its own pair distance is at least $\sqrt2 d$ and at least $a$. The dimensions in each complete cross matching sum to $\sigma$. Telescoping the products gives the bound. Leftover internal covariances and conditional harmonic errors are smaller than every fixed power after physical scaling on (J1); every remaining factor has at most polynomial loss even at separation $a$. The signed comparison error obeys the same superpolynomial bound. The continuum derivative estimate follows by differentiating the finite products of homogeneous kernels. An empty product is one. The argument uses no singular continuum value at a coincident tuple.

Let $g_F=K_\infty\cdot\mathcal R_M f$ off $\Sigma$ and give it value zero on $\Sigma$. Equations (U2) and (U5) bound its derivatives through order two by $C\|F\|_{C^{M+3}}\bar d^{M+1-\sigma-j}$. With $M\ge\lceil\sigma\rceil+2$ these derivatives tend to zero at every point of the union and its intersections. The zero extension is $C^2$: at a collision point, $d$ is at most the Euclidean distance to that point, so the value and first derivative estimates give zero first difference quotients for the extended value and for the extended gradient. The Hessian is continuous, bounded by the same seminorm, and $g_F$ is compactly supported.

Replace the sampled signed integrand in (U3) by $g_F$. The two values vanish on coincident tuples. At any other sample the leading error is bounded by $C a^2\|F\|_{C^{M+3}}\bar d^{M-1-\sigma}$, hence by $C a^2\|F\|_{C^{M+3}}$. On the fixed enlarged envelope the sample count times $a^{4s}$ stays bounded. Finally integrate the first-order Taylor expansion of $g_F$ on each symmetric $4s$-dimensional cube centered at a sample. Its linear term integrates to zero and the uniform Hessian pays the error. Consequently
\[
 |T_n^M(F)-T_\infty^M(F)|\le
 C_{H,\mathrm{roster},M,l}a^2\|F\|_{C^{M+3}}. \tag{U6}
\]
The continuum integral in (U3) also has a bound by this seminorm and so defines a distribution. Equivariance of (U1) and covariance of its separated kernel give Spin(4) covariance and continuous simultaneous translation invariance. Applying (U6) to both test orientations proves the arbitrary-rotation defect $O_F(a^2)$ on the common orbit. Applying it to the full orbital-plus-spin generator $LF_u$ gives an $O_F(a^2)$ residual, since one differentiates the covariant continuum distribution. Finally $T_n^M$ has a uniform $C^{M+3}$ test seminorm on the compact envelope. For each fixed centered stencil order $q\ge1$, applying it to $(L_a^{(q)}-L)F_u$ costs $O_F(a^{2q})$ by Taylor expansion in this seminorm. All constants allow dependence on the fixed roster, orders, collar and support. This is a global multipoint distributional prescription on the free scaling sector; its physical contact normalization on an interacting hierarchy is unproved.

## Optional reading from lattice samples alone

(U4) uses exact jets of the supplied smooth physical test at pair midpoints. A realization using only site samples has the same rate. Take an integer $P_*\ge M+\lceil\sigma\rceil+2$. For an anchor $x_*$ in the original $4s$ coordinates let $k=\lfloor x_*/a\rfloor$ componentwise. Use its tensor-product Lagrange interpolation polynomial on $a(k+\{0,\ldots,P_*\}^{4s})$ and evaluate its derivatives at $x_*$. The relative directional jet in (U4) is an ambient directional derivative with direction $y-\pi_P y$ having zero slot sum, hence keeps $b$ fixed. Leave the raw samples and the exact diagonal values intact.

For $|\alpha|=h\le M$, the interpolation derivative weights have sum of absolute values at most $C_{s,P_*}a^{-h}$ uniformly for the fractional part of $x_*/a$ in the unit cube, by boundedness of the derivatives of finitely many cardinal polynomials. They reproduce the derivative of the degree-$P_*$ Taylor polynomial at $x_*$ since they reproduce every polynomial of total degree at most $P_*$. The sample remainder on their stencil is $O(a^{P_*+1}\|F\|_{C^{P_*+1}})$. Thus replacing a derivative costs $O(a^{P_*+1-h})$ in the corresponding seminorm, including for half-grid midpoints. The directional powers are bounded on the collar. On (J1) the raw signed tensor on the whole envelope, including exact and partial coincidences, is bounded by $C_H a^{-\sigma}$. Indeed all dimensionless cross, internal and on-site coordinate covariances are bounded by their finite Fourier absolute sums, using the uniform integrable $C/|q|$ bound for gluinos, bounded clover symbols, and bounded finite-difference multipliers. The marked comparison and internal subtractions in (J1) preserve this fixed-roster bound before physical rescaling. The bounded volume of samples now gives total implementation error $O_F(a^{P_*+1-M-\sigma})=O_F(a^3)$, uniformly on the rotated envelope. The enlarged interpolation stencil needs only an additional $O_{s,P_*}(a)$ chart guard.

In the exact jet version the correction is supported on $\Sigma$. At fixed $a$ the sample-only correction can test points in an $O_{s,P_*}(a)$ neighborhood of $\Sigma$; the same distributional limit and $O_F(a^2)$ rotation estimate follow from the implementation error. The finite interpolation need not commute with physical rotations.

The [exact midpoint checker](verify_multi_slot.py) evaluates an equal-distance triple, all slot permutations and a rational physical rotation, the order-five Taylor residual after subtracting through degree four, two simultaneously close pairs, a simultaneous double collision, and rational half-grid interpolation derivatives. These are finite controls of the formula, independent of the signed-kernel and uniform analytic estimates above.
