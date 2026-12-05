# Active B02: exact true cut reduction and a small-collar passive-block control

The actual B02 catalog explicitly requires spatial extents at least two and the **declared smooth positive-type plaquette factor** \(W_\beta=e^{(\beta/2)\operatorname{Tr}U}w(U)\), \(w=f*f\). The narrow \(1^3\times T\) calculations below are therefore controls only, even when all their plaquettes are inside the \(1/120\) collar. The last section gives a certified method on spatial extents at least two using the actual product without dropping the collar. No negative or positive full-B02 claim, and no score change.

## Exact Haar compression at primitive compact two cuts in the narrow geometry

Fix each half's spatial loops to fundamental Cartan rotations about axis \(e_3\), and choose the internal temporal links to be identity. At width one each spatial hop is on-site. Both crossing links remain arbitrary true Haar; orient both from negative-half to positive-half frame in the adjoint, using the inverse when the temporal stencil requires the other direction, and retain the bare AP sign at the oriented wrap. An internal time-space plaquette depends only on the nominated half field. At a cut the half trace for spatial loop angles \(\phi_-,\phi_+\) is
\[
 c_-c_+ + s_-s_+ u_j,\qquad
 c_\pm=\cos\phi_\pm,\ s_\pm=\sin\phi_\pm,\quad
 u_j=e_3^T\operatorname{Ad}(g_j)e_3.
\]
Multiple Cartan spatial loops produce multiple copies of this form with their own angles and common \(u_j\). The Wilson factor and the genuine smooth multiplier depend on the two \(u_j\)'s separately; none depends on relative azimuth. The two residual half-axis rotations act simultaneously at both cuts. Euler-decompose each true adjoint crossing rotation, use these half stabilizers to set the first cut azimuths to zero, and leave two genuine relative azimuths in the second cut:
\[
 O_0=R_y(\arccos u_0),\qquad
 O_1=R_z(\alpha) R_y(\arccos u_1) R_z(\gamma).
\]
For half-gauge invariant scalar matrix elements the quotient uses **independent uniform** \(u_0,u_1\in[-1,1]\) and \(\alpha,\gamma\in[0,2\pi)\) before their actual central weights. This follows from the product SO(3) Euler Haar formulas and the uniform difference of independent angles. It uses no factorization of the overlap operator. Indeed both relative angles generally are physical in a matrix element and must be integrated, not fixed at arbitrary holonomy. Fundamental center does not affect the adjoint operator nor these cut plaquette traces, because each cut link occurs with its inverse on a width-one time-space plaquette.

For a finite polynomial in the two adjoint rotations, integrate the two finite Laurent angle series by taking their constant coefficient. The resulting polynomial can be made even separately in \(\sin\theta_j\) by averaging each sign flip: for the second rotation absorb the flip into azimuth shifts by \(\pi\); for the first use simultaneous conjugation by \(R_z(\pi)\), which induces compensating shifts on the second. Thus it is a polynomial in \(u_0,u_1\) after replacing \(\sin^2\theta_j=1-u_j^2\). Both true crossing integrations reduce to scalar moments of the respective genuine smooth \(W_\beta\) factors on \([-1,1]\). For Wilson alone and one spatial loop this would be a constant times \(\partial_J^k(\sinh J/J)\); for the actual regulator the smooth \(w\) is **not dropped**. It can be enclosed by one more fixed scalar Haar reduction: writing \(f\) as a function of fundamental half-trace and \(u\) for the half-trace of its argument,
\[
 w(u)=\frac1\pi\int_{-1}^1\sqrt{1-t^2}\, f(t)
     \int_{-1}^1 f(ut+\sqrt{1-u^2}\sqrt{1-t^2}z)\,dz\,dt .
\]
This uses the quaternion scalar marginal of Haar and the uniform dot product on \(S^2\). The 1,296 exact algebra checks replay mixed moments of the two relative azimuths, verifying their required separate projections, not a four-dimensional Gram.

## The previously tempting unscaled negative is rejected

At width-one \(T=4\), \(\rho=r=1\), \(\beta=4\log4\), with fundamental one-loop angle profiles \(x=(1.2,0.2),y=(1.5,-0.1)\), exploratory full compact Wilson-only quadrature suggested a negative determinant in a passive two-hole mode with very sparse cut quadrature. Refining \(3\times 3\) polar nodes and \(4\times4\) azimuths (ratio \(1.375\)) to \(6\times6\) polar and \(8\times8\) azimuths gives ratio \(0.7856\); \(7\times7\), \(10\times10\) gives \(0.6430\). These are exploratory estimates, not a certified sign. In any event the profiles are strictly outside the actual collar already on an internal temporal plaquette: its holonomy among arbitrary temporal gauge orientations cannot reduce the conjugacy-class mismatch below \(2\sin(\big||\phi_1|-|\phi_2|\big|/2)\) for these pairs, far above \(1/120\). Thus disallowed half fields have zero actual weight and no informative actual-regulator Gram. No negative candidate is on record.

## Exact leading small-angle Gram with all collar factors and actual AP cuts

Now scale the two profiles to \(\varepsilon x,\varepsilon y\) for fixed real \(x,y\), at \(T=4,\rho=r=1\). On both halves there is one nontrivial Cartan spatial loop direction, the remaining loops and interior temporal links are identity. Every true cut value is admitted for sufficiently small \(\varepsilon\), uniformly in both rotations, because each fundamental plaquette deviation is \(O(\varepsilon)\) by the group triangle bound. Each genuine Wilson-collar cut factor tends to the same positive \(W_\beta(1)\) with error \(O(\varepsilon^2)\) by central smoothness, uniformly over the full true cut domain. Separable half-only positive factors can be divided out of the test matrix; the true \(Z_{\mathrm{phys}}>0\) is a separate common normalization.

Write sites \(t=-1,0,1,2\) and \(x_2,x_1,y_1,y_2\) as their signed angle amplitudes. Select the passive seam probe at positive \(t=2\), with omission of two spin-flavor axes in \(\gamma_0=-1\) and equal color summed. The primitive spin space is two identical \(2\times2\) Clifford blocks for \(\gamma_0,\gamma_1\); the charge/reflection convention pairs equal flavor. With only one spatial gamma direction, the overlap preserves flavor for all true cuts, hence every same-half contraction between the omitted two different spin flavors is exactly zero. The raw two-hole mixed determinant then sums precisely the squares of the real passive cross color block, with the ordered reflection sign canceled as in the even dual-complement derivation.

Let \(P=1-e_3e_3^T\) be the Cartan transverse color projector. With the actual unitary time-only \(X_0\) and arbitrary physical rotations \(O_0,O_1\) on both cuts, \(X=X_0+\varepsilon Y_1+\varepsilon^2Y_2+\cdots\), with \(Y_{2,t}=2a_t^2P\) (spin-preserving) and odd-order onsite terms spin-flipping. On \(X_0^\dagger X=I+\cdots\), the first-order generators \(X_0^\dagger Y_1\) and its adjoint exchange the same pairs of opposite-spin neighboring sites. Any even product of purely flipping terms has zero relative net temporal displacement. Terms contributing to the fourth coefficient that include exactly two flips and one spin-preserving \(Y_2\) have odd relative net displacement and cannot contribute to this \(T=4\) passive entry. A lone \(Y_4\) acts similarly. A pair \(Y_1,Y_3\) still uses the same pairing. Thus this passive entry vanishes to order two, all odd orders vanish by spin parity, and only the quadratic \(Y_2\) polar term contributes at order four. Expanding the binomial polar gives its two relevant pieces
\[
 -\frac18Y_2X_0^\dagger Y_2+
   \frac38X_0Y_2^\dagger X_0Y_2^\dagger X_0.
\]
For \(t_-=-1,t_+=2,\gamma_0=-1\), the one backward hop includes the actual AP minus and the other three-step hop goes through the first cut. Hence the genuine fourth coefficient of the massless overlap cross block (unit normalization of \(1+\operatorname{pol}X\)) is
\[
 Q_4(x,y;O_0,O_1)=-\frac12\left[x_2^2y_2^2 P O_1 P+3x_1^2 y_1^2 P O_0P\right].
\]
This is valid at arbitrary actual rotations of the two cuts. The canonical donor's \((1+\operatorname{pol}X)/2\) normalization multiplies a two-hole Gram by \(1/4\); it cannot change any sign, but this conversion is required for comparison.

The true cut-average leading squared norm is therefore exactly
\[
 \lim_{\varepsilon\to0}\varepsilon^{-8}G(x,y)
 =\frac13\left(x_2^4y_2^4+9x_1^4y_1^4\right)
\]
after the common leading positive \(W_\beta(1)\) cut factors are normalized out and using unit overlap normalization. This follows from independent Haar, \(\mathbb EO_i=0\), and \(\mathbb E\|P O_i P\|_F^2=4/3\). The limiting entire profile kernel has rank at most two and is positive semidefinite; two profiles whose vectors \((x_2^4,3x_1^4)\) are nonproportional give strict small-scale positive determinant. The 1,125 exact AP matrix coefficient checks verify zero orders and \(Q_4\) using formal integer polar recurrences with signed orthogonal cut fixtures. Higher coefficients in the leading feature-null family remain open; this does not establish all profile Gram positivity. In particular, no implication for spatial extents at least two follows from the on-site-Y argument.

## Canonical ≥2 geometry: exact collar-compatible compact certificate route

For actual spatial extents at least two, retain every cut link (non-Cartan compact links included) and the **entire** product of plaquette factors. Use the declared positive-type character coefficients \(w=\sum_j f_j^2\chi_j/d_j\). By \(\|\chi_j\|_\infty=d_j\) and character Parseval, the uniform tail after \(j\le J\) is at most
\[
 \sum_{j>J} f_j^2\le \lambda_{J+1/2}^{-2p}\|\Delta^p f\|_{L^2(SU(2))}^2
\]
for \(J\) a nonnegative half-integer, where \(\lambda_j>0\) are the chosen Laplacian Casimir eigenvalues for \(j>0\). The right side can be bounded from the explicitly smooth scalar f and one Haar variable: near its collar edge, powers of \(1/t\) from differentiating \(e^{-1/t}\) are bounded and square-integrable. Each truncated character is an exact Chebyshev polynomial in half-trace. Multiply this with a rigorously enclosed finite Wilson-exponential Taylor polynomial and the original donor overlap sign polynomial, using the true \(\|H\|\le13\) and \(H^2\ge1/2\) on the actual gauge support. For a bound off support one can choose a larger global stencil norm for the same polynomial, yielding bounded approximants on the entire compact integration domain and still uniform exponential sign error on the support. Ordered Pf/minor continuity propagates this error in a fixed finite test matrix. Telescope the full plaquette product to bound the uniform collar/Wilson approximation error over **all** cut link variables, including where the true collar vanishes. The approximate density need not be positive or impose the support itself, because the signed difference is enclosed in this explicit error and the true density is the target throughout. All resulting polynomial products have exact SU(2) quaternion Haar moments by the previous general enclosure. This is a finite and potentially costly certified algorithm for admissible width≥2 actual-cut Gram entries with both independent cut link sets, exact AP and ordered Pf. It does not assign a sign to any width≥2 Gram or make the narrow control canonical.