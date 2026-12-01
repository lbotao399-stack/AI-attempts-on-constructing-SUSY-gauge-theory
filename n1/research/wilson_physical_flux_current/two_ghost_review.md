# Two original spinor variations and fixed-spacing transfer injectivity

Independent audit by OpenAI Codex.

## The ordered double Ward identity

Let $S$ be the original Wilson–Majorana action and $Q_\xi,Q_\zeta$ its divergence-free odd field variations (15) with two commuting antiperiodic spinor profiles. The [original finite Ward identity](../stage30_20261124/wilson/ward/current_and_ward.md) gives $\langle Q_\eta X\rangle=\langle(Q_\eta S)X\rangle$ with the displayed left ordering. Applying it to $Q_\zeta O$, then applying $Q_\zeta$ to $(Q_\xi S)O$, gives

$$
\langle Q_\xi Q_\zeta O\rangle
=\langle (Q_\zeta Q_\xi S)O\rangle-
 \langle (Q_\zeta S)(Q_\xi S)O\rangle .
$$

The minus sign uses the odd parity of $Q_\xi S$. Reversing the profiles and adding gives $\langle\{Q_\xi,Q_\zeta\}O\rangle=\langle(\{Q_\xi,Q_\zeta\}S)O\rangle$, since the two odd scalar action variations anticommute. Both derivations act on every occurrence of the original fields and leave the external profiles fixed. At fixed polynomial source degree and radius, the ordered double variations and both original action insertions are finite sums of the words in the [charged compression estimate](ward_compression_review.md), including coincident terms. The two lattice-site sums have polynomial size. This verifies the identities componentwise to arbitrary inverse-power accuracy along the stated logarithmic trajectory; identifying this anticommutator with a translation and gauge transformation requires another argument.

**Original-field sign test.** On a period-four lattice set $U_1(n)=\exp(i\pi n_2\sigma_3/2)$ and all other links to the identity. The four positively oriented $12$ leaves are each $-i\sigma_3$, so $F_{12}^3=2$ in the original generator $T_3=-i\sigma_3/2$. Set the gluinos to zero after differentiation. At a site $x$ take the invariant bilinear $O=\sum_{j\,\mathrm{color\ axes}}\lambda_1^j(x)\lambda_2^j(x)$. Choose the two profile values there as $\xi=-(\gamma^{12})^{-1}e_1$, $\zeta=-(\gamma^{12})^{-1}e_2$, with $e_1,e_2$ the first two spinor coordinate vectors. Then $Q_\xi\lambda^3=2e_1/g$ and $Q_\zeta\lambda^3=2e_2/g$. Every term with an undifferentiated gluino vanishes at the chosen configuration. The surviving two terms are

$$
(Q_\xi Q_\zeta O)|_{\lambda=0}
=(Q_\zeta\lambda_1^3)(Q_\xi\lambda_2^3)
 -(Q_\xi\lambda_1^3)(Q_\zeta\lambda_2^3)
=-4/g^2,\qquad
(Q_\zeta Q_\xi O)|_{\lambda=0}=4/g^2 .
$$

A Berezin-integral check of the action-product sign uses two Grassmann generators $\alpha,\eta$, action $S=m\alpha\eta$ with $m\ne0$, the left derivatives $Q_\xi=\partial_\alpha$, $Q_\zeta=\partial_\eta$, and $O=1+\alpha\eta$. Then $\langle\alpha\eta\rangle=-1/m$. The left side is $-1$, the first term on the right is $m-1$ and the subtracted action product has expectation $m$. This last example tests the algebraic integration signs only.

**Naive translation test.** On the same period take $U_1(n)=\exp(i\alpha_{n_2}\sigma_3)$ with $(\alpha_0,\alpha_1,\alpha_2,\alpha_3)=(0,0,\pi/2,0)$, all other links the identity and $\lambda=0$. Use profiles constant near the spatial plaquette. The original oriented path $(+1,+2,-1,-2)$ has matrix $U_1(n)U_1(n+e_2)^{-1}$, giving $(\mathbf1,-i\sigma_3,+i\sigma_3,\mathbf1)$ in cyclic order. Thus $f(n)=\tfrac12\operatorname{tr}U_{12}(n)=\cos(\alpha_{n_2+1}-\alpha_{n_2})$ has values $(1,0,0,1)$. At $n_2=0$ the plaquette itself is $\mathbf1$. The anticommutator of two odd derivations is an even first-order derivation. Its ordinary link tangent at this field takes values in the traceless tangent space of $SU(2)$, hence

$$
(\{Q_\xi,Q_\zeta\}f)(n)=0,\qquad
(\partial_2^c f)(n)=(0-1)/2=-1/2 .
$$

All other central differences vanish there. One may choose the two spinors with nonzero $\xi^T C\gamma_2\zeta$, since $C\gamma_2$ is invertible. A gauge transformation also annihilates $f$. This excludes direct off-shell equality to central translation on all gauge-invariant polynomials of the original Wilson regulator. On-shell identities, deformed translations and continuum closure require their own tests.

## Link reflection and the half transfer

Fix spacing, coupling and bare mass. First take zero temperature on each finite spatial torus. Write $\tau=\|T\|$ for the largest eigenvalue of the uncharged physical transfer, and consider its normalized top-eigenspace density. In a half-space word for link reflection $t\mapsto1-t$, every site and both endpoints of every marked link belong to $t\ge1$. The crossing slab is unmarked and in the uncharged sector. The complete earliest slice, including coincident gluinos, is a single coherent row with left factor $T^{1/2}$. Writing $A=T/\tau$, the resulting OS vector on the cut is $A^{1/2}y$. The norm of $y$ is bounded independently of spatial volume at these fixed parameters: each interior charged slab costs at most $\|T_s\|/\tau\le e^{C\beta}$ by zero-temperature static comparison, each coherent row has fixed operator bound, and the number of factors is fixed. For a degenerate highest eigenvalue use the Hilbert–Schmidt vector of the top projector divided by the square root of its rank.

Reflection gives the adjoint chain: reverse the order of the gluino factors, exchange the creation and annihilation rows with the original spin reflection, conjugate the coefficients and reverse the reflected oriented links and static tensors. In the joint normal-ordered coherent formula $c_{\rm L} F c_{\rm R}^{\dagger}$ the adjoint has the reversed order on each side. The earliest row and its reflection occupy distinct slices $1$ and $0$, so there is no common-slice contraction between the halves. With $E_A$ the spectral projection of $A$ the reflected vector therefore satisfies

$$
\|E_A([0,\delta]) A^{1/2}y\|^2\le\delta\|y\|^2
\qquad(0<\delta<1).
$$

On any common spatial subsequence on which all local polynomial reflected moments converge, the moments with additional integer unmarked time translates determine finite measures on $[0,1]$. The same upper bound passes first to the open neighborhood $[0,\delta)$ of zero by weak convergence and then to the atom at zero by taking $\delta\downarrow0$. Polarization and density give zero kernel on the reconstructed link-reflected Hilbert space. This concerns a fixed-spacing transfer; the constants may grow with $\beta$.

## Canonical time-zero rows

In spatially centered coordinates put $B_s=vF\otimes\mathbf1_s$, $K_s=K\otimes\mathbf1_s$ on a compatible static sector, $G_s=B_s^{1/2}K_s^{1/2}$ and $V_s=G_sG_s^\dagger/\tau$. The neutral version is $V=V_0$. A canonical time-zero coefficient mapping sector $s$ into the vacuum sector is denoted $A_{0s}$. It can also be the complete original joint coherent row at the earliest time. The gauged finite-span approximation needed here is

$$
A_{0s,k}=B_0^{1/2}D_{0s,k}B_s^{-1/2},
\qquad
\sup_{\rm volumes}\|A_{0s}-A_{0s,k}\|\longrightarrow0 .
$$

For a site CAR row the inverse conjugation by $F^{1/2}$ is the corresponding linear change of its creation and annihilation coefficients by the one-particle matrix $S^{-1/2}$ in the convention for columns; use its transpose on rows according to their order. The [canonical conjugation and bound (4)–(8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md) give a fixed compact positive spectral interval. The annihilation triangular factor, its adjoint and the number-preserving factor in the original Gaussian $F$ give $S$ as products of bounded nearest-neighbor matrices and the inverse of the positive spatial Wilson matrix. The latter has spectrum in $[1+m,7+m]$ in canonical variables. Uniform polynomial approximation of its inverse, and then of the desired half powers of $S$, yields finite spatial-path matrix polynomials. Replacing finitely many such row coefficients and conjugating forward costs at most a fixed constant times their one-particle norm error by the CAR. For the exact joint row the relative factors in the ordered coherent formula are themselves such bounded linear transforms. Products use a fixed number of factors and telescope. The gauge-link coefficients commute with $F$ and $v$. These constructions preserve gauge intertwiners and have volume-independent errors. There is no bound on the full many-body condition number in this argument.

For fixed $k$, $D_{0s,k}$ is a fixed-degree polynomial in matrix entries on a finite spatial edge set times bounded CAR matrices and static tensors. Let $P_j$ project to maximum doubled label $j$ on this set, in the input sector. Multiplication by the polynomial changes the individual labels by at most its degree. Unchanged kinetic factors outside the support cancel. For the others the Bessel ratios give $\lambda_l/\lambda_{l+1}\le1+2(l+2)/\beta$. Splitting the finitely many affected joint labels at fixed $j$ costs at most a polynomial in $1+j$, of degree depending on $k$ and the support. Hence $\|K_0^{-1/2}D_{0s,k}K_s^{1/2}P_j\|\le C_k(1+j)^{C_k}$. The intrinsic sector estimate (29) at infinite Schatten exponent gives $\|P_jG_s^\dagger/\sqrt\tau\|\le C\exp(-c u_j)$ for sufficiently large $j$; the finite static-sector norm ratio is included in $C$. The kinetic cost $u_j\ge c j\log(1+j/\beta)$ above a fixed multiple of $\beta$ makes the product summable. If the edge set is empty the CAR row commutes with $K$ and the estimate is immediate.

Inserting the polar unitary $U_0=(G_0G_0^\dagger)^{-1/2}G_0$ on its dense initial domain gives the bounded extension

$$
V^{-1/2}A_{0s,k}V_s
=U_0\big(K_0^{-1/2}D_{0s,k}K_s^{1/2}\big)
    G_s^\dagger/\sqrt\tau .
$$

Indeed the kinetic shell sum on the right converges in norm uniformly in volume. Multiplication by $V^{1/2}$ recovers $A_{0s,k}V_s$, proving both the domain statement and the normalization. If the word starts an open static leg on the slab $0\to1$, use precisely this rectangular formula; for a single neutral row and a ground vector $\Omega$ use $V\Omega=\Omega$. For a bounded continuation $y_s$ this yields

$$
\|E_V([0,\delta])A_{0s}V_s y_s\|
\le \big(\|A_{0s}-A_{0s,k}\|\,\|V_s\|+C_k\sqrt\delta\big)\|y_s\|.
$$

Taking the volume subsequence first, then $\delta\downarrow0$ at fixed $k$, then $k\to\infty$, removes the zero atom for every such canonical time-zero vector. This proves time-zero-inclusive injectivity when that reconstructed space is generated by these canonical row vectors with their Hilbert products. If instead an expectation is defined from a raw Grassmann word and its reflection both supported on the same fixed time plane, their product uses a joint coherent map. Identifying that site-reflected form with the Hilbert product of separately mapped rows is not justified by this result.
