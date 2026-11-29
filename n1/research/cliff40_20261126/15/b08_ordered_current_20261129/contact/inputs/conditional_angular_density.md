# A thermal Wilson low-band estimate at a fixed multiple of the squared bare coupling

Use the compact Wilson plaquette action $S_W=2\sum_{p,\,\mathrm{plaquettes}}(2-\operatorname{tr}_2 U_p)$, periodic gauge links, and the physical antiperiodic temporal spin seam. Let $J$ be any complex polynomial whose degree in the four quaternion entries of each single fundamental link is at most a fixed $d$. Whenever its absolute normalization is positive, use the probability proportional to $|J|e^{-S_W/g^2}$ times independent normalized link Haar measures. This includes the absolute adjoint Majorana vacuum Pfaffian and the complete fixed-degree source minors. If the absolute source normalization is zero its absolute integral already vanishes. Write $K=\operatorname{Re}D_W(0)$ for the covariant scalar form with the physical spin seam, namely one half of the sum of squared nearest-neighbor covariant differences.

**Theorem.** Section 4 gives an explicit number $c_d>0$ independent of the polynomial coefficients, the period $N$ and $g$. At every positive coupling $0<g\le1$ and period $N>2\lceil(c_dg^2)^{-1/2}\rceil+2$,

$$
\Pr_{|J|}\!\left(\lambda_{\min}(K)\le c_d g^2\right)
\ \le \min\{1,\,N^4\exp[-c_d^{-2}g^{-4}]\}.
$$

In particular, on $g_N^2=K_0/\log N$ with $K_0>0$ fixed, the right side is at most $N^4\exp[-(\log N)^2/(c_d^2 K_0^2)]$ for all sufficiently large $N$. This tends to zero faster than each inverse power of $N$. Refinement at fixed $g$ yields the separate finite-volume inequality above. The proof uses the original measure throughout.

## 1. A conditional Haar density on the two-sphere

Fix every link except one. Up to an additive constant its Wilson action is $-A\cdot q(U)$, where $q(U)$ is the unit quaternion and $|A|\le24$: each of six fundamental staples supplies a real linear functional of norm at most four. For any fixed unit Pauli vector $x$, the conditional law of $y=\operatorname{Ad}U\,x$ has density relative to uniform sphere probability bounded by

$$
M_d^{\rm ang}(g)=e\pi\,2^{d-1}(2d+1)^4(4+12/g)^2 .
$$

To prove it, fix $y_0$ and a quaternion $U_0$ with $\operatorname{Ad}U_0x=y_0$. Use two orthonormal Pauli tangent axes perpendicular to $y_0$. In their coordinates $z\in\mathbb R^2$ put

$$
V(z)=\frac{(1-|z|^2)\mathbf1+2\mathrm i(z_1\sigma_1+z_2\sigma_2)}
           {1+|z|^2}.
$$

Here the Pauli matrices refer to these two tangent axes. The map $z\mapsto\operatorname{Ad}V(z)y_0$ sends radial distance $v=|z|$ to polar angle $4\arctan v$, with an azimuth shift of a quarter turn. For $v<1$ it is one-to-one and its normalized sphere-area element is

$$
\frac{4(1-|z|^2)}{\pi(1+|z|^2)^3}\,d^2z .
$$

Put $r=(4+12/g)^{-1}$. On the disk $|z|\le\sqrt2r$ this density is at least $1/\pi$. As the pair of tangent axes rotates within its plane, $V(z)$ describes exactly the same disk of quaternions. Rotate the axes at this particular $U_0$ so the tangent part of $A\cdot q(V(z)U_0)$ is nonnegative on $z_1\ge0$. Right multiplication by $U_0$ is an orthogonal map of quaternions. Hence the action increase is at most $2|A||z|^2\le96r^2\le g^2$ on $[0,r]\times[-r,r]$.

After multiplication by $(1+|z|^2)^d$, the single-link polynomial at $V(z)U_0$ is a polynomial in $z_1,z_2$ of degree at most $2d$ in each. The tensor Legendre reproducing kernel at the endpoint $0$ of $[0,r]$ and the center of $[-r,r]$ has supremum at most $(2d+1)^4/(2r^2)$. This follows by summing $2j+1$ through $j=2d$ in each variable and applying $|P_j|\le1$. Taking absolute values in the exact reproducing identity and using $(1+|z|^2)^d\le2^d$ bounds

$$
|J(U_0)| e^{-S_W(U_0)/g^2}
\le \frac{e\,2^{d-1}(2d+1)^4}{r^2}
\int_{|z|\le\sqrt2r}|J(V(z)U_0)|
                 e^{-S_W(V(z)U_0)/g^2}\,d^2z .
$$

The enlarged disk is independent of the chosen favorable axes. Integrate this inequality over the normalized Haar probability on the fiber $\{U_0:\operatorname{Ad}U_0x=y_0\}$, a coset of the one-dimensional stabilizer of $x$. At each $z$ left multiplication by $V(z)$ sends this fiber measure to the normalized Haar measure of the corresponding fiber at $\operatorname{Ad}V(z)y_0$. Normalized Haar on $SU(2)$ disintegrates into uniform area on $S^2$ and these normalized conditional coset measures by invariance. Using the disk Jacobian proves the asserted density bound after division by the same conditional normalizer. For clarity, after the disk enlargement choose one common pair of axes for the ensuing fiber integral; a planar orthogonal change of variables inside the enlarged disk leaves its value unchanged. Exterior configurations with zero conditional normalizer have zero marginal mass. No lower bound on the polynomial at the Boltzmann maximum is assumed.

In particular every chord-radius-$v$ cap with $0\le v\le2$ has conditional probability at most $M_d^{\rm ang}(g)v^2/4$. Fixed left and right multiplications of the given link only rotate the input and output directions, so the same statement applies after fixing a tree gauge. The conditional estimate remains valid when fewer other links are specified, by averaging conditional probabilities.

## 2. A two-site-per-axis block and its rotation axes

Consider one $2^4$ vertex cube and its free-boundary internal covariant form. It has $32$ internal edges and $17$ non-tree chords. Conditional on the exterior and the $15$ tree links, trivialize the tree by fixed endpoint rotations. A temporal spin seam on this cube is an exact sign coboundary. The form in question is then the three-dimensional real color form, repeated for each spin. For general side $L$ the same path estimates imply that if its least eigenvalue is at most $t\le1/(900L^5)$, one unit color vector has movement at most $\delta=15L^{5/2}\sqrt t$ on every chord. Indeed a normalized eigenvector has maximum site norm at least $L^{-2}$. Each tree path to the root has at most $4(L-1)$ edges and the sum of squared edge errors is at most $2t$, giving deviation at most $\sqrt{8(L-1)t}$. The root norm is at least $1/(2L^2)$. For a chord, add the two endpoint-to-root bounds and that chord's error, then divide by the root norm to get the stated $\delta$. Hereafter $L=2$ and $\delta\le1/2$. [Underlying Wilson cube and Haar normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24/n1/research/stage35_followup_20261124/sources/conditional_density_and_full_sources.md)

For a rotation $R\in SO(3)$ let $\gamma=\|\mathbf1-R\|$. For an axis $n$ of that rotation and every unit vector $v$,

$$
|(\mathbf1-R)v|=\gamma\sqrt{1-(v\cdot n)^2}.
$$

Choose a chord of maximal $\gamma$. If $\gamma>0$, the common approximately invariant vector has distance at most $\sqrt2\delta/\gamma$ from one of the two choices of its axis. Thus every **other** chord moves that axis by at most $(1+\sqrt2)\delta<3\delta$. If all rotations are identity, any fixed direction works. A measurable choice of sign of the first axis suffices since movement is invariant under reversal.

Take the union over all $17$ possible chosen chords. Conditional on a specified chord value, the exterior and the tree, its axis is fixed. Discard the maximality condition, and apply the cap bound successively to the other $16$ chord links. Each event for another chord now depends on only that link, the tree and the fixed axis. There is no independence assumption in this conditional iteration. Uniformly in the exterior the block probability is at most

$$
17\left[\frac94 M_d^{\rm ang}(g)\,225\,2^5 t\right]^{16}.
$$

## 3. Localization and occupancy of rare blocks

Work on $0<g\le1$, and set $u=c_dg^2\le1$ and $R=\lceil u^{-1/2}\rceil$. Take $2R+2<N$, as holds eventually on the stated sequence. To localize a normalized vector of $K$-energy at most $u$, translate the scalar lattice function

$$
\prod_{\substack{i=1,\ldots,4\\\mathrm{coordinate\ axes}}}
(1-|x_i|/R)_+
$$

over all sites and normalize by its lattice $\ell^2$ norm so that the sum of squares of its translates is one at each site. On any positive edge the sum of squared differences of the translates equals $6/(2R^2+1)\le3/R^2$. This follows from the one-dimensional squared norm $(2R^2+1)/(3R)$ and squared-difference sum $2/R$. Expanding the edge energies, their localization excess is bounded by

$$
\frac12\sum_{\substack{(x,y)\\ \mathrm{positive\ edges}}}
\frac{3}{R^2}\,\frac{|\psi_x|^2+|\psi_y|^2}{2}
=\frac6{R^2}\|\psi\|_2^2 .
$$

The parallel transport and spin seam are unitary in each edge term. At least one translated and renormalized vector has energy at most $7u$ and support in a box of side $2R$ vertices. Lift that box to $\mathbb Z^4$ and extend this vector by zero. The ordinary scalar energy of its pointwise norm is bounded by its covariant energy, also across the boundary because of the zero extension.

For completeness, a nonnegative finitely supported function $v$ on $\mathbb Z^4$ satisfies $\|v\|_4^2\le(9/4)\sum_{i,x}|v(x+e_i)-v(x)|^2$. Indeed the discrete Loomis–Whitney inequality and telescoping in each coordinate give $\|f\|_{4/3}\le\prod_i\|\nabla_i f\|_1^{1/4}\le\sum_i\|\nabla_i f\|_1/4$. To see the first step, bound $|f(x)|$ by the full coordinate-line sum of absolute differences for each of the four coordinate lines. Multiply the four bounds to power $1/3$ and sum by the Loomis–Whitney form of Hölder. Apply this to $f=v^3$ and use $|a^3-b^3|\le(3/2)(a^2+b^2)|a-b|$ for $a,b\ge0$. In the edge Cauchy–Schwarz estimate the sum of $(a^2+b^2)^2$ is at most $16\|v\|_4^4$. This proves the stated constant. Thus the normalized localized spinor has $\||\psi|\|_4^2\le(63/2)u$.

The box is covered exactly by $R^4$ disjoint $2^4$ microboxes. Call a microbox rare if its least internal eigenvalue is at most $14u$. Summing the disjoint internal energies shows that nonrare boxes carry at most half the norm squared of the localized vector. If there are $s$ rare boxes, Cauchy–Schwarz gives

$$
\frac12\le (16s)^{1/2}\,\||\psi|\|_4^2,\qquad
s\ge\frac{1}{63504\,u^2}\ge \rho R^4,\qquad
\rho=1/1016064 .
$$

Here $R^4\le16/u^2$. This is a deterministic implication from the global low-energy event.

## 4. Choice of constants and application to source minors

Take the explicit constant

$$
c_d=\frac{2^{-254017}}
{(9/4)\,256\,(12\cdot2^{d-1})(2d+1)^4\,225\cdot2^5\cdot14}.
$$

Here $e\pi<12$, $(4+12/g)^2\le256/g^2$ for $0<g\le1$, and $14c_d\le1/(900\cdot2^5)$. Substitution in the last display of §2 with $t=14c_dg^2$ bounds the rare microbox probability by $17\,2^{-16\cdot254017}\le2^{-4/\rho}$. As $2^{-3}\le e^{-1}$, this is at most $\exp[-(1+\log2)/\rho]$. Step 2 then bounds each rare microbox probability even conditional on its entire exterior. Distinct microboxes use disjoint internal links. The probability that a prescribed collection is rare is bounded by the product of these constants by successive conditioning. Union over the subsets of the $R^4$ microboxes bounds the probability of at least $\rho R^4$ rare boxes by $e^{-R^4}$. Union over the $N^4$ possible localization centers proves the theorem, since $R^4\ge u^{-2}$.

For the absolute vacuum Pfaffian and any fixed finite list of full source minors use the maximum of their single-link degree bounds. On $|m|\le c_dg_N^2/2$, eventually $|m|+N^{-1/8}\le c_dg_N^2$. Outside the event of the theorem the Pfaffian has positive vacuum orientation all the way from zero to $m$ and the full singular spectrum exceeds $N^{-1/8}$. Applying the result both to the vacuum absolute weight and to each complete absolute minor permits the same rare-event absorption and finite-range high-inverse estimate for separated source clusters. For the vacuum this gives $0\le1-Z_m/Z_{\rm abs}(m)\le2N^4 e^{-1/(c_d^2g_N^4)}$. For fixed separated source clusters with at least one odd fermionic cluster, the normalized absolute integral of the complete minor is at most $C_PN^{-P}$ for each $P>0$: every Wick pairing has a crossing, the finite-range high polynomial vanishes across that separation, and its error absorbs the polynomial row norms and other factors of $N^{1/8}$. The integral over the good event bounds the total absolute source integral times its good-event source probability. These statements use the fixed source family, contact conventions and per-link degree specified in [the preceding Wilson source proof](../wilson_low_band/README.md). No lower bound on the signed inverse near a crossing is required. The calculation does not determine the critical Wilson mass coefficient.
