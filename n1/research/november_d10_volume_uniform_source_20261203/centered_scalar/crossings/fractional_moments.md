# A common finite-cutoff moment range for the complete reweighted scalar

For fixed finite Wilson–Majorana cubic tori let $V=N^4$, $J$ be a set of $r$ links, and $dU_J$ normalized product fundamental Haar measure. The oriented Pfaffian $p=\operatorname{Pf}(CD_W)$ is real. Hold the other links fixed and suppose $M=\sup_{U_J}|p|>0$. The following bound works with the **same exponent** for every $r$, at the cost of an exponential constant. For $0<q<1/4$ set

$$I_s=\frac1{2\pi}\int_0^{2\pi}|\sin(t/2)|^{-s}dt
=\frac{\Gamma((1-s)/2)}{\sqrt\pi\,\Gamma(1-s/2)},\qquad K_q=2 I_{4q}.$$

Then

$$\int |p|^{-q}\,dU_J\le K_q^r M^{-q}.\tag{1}$$

This also holds for nonzero complex source coefficients with the same degree in each adjoint link. The native one-link Grassmann expansion gives degree at most two in each adjoint link, including in the original real Pfaffian. On any fundamental ray $U_*\exp(i t\boldsymbol n\cdot\boldsymbol\sigma)$, $0\le t\le\pi$, its modulus equals that of a polynomial $P(e^{2it})$ of degree at most four. In particular it is essential that the Wilson projector on the link has rank two and that exterior powers preserve the adjoint spin-one representation bound. [Pinned native degree calculation and circle parameterization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage45_wilson_local_sublevel_20261128/local_pfaffian_sublevels.md#L39-L82)

To prove (1), first suppose the reference value at $t=0$ is nonzero. If $z$ runs over the $k\le4$ roots of $P$ with multiplicity, write $\alpha=2t$ and factor

$$\left|\frac{P(1)}{P(e^{i\alpha})}\right|^q
 =\prod_z\left|\frac{1-z}{e^{i\alpha}-z}\right|^q.
$$

For $z=re^{i\theta}$ one has $|1-z|\le1+r$ and $|e^{i\alpha}-z|\ge(1+r)|\sin((\alpha-\theta)/2)|$, since the difference of the two squared expressions on the right and left of the latter inequality, taking left minus right, is $(1-r)^2\cos^2((\alpha-\theta)/2)$. With $k$ equal Hölder exponents the uniform $\alpha$ expectation of the product is bounded by $I_{kq}\le I_{4q}$. Constant polynomials obey the same bound. Fundamental Haar measure from $U_*$ has the extra density $2\sin^2(\alpha/2)\le2$ with respect to the uniform full circle in $\alpha$ and uniform axis. Thus the one-link Haar inverse moment is bounded by $K_q$ times the inverse $q$-th power at **any** chosen value of that link. The extended-valued bound also holds when the reference value vanishes. Iterating in the $r$ independent Haar coordinates by Tonelli, using the coordinates of a joint maximizer as the fixed references, proves (1). The nonzero Pfaffian at the identity thermal configuration ensures $M>0$ for the full set of links on the mass cap.

Take $J$ to be all $4V$ links, write $E(U)=\sum_P(1-\operatorname{Re}\operatorname{tr}U_P/2)\in[0,12V]$, and let $n$ be the full centered scalar numerator in `separated_scalar_absolute_obstruction.md`. Its coefficient is continuous with finite supremum. Hölder or the negative-power mean inequality gives $\int|p|\,dU\ge (\int|p|^{-q}\,dU)^{-1/q}\ge M K_q^{-4V/q}$. Therefore the **actual** absolute-reweighting variable satisfies

$$\mathbb E_{\mu_{\rm abs}}\left|\frac{n}{|p|}\right|^{1+q}
\le e^{12\beta V}K_q^{4V(1+1/q)}\left(\frac{\|n\|_\infty}{M}\right)^{1+q},\qquad 0<q<1/4.\tag{2}$$

The estimate uses the original positive Wilson gauge weight and its absolute-Pfaffian sampling measure solely to study this estimator; the physical covariance still has the signed partition in the denominator. The companion proof shows that its second absolute moment is infinite at each specified negative cap mass. Equations (1) and (2) give global finite moments strictly below order $5/4$ and above one. They make no assertion about the optimal global exponent between $5/4$ and 2. Their extensive constants do not yield a cutoff- or volume-uniform magnitude at any fixed physical time separation. For a compact set $J$ at fixed physical resolution, $r$ can itself grow with refinement. The single-link Pfaffian degree and the previously obtained many-link conditional estimate with exponent $1/(4r)$ have independent related proofs in the linked source.

The endpoint $q=1/4$ cannot follow from adjoint-link degree two alone. As a test of that hypothesis take the genuine one-link polynomial $P(U)=(1+\operatorname{tr}_{\rm adj}U)^2/16=\cos^4t$ in the fundamental polar coordinate $t$. On the orbit $t=\pi/2$ the Haar radial density $2\sin^2t/\pi$ is strictly positive, so $\int P^{-q}\,dU$ diverges exactly at and above $q=1/4$. For $q$ below the threshold this inverse moment equals $\Gamma((1-4q)/2)/(\sqrt\pi\,\Gamma(2-2q))>1$. On a product of $r$ independent links its $r$-th power is attained by the product polynomial of unit maximum. This explains why an exponent independent of $r$ and a bound independent of $r$ are different conclusions. The polynomial example calibrates the proof's degree hypothesis and does not assert that a Wilson vacuum realizes that worst case.
