# Uniform native B02 topology/action bound, including interface localization

Let the Hermitian Wilson sign kernel be \(H=\gamma_5 X\), with \(X=W-I+\sum_{\mu=1}^4\gamma_\mu S_\mu\), \(W=\sum_\mu(I-C_\mu)\), \(C_\mu=(T_\mu+T_\mu^*)/2\), \(S_\mu=(T_\mu-T_\mu^*)/2\), and actual parallel covariant shifts \(T_\mu\) including the scalar AP temporal seam. Assume the canonical admitted operator gap \(H^2\succeq g^2>0\). Put
\[
H^2=A+L,\qquad A=(W-I)^2-\sum_\mu S_\mu^2,\qquad
L=\sum_\mu\gamma_\mu[W,S_\mu]-\sum_{\mu<\nu}\gamma_\mu\gamma_\nu[S_\mu,S_\nu].
\]
All coefficients except explicit gammas act in site and adjoint-color space. The normalized partial spin trace of \(H^2\) is exactly \(A\), hence \(A\succeq g^2\) on the site–color space (extend it as identity on spin). Write \(G_0(t)=(A+t)^{-1}\), \(G(t)=(H^2+t)^{-1}\). The exact resolvent identity is
\[
G(t)=G_0(t)-G_0(t)LG_0(t)+G_0(t)LG_0(t)LG(t).
\]
For the overlap index \(I=-\frac12\operatorname{Tr}\operatorname{sgn}H\) up to overall convention, insert the spectral formula \(\operatorname{sgn}H=\pi^{-1}\int_0^\infty t^{-1/2}HG(t)\,dt\). The first two terms vanish after spin trace at every diagonal site: multiplication by \(H=\gamma_5 X\) leaves \(\gamma_5\) followed by at most three gamma matrices. For the remainder Schatten Cauchy–Schwarz yields
\[
|I|\le \frac{\|H\|\|L\|_{HS}^2}{2\pi}\int_0^\infty\frac{t^{-1/2}\,dt}{(g^2+t)^3}
=\frac{3\|H\|}{16g^5}\|L\|_{HS}^2.
\]
For fixed \(\mu\ne\nu\), every oriented shift commutator \([T_\mu^\epsilon,T_\nu^\delta]\), \(\epsilon,\delta=\pm1\), has site–color squared Hilbert–Schmidt norm \(E_{\mu\nu}=\sum_{p\parallel\mu\nu}\|I-\operatorname{Ad}U_p\|_F^2\): the two paths land on the same site, differ by precisely the transported plaquette, and their AP seam factors agree. This holds also for spatial extent two, counting oriented basepoints consistently. Cauchy–Schwarz of the four terms gives both \(\|[C_\mu,S_\nu]\|_{HS}^2\le E_{\mu\nu}\) and \(\|[S_\mu,S_\nu]\|_{HS}^2\le E_{\mu\nu}\). Since \([C_\mu,S_\mu]=0\), \(\sum_\nu\|[W,S_\nu]\|_{HS}^2\le6\sum_{\mu<\nu}E_{\mu\nu}\). Spin orthogonality of the one- and two-gamma factors yields \(\|L\|_{HS}^2\le28\sum E_{\mu\nu}\). For fundamental plaquette cost \(e_p=1-\operatorname{Re}\operatorname{Tr}_2 U_p/2\), \(\|I-\operatorname{Ad}U_p\|_F^2=8(2e_p-e_p^2)\le16e_p\). In this normalization:
\[
|I|\le\frac{84\|H\|}{g^5}\sum_p e_p,\qquad \|H\|\le11 .
\]
The bound is cutoff-independent and remains true when a nonzero-index defect occupies just one reflection interface and every link inside either strict half is identity.

A stronger local estimate follows without modifying gauge measure. Let \(q(x)=-\frac12\operatorname{tr}_{s,c}(\operatorname{sgn}H)(x,x)\). The spin-trace cancellation above holds at \(x\) before any site sum. The finite-range bounded kernels \(A,H^2\) have the same uniform gap; conjugate each by \(e^{a d(\cdot,y)}\) with sufficiently small fixed \(a>0\). The change is at most \(g^2/2\) in operator norm by the row/column sum estimate. Thus each resolvent block from \(y\) to \(z\) has norm at most \(2e^{-a d(y,z)}/(g^2+t)\), uniformly in \(t\). The factor \(H\) has finite range, and each entry of \(L\) is bounded by \(C\sum_{p\ {\rm near}\ y}\sqrt{e_p}\) within range two, by the same path identity. In the second-order diagonal product the weight on two curvature entries near \(y_1,y_2\) is at most \(C\exp[-a(d(x,y_1)+d(y_1,y_2)+d(y_2,x))]\). Use \(2\sqrt{e_{p_1}e_{p_2}}\le e_{p_1}+e_{p_2}\) and sum the other entry location after giving up a fixed fraction of each exponent. Bounded four-dimensional lattice ball growth and the same \(t\)-integral give
\[
|q(x)|\le C\sum_p e^{-c d(x,p)}e_p
\]
uniformly in geometry. Thus interface-supported action forces the index density to lie exponentially near those plaquettes in this precise deterministic sense. The prior actual fixed-action nonzero-index defect means the constant-in-volume action cost is the appropriate dimensional form. No native normalized probability estimate, signed mixed chirality integral or full reflection positivity follows without independent control of the actual tilted normalization and interface integration.