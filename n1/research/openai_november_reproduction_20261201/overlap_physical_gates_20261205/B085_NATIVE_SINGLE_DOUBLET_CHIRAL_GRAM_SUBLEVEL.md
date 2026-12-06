# One-doublet Gram criterion under the original deflated Haar law — 05:42 UTC

Keep the literal branch \(M=D+W+\epsilon I\), \(\Re D=D^\dagger D\), \(W=L^\dagger L\ge0\), with actual \(\gamma_5\)-Hermiticity and commuting antiunitary \(J^2=-1\), \([J,\gamma_5]=0\). Use \(L=W^{1/2}\) algebraically; smooth transversality uses only an actually differentiable factor (a native positive-root/contact factor where available), not smoothness of an arbitrary square root at a zero. Fix one chiral \(J\)-invariant rank-two complex projection \(P\) on a true local native link chart, put \(Q=1-P\), and suppose \(A=QMQ\) is invertible throughout the chart. No uniform pivot is presumed on all exteriors.

Use \(B=PMQ,\ C=QMP\), and \(V=P-QA^{-1}C\) as a map from the \(P\)-space to the original space. The exact Schur effective matrix is \(S=PMP-BA^{-1}C\); \(QM V=0,\ PMV=S\), hence \(V^\dagger MV=S\). The Schur inherits both symmetries: \(S^\dagger=\gamma_{5,P}S\gamma_{5,P}\) and \(JS=SJ\). Because \(\gamma_{5,P}=\pm I\), it is Hermitian and Kramers degeneracy in complex dimension two forces \(S=sI_2\). With a fixed unit \(e\in P\) one has the literal, positive identity
\[
 s=\|DV e\|^2+\|LV e\|^2+\epsilon\|Ve\|^2.
\]
It is exact for nonnormal \(M\); no Schur expression for \(M^\dagger M\) is substituted. At \(\epsilon=0\) an exact zero has \(DV e=LV e=0\), so, whenever differentiable, \(d s=0\) and \(d^2s[t,t]=2\|d[(D,L)Ve][t]\|^2\). Thus linear transversality of a scalar chiral Schur coordinate at a zero cannot prove a native sublevel exponent. The correct transversality is in the vector of dressed constraints. When \(D,L,A^{-1}\) are real analytic and common basis charts are smooth, a rank \(d\) derivative of this vector is the Hessian rank of the scalar \(s\), not the rank of a signed linear lifting. If \(W=0\) and an exact isolated P-null doublet persists by symmetry on a chart, then this whole Gram vector vanishes at \(\epsilon=0\): the observation does not turn such a channel into a transverse chart. No particular topological sector is presumed to supply an isolated rank-two zero.

**Comparison to the exact ordered doublet and its Pfaffian-deleted weight.** Use the standard left and right triangular Schur factors, whose norms and inverse norms are bounded by \(1+\|BA^{-1}\|\) and \(1+\|A^{-1}C\|\). Let their product upper bound be \(C_{\rm piv}\). On \(s\le s_{\min}(A)\) the smallest genuine doublet singular value satisfies \(C_{\rm piv}^{-1}s\le \sigma_1(M)\le C_{\rm piv}s\). More generally, if \(\sigma_1(M)\le u<s_{\min}(A)/C_{\rm piv}\), the same inequality holds automatically (the least diagonal-block singular is then from \(S\)). Consequently
\[
 p_\epsilon=\sqrt{|\det M|}=s\sqrt{|\det A|},\qquad
 C_{\rm piv}^{-1}\sqrt{|\det A|}\le p_{\rm del}\le C_{\rm piv}\sqrt{|\det A|}.
\]
This is the original one-doublet deletion \(p_{\rm del}=p_\epsilon/\sigma_1\), not the Pfaffian weight of an independently changed donor. The restriction \(\epsilon>0\) keeps this quotient unambiguous.

**Native conditional test, including true mass constants.** On a selected finite-dimensional actual Haar chart with genuine unchanged exterior \(E\), split active real coordinates into \(y\in[-R,R]^d\) and spectators \(z\), with bounded Jacobian \(j_E(y,z)\). Suppose some \(d\) *real linear* components \(\phi\) of \((D,L)Ve\), with observation operator norm at most one, have derivative \(D_y\phi\) uniformly within \(b/2\) of an invertible square map with least singular value at least \(b\) on each such cube; the map may depend measurably on the spectators/exterior. Integrating the derivative along cube segments proves injectivity and co-Lipschitz \(b/2\), and the area formula gives the sublevel volume bound
\[
 \mathrm{vol}_y\{\sigma_1\le u\}\le C_d\, b^{-d}(C_{\rm piv}u)^{d/2}
\]
for \(u<\inf s_{\min}(A)/C_{\rm piv}\). The shift term \(\epsilon\|Ve\|^2\) only shrinks the sublevel; no Laurent parameter exchange is used. If the actual density factor is \(a_\epsilon\) as in the original anchor, put
\[
 H_E(z)=\sup_{y \text{ in cube}} \{a_\epsilon\,j_E(y,z)\sqrt{|\det A|}\}
\]
or use a verified stronger integrated domination. The native contribution to the original global \(F_\epsilon(u)\) is bounded by
\[
 \frac{C_d C_{\rm piv}^{1+d/2}u^{d/2}}{Z_\epsilon}\int b(E,z)^{-d} H_E(z)\,dz\,dE ,
\]
with uniform \(C_{\rm piv}\) shown for simplicity; keep it inside the same average if it varies. Coverings may cost the sum of these constants and the true noncovered pressure remains. For \(d>2\) the layer-cake inverse pressure is finite and bounded by \(C_d' r^{d/2-1}\) times this same coefficient on the permitted range \(0<u\le r\). Three independent real directions suffice for integrability; a verified full quaternionic component (four such real directions) gives a quadratic sublevel and linear depth gain. In contrast, a quadratic scalar model with only two real directions has \(F(u)\asymp u\) and log-divergent deflated pressure as \(\epsilon\downarrow0\), even with a bounded positive hard determinant and exact Kramers symmetry. This latter sharpness is a finite algebraic warning, not an example of the native measure.

This is an exact criterion on the actual same-chart link and source data; neither a uniform covered-chart derivative lower bound nor a same-normalizer bound on its weighted coefficient nor the noncovered contribution is certified here. In particular a conditional count of available geometric ports is insufficient. If a contact is not \(\gamma_5\)-Hermitian or lacks inherited Kramers symmetry, the scalar conclusion is not available; only the exact Schur energy identity survives. If the doublet concentration is nonchiral or the hard pivot loses its gap, a different fixed subspace or a larger Schur block is required.

### Obtaining the chiral pivot from a genuine isolated soft doublet

No chirality hypothesis is needed on the actual soft eigenvectors at the chart center. Suppose the literal selfadjoint \(H=\gamma_5M\) has an isolated eigenvalue \(\rho\) with Kramers eigenspace \(E\) of dimension two, \(0<|\rho|\le g/4\), and all its other eigenvalues have modulus at least \(g\). For \(\Pi_\pm=(1\pm\gamma_5)/2\), both compressions \(E\Pi_\pm E\) are Hermitian and Kramers invariant, hence scalar; choose the chirality with scalar \(\lambda\ge1/2\), and let \(P\) be the projection onto \(\Pi_\pm E\). Then \(P|_E\) has singulars \(\sqrt\lambda\), while \(P|_{E^\perp}\) has norm \(\sqrt{1-\lambda}\), because \(PEP=\lambda P\). The subspace \(Q\) is the graph \(x_h+Kx_h\) over \(E^\perp\), where \(K=-(P|_E)^{-1}P|_{E^\perp}\) and \(\|K\|\le1\). Pulling \(QHQ\) back to \(E^\perp\) gives \(H_h+\rho K^\dagger K\), with inverse norm at most \((g-|\rho|)^{-1}\) by its small-norm perturbation of \(H_h\). Undoing the graph adds factor at most \(2\), giving \(\|A^{-1}\|\le2/(g-|\rho|)\), since \(A=\gamma_{5,Q}QHQ\).

The very same graph used in the Gram estimate is \(V=H^{-1}P(PH^{-1}P)^{-1}\) on the \(P\)-space. The compressed inverse satisfies \(PH^{-1}P=(\lambda/\rho)P+R_P\) with \(\|R_P\|\le1/g\), whereas \(\|H^{-1}P\|\le\sqrt{\lambda}/|\rho|+1/g\). Thus \(\|V\|\le5\) and \(\|A^{-1}C\|\le5\). By \(\gamma_5\)-Hermiticity \(\|BA^{-1}\|=\|A^{-1}C\|\). The comparison cost \(C_{\rm piv}\) is therefore bounded by an absolute constant at such true isolated centers; a small native chart with \(P\) fixed retains these bounds up to constants by continuity. This does not give a cutoff-independent chart radius or show arbitrary physical fields have one isolated doublet, but it avoids presupposing an already chiral soft eigenstate. Fields with another close doublet are already amenable to the finite rank-paired tilt where its original weighted bound is supplied.

Exact replay: 313,628 Kramers-doubled, rational Schur-energy, pivot, and singular-comparison tests. These check algebra, not link transversality or the interacting measure.

### Exact infinitesimal compatibility test at a Gram zero

At \(\epsilon=0\) with \(x=Ve\) an exact zero and fixed \(P\), differentiating \(QMV=0\) in one genuine link tangent gives \(\dot x=-QA^{-1}Q(\dot D x+L^\dagger\dot L x)\), using \(Lx=0\) and \(P\dot x=0\). Thus the rank supplier can be checked through the explicit linearized native constraints
\[
 (\dot D x,\dot L x)-(D,L)QA^{-1}Q(\dot D x+L^\dagger\dot L x).
\]
A true tangent lies in its kernel exactly when there is a \(y\in Q\) with \(Dy=-\dot D x,\ Ly=-\dot L x\). The forward direction is immediate with \(y=\dot x\); in the reverse direction the two equations imply \(QMy=-Q\dot Mx\), hence \(y=\dot x\) by the actual hard pivot. This is a direct test with the real overlap link derivative and actual contact factor, rather than a first derivative of a zero scalar. In particular, if the bare null space and contact nullity can both be continued by the same tangent variation, that tangent cannot supply a Gram direction. A useful physical input would be at least three genuine native link tangents whose constraint classes are independent modulo \(\{(Dy,Ly):y\in Q\}\), together with quantitative norms and the original chart coverage.
