# Ward diagnostic: one positive local pressure profile for regular and index-four terms

This is a diagnostic of the literal overlap ensemble at its original AP clock, link background and regulator. It neither replaces the Ward source by an axial mass nor estimates a long-distance tail. Work at fixed finite cutoff before taking \(m\downarrow0\). Write \(D_m=mI+(1-m)D\), \(R=(1-D)^{1/2}\) by principal spectral calculus, and \(S_m=R D_m^{-1}R\). For \(m>0\) use the genuine positive-mass Pfaffian as baseline. Introduce real axial site parameters only for differentiation,
\[
 A(m,a)=C\left[D+R\left(mI+\sum_x a_x\gamma_5P_x\right)R\right],
 \qquad Z(m,a)=\int W(U)\operatorname{Pf} A(m,a)\,dU .
\]
The site projector \(P_x\) commutes with \(\gamma_5\) and \(C\); the transposition by \(C\) preserves \(R\) and \(\gamma_5P_x\) and makes \(A(m,a)\) skew. A fixed baseline Pfaffian convention is understood, so no absolute-value derivative at a signed crossing is taken. At \(a=0\) the matrix is exactly \(CD_m\); no measure or temporal boundary is switched.

Let \(j_x=\partial_{a_x}\log\operatorname{Pf} A(m,a)|_0=\tfrac12\operatorname{Tr}(S_m\gamma_5 P_x)\), and let \(\mathbb E_m\) use the actual baseline measure. Translating the axial source derivatives back to that baseline gives the identity
\[
 K_m(x,y):=\mathbb E_m\|P_x S_m P_y\|_{\rm HS}^2
 =2\mathbb E_m[j_x j_y]-2 Z_{a_x a_y}(m,0)/Z(m,0).
\]
Indeed \(S_m^\dagger=\gamma_5S_m\gamma_5\). Cyclicity gives \(\operatorname{Tr}(S_m\gamma_5P_xS_m\gamma_5P_y)=\operatorname{Tr}(S_m^\dagger P_x S_m P_y)\), so minus twice the pointwise log Pfaffian Hessian equals the Hilbert–Schmidt square. The product of first scores in the partition identity is essential; the pressure Hessian alone does not give \(K_m\).

In the standard normalized quartet conventions put \(r_j^2=|D|^2\) on each quartet. Its positive mass factor in the Pfaffian is \(w_j(m)=m^2+(1-m^2)r_j^2\), and \(|S_m|^2=(1-r_j^2)/w_j(m)\) on that quartet. This follows directly from overlap normality and \(D+D^\dagger=2D^\dagger D\). Thus the unnormalized positive profile is dominated pointwise by \(\operatorname{Pf}(CD_m)\operatorname{Tr}|S_m|^2\le 4\,(\text{number of quartets})\) for \(0<m\le1\), up to the same fixed normalization of \(C\). The bound follows by cancellation of one quartet factor per term; it also includes possible \(r_j=1\) sectors whose source factor vanishes. At fixed cutoff it supplies dominated convergence without any artificial gap. The limit gives exactly
\[
 Z(0,0)K_0(x,y)
 =\int_{\operatorname{corank}D=0}\!\! W\operatorname{Pf}(CD)\|P_xS_0P_y\|_{\rm HS}^2
 +\int_{\operatorname{corank}D=4}\!\! W p_{\rm red}\|P_x P_{\ker D} P_y\|_{\rm HS}^2 .
\]
Here \(p_{\rm red}=\lim_{m\downarrow0}m^{-2}\operatorname{Pf}(CD_m)\) on corank four. Higher corank has zero contribution because at least two exact vanishing quartet factors remain before the \(m^{-2}\) bound. \(Z(0,0)>0\) is the existing finite-cutoff massless normalization. The relative factors of two in the derivative identity follow from the Pfaffian, not determinant, derivative.

For the already separated original aligned Ward source, the regular insertions use \(S_0^\dagger S_0\) away from contact and the index-four insertions use \(P_{\ker D}^2=P_{\ker D}\). Applying Cauchy–Schwarz at the shared native intermediate site and to the union of the two nonnegative sectors gives the time-profile target. With \(k(v)=\sum_{x_{\rm sp}}K_0((v,x_{\rm sp}),0)\) and \(M=\sum_v k(v)\), the relevant convolution at each original sink \(t_s=t\pm1\) is bounded by
\[
 \sum_v\sqrt{k(v-t_s)k(v)}
 \le 2\sqrt{\,M\sum_{\operatorname{dist}(v,0)\ge\operatorname{dist}(t_s,0)/2}k(v)\,}.
\]
Distances are on the original time circle; no AP label or clock moved. This uses the triangle inequality to split into the two tails. The existing physical spatial-volume and aligned-source constants are retained, not improved by this identity. The profile is now one diagnostic for the two contributions, but its true long-distance tail, original slope sign, and any scored gate remain open.
