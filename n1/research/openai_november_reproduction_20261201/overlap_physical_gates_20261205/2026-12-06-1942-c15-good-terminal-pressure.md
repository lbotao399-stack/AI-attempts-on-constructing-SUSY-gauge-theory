# C15: curvature-cost terminal pressure and coherent flux box comparison

Work with the literal massless AP adjoint-overlap regulator, original capped Wilson–collar Haar law, and the full mixed-Weyl, all-color, covariantly transported ternary block averages, under the same positive terminal scalar tilt. At fixed ternary dictionary let \(A_U=D_U+\tau P_U\), \(B_U=\gamma_5 A_U\) Hermitian, \(\tau>0\) fixed, \(p_U=|\operatorname{Pf}(C A_U)|\). Use the **all-good** subset in the previously proved local cell capture criterion; there \(\Re A_U\succeq g I\), \(g>0\) independent of cutoff and volume. Let \(U=0\) denote the true free AP identity reference, with \(p_0>0\). Define \(e_p=1-\operatorname{Re}\operatorname{Tr}(U_p)/2\), \(S=\sum_p e_p\), \(V=N^4\).

## Pointwise relative Pfaffian pressure
There are constants \(C,c>0\) independent of the cutoff such that on this all-good subset
\[
 \left|\log(p_U/p_0)\right|\le C S(U)+ C V e^{-cN}.
\]
No gap of the original massless *fine* operator is used. The gap is solely that of the original full mixed terminal on this subset. No statement for arbitrary sparse projections is made.

Indeed, \(p_U=\det(B_U^2)^{1/4}\). At a site \(x\), trace the diagonal of \(\log(B_U^2)-\log(B_0^2)\) over all spin and color; this diagonal trace is gauge invariant. In a nonwrapping coordinate-tree chart of radius \(c_1N\) about \(x\), move the scalar AP seam away by exact rephasing. Let \(\delta_e=\|\operatorname{Ad}U_e-I\|\) in that chart; set \(\delta_e\le2\) outside the chart. The usual coordinate path filling and unitary telescoping give, for every fixed decay rate \(u>0\) used below,
\[
 \sum_e e^{-u d(e,x)}\delta_e^2
 \le C_u\sum_p e^{-c_u d(p,x)}e_p+C_u e^{-c_u N}.
\]
Explicitly, adjacent paths fill by at most \(C(1+d(e,x))\) plaquettes in the chart, all within that order of distance from \(x\). Minkowski followed by Cauchy–Schwarz and \(\|\mathrm{Ad}U_p-I\|^2\le8 e_p\) gives the claim after summing polynomial-growth exponentially weighted shells.

Expand each real orthogonal adjoint link \(L_e=I+\ell_e+r_e\), with \(\ell_e=(L_e-L_e^T)/2\) traceless and \(r_e=-\tfrac12(L_e-I)^T(L_e-I)\). Each backward link has the transposed expansion. The finite-range Wilson kernel and the literal transported cell projection both split into a reference, a linear term with exactly one traceless color insertion, and a quadratic remainder. For \(P_U\) this follows by expanding bounded products along the fixed finite cell paths, retaining a single \(\ell_e\) insertion and bounding all other terms by sums of \(\delta_e^2\). For \(D_U-D_0\) use the exact second resolvent identity for the Hermitian Wilson sign integral:
\[
 R_U-R_0=-R_0\Delta R_0+R_0\Delta R_0\Delta R_U .
\]
Both actual endpoint Wilson kernels have the uniform cap gap. Their resolvents have exponential kernels bounded by \(C e^{-u d}/\sqrt{g_W^2+t^2}\), obtainable by exponential conjugation and the row Schur bound. Integrating the chains with two or three resolvents is convergent. Consequently \(B_U-B_0=B_1+B_{\ge2}\), where \(B_1\) is a sum of single traceless color insertions between free exponentially local factors and \(B_{\ge2}\) is bounded in anchored weighted chains by one locally squared-link term or two link perturbations. This is an exact endpoint expansion, not an assumption that a gauge interpolation remains gapped.

Likewise \(L_U-L_0=(B_U^2-B_0^2)\) has first term \(B_0B_1+B_1B_0\) and all remaining terms carry at least quadratic link deviations, since \(L_U=B_U^2\). Both \(L_U,L_0\) are exponentially local and at least \(g^2 I\). Thus \((L_U+t)^{-1}\) and \((L_0+t)^{-1}\) have exponential kernels bounded by \(C e^{-u'd}/(g^2+t)\) uniformly for \(t\ge0\). The exact log difference is \(\int_0^\infty[(L_0+t)^{-1}-(L_U+t)^{-1}]dt\). Expand its integrand to first order with the same second resolvent identity; powers two and three of \((g^2+t)^{-1}\) are integrable. The complete color trace of the anchored linear term vanishes separately for each \(\ell_e\), because all other factors are free color identities. In every retained anchored chain, its total path length controls the distance to each insertion (and hence a positive constant times their summed distances for the bounded number of kernels). Use \(\delta_e\delta_{e'}\le(\delta_e^2+\delta_{e'}^2)/2\) and move to a smaller exponential decay constant when summing remaining chain variables. This yields the local diagonal trace difference bounded by \(C\sum_p e^{-c d(p,x)}e_p+C e^{-cN}\). Summing over \(x\) proves the stated log-Pfaffian estimate. It is also an immediate pointwise sandwich of the all-good restricted **unnormalized** physical law between the same all-good pure gauge laws at \(\beta+C\) and \(\beta-C\), with factors \(p_0e^{\mp CVe^{-cN}}\) and the literal collar unchanged. Normalized inequalities must still compare their respective partition functions.

## Equal-Haar-volume coherent flux boxes

Let \(F\) be the admitted quantized uniform commuting fundamental flux in plane 12 of the preceding obstruction, with angle \(\theta\) small enough that a fixed small link box around it remains all-good. Then \(S(F)=V(1-\cos\theta)\); both \(F\) and the free identity are stationary for the *total* original Wilson action (the one-link staple orientations balance). Take right exponential balls \(\|\xi_e\|_{\mathrm{Lie}}\le\varepsilon\) independently at every link, centered about \(F\) or about the identity. Their product Haar volumes are exactly equal by invariance. For an arbitrary such perturbation, differentiate the path \(U_e(t)=U_e(0)e^{t\xi_e}\). The first derivative of \(S\) at zero vanishes, and each plaquette has second derivative bounded by \(C\varepsilon^2\) since it contains four unitary factors. Hence \( |S(U)-S(U(0))|\le C V\varepsilon^2\), also for the link box around nontrivial flux with large link gauge representatives. In both boxes all fundamental plaquettes are near identity. If the literal smooth central collar is written as a product of its positive near-identity factor \(w(U_p)\), then \(|\log[w(U_p)/w(I)]|\le C e_p\): its gradient vanishes at the identity by conjugation invariance and \(\mathfrak{su}_2\) has no invariant linear forms. Use the actual collar, not an altered law.

For the exact normalized positive terminal law, the two box probabilities have the ratio
\[
 \log\frac{\Pr(\mathrm{box}_\varepsilon(F))}{\Pr(\mathrm{box}_\varepsilon(0))}
 =
 -\beta V(1-\cos\theta)+O\!\left(V(1-\cos\theta)+(\beta+1)V\varepsilon^2+Ve^{-cN}\right).
\]
Indeed the true total partition cancels, common Haar volumes and the constants \(p_0,w(I)^{\#p}\) cancel, and all remaining integrands obey the just proved pointwise bounds throughout their boxes. Thus for \(\varepsilon\) proportional to \(\beta^{-1/2}\) and \(1-\cos\theta\) sufficiently larger than \(\beta^{-1}\), coherent flux link boxes are genuinely suppressed relative to corresponding flat boxes without the \(\exp(O(V\log\beta))\) loss of comparing against only a global partition lower bound. This compares one coherent box with an equal-volume box; neither a union over flux charts/gauge orbits, rough histories or bad cells, nor the ambient action second moment follows. No C15 gate or score change.
