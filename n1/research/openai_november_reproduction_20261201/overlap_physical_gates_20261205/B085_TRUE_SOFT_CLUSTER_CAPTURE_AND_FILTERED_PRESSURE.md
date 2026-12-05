# B08.5: true terminal pivot is controlled by capture of a whole native soft cluster

Use the actual admitted AP overlap \(D\), original coarse map \(Q\) with \(QQ^\dagger=I\), and true terminal \(A=D+\alpha P\), \(P=Q^\dagger Q\), \(a=b\alpha\) in a fixed compact subinterval of \((0,\infty)\). This compares the literal pivot gap \(g=b\,\sigma_{\min}(A)\) to a geometry on the whole low spectral cluster, including its nonzero modes. It is a fieldwise criterion before any original marked-body average. The original \(p_A\) and the physical sources have not changed.

## Original pivot/tube comparison by a single accretive energy estimate

Fix \(0<h\le1\), and let \(E_h=\mathbf1_{[0,h/b]}(|D|)\), \(H_h=1-E_h\), \(U=Q|_{E_h}\) and \(V=Q|_{H_h}\). Write \(\mu_h=\sigma_{\min}(U)\) on the full cluster, with \(\mu_h=1\) if the cluster is empty. If the cluster has more dimensions than coarse rows, its \(\mu_h\) is zero by definition, not the minimum *nonzero* singular value. For the true normalized pivot,
\[
 c h^2\mu_h^2\le g,\qquad
 g\le h+a\mu_h\quad(E_h\ne0).
\]
The left inequality needs only the original exact GW energy and spectral projector, not a norm bound for the internal inverse of the soft cluster. For a normalized right singular vector \(u\) of \(A\), \(\Re A=D^\dagger D+\alpha P\) gives \(\|Qu\|\le\sqrt{g/a}\) and
\[
 \|H_h u\|\le {b\over h}\|Du\|
 \le {g+\sqrt{ag}\over h}.
\]
If \(E_h\ne0\), then \(\mu_h\|E_hu\|\le\|Qu\|+\|H_hu\|\). Using \(1\le\|E_hu\|+\|H_hu\|\), for \(g\le1\) this yields \(\mu_h\le C\sqrt g/h\); \(g>1\) is immediate. When \(E_h=0\), the same bound on \(H_hu=u\) gives \(g\ge c h^2\). The upper bound follows by inserting a unit minimizing coarse-capture vector in the actual soft cluster and using \(\|Du\|\le h/b\). These estimates also apply to canonical \(D_m=mI+(1-m)D\) by forming its own spectral cluster and noting \(\Re D_m=(D_m^\dagger D_m+mI)/(1+m)\succeq0\).

Thus in the unchanged normalized \(p_A\) law, for any fixed \(h\le1\),
\[
 \Pr_A(g<t)\le \Pr_A\!\left(E_h\ne0,\
                    \mu_h\le C h^{-1}\sqrt t\right),\qquad t<c h^2.
\]
This is stronger than demanding an upper bound for all original bare soft modes. Captured modes may be present, even at exact zero. It is neither a proof of the displayed angular-tail bound nor a reweighting to an auxiliary gauge law.

## Exact same-history Pfaffian with the whole cluster retained

The normal overlap and \(\Gamma\)-compatibility make \(E_h,H_h\) reducing, and \(D_H=D|_{H_h}\) is invertible. Define
\[
 M=I+\alpha V D_H^{-1}V^\dagger,\qquad
 L=D_E+\alpha U^\dagger M^{-1}U,\quad D_E=D|_{E_h}.
\]
The GW circle gives \(\Re M\succeq I\), \(\|M^{-1}\|\le1\), \(\|M\|\le1+a/h\). In these input spaces, direct coarse augmentation gives the exact native determinant
\[
 \det A=\det D_H\,\det M\,\det L .
\]
To see this, write the equations for \(u_E,u_H,y=Q u\), eliminate the hard equation \(u_H=D_H^{-1}(f_H-\alpha V^\dagger y)\), and use \(My=Uu_E+V D_H^{-1}f_H\). This triangular elimination does not invert any small eigenvalue inside \(E_h\). If \(\mu_h>0\), \(\Re L\succeq\alpha\mu_h^2(1+a/h)^{-2} I\). The physical Pfaffian is the nonnegative square root of this determinant modulus. To check its orientation nevertheless, add a compatible \(\epsilon I\) to \(A\), take the strictly accretive homotopy to a positive scalar anchor, and let \(\epsilon\downarrow0\); the separate factors need no physical sign assignments.

The hard/coarse determinant obeys \(1\le|\det M|\le (1+a/h)^{r_Q}\), \(r_Q=\operatorname{rank}Q\). At fixed physical terminal depth ratio \(N/b\), \(r_Q\) is cutoff independent. For fixed \(h>0\) it costs only a bounded factor in relative \(p_A\) integrals. At \(E_h=\varnothing\) interpret \(\det L=1\). At \(\mu_h=0\) keep \(\det L\), without replacing it by its accretive lower bound, since \(D_E\) can still support an invertible pivot.

This gives an explicit way to retain the real low cluster of the original body in an angular/mass estimate. The needed quantity remains the *actual* same-history low-cluster capture tail with the determinant weight above. Bare moderate Weyl counts or a frozen regular background do not supply it. No B08.5 closure or score increase.

## A cluster-only positive pressure comparison with no hard bulk factor

Define the field-adaptive estimating contact \(B_h=D+m_h E_h\) with \(m_h=(h+a)/b\). The actual \(E_h\) is gauge-covariant and charge/chiral compatible; \(B_h\) has a positive Pfaffian in the same orientation and coincides with the original bare \(D_H\) on every hard mode. Let \(d=\dim E_h\), \(r=\operatorname{rank}U\le r_Q\). In \(L=D_E+\alpha U^\dagger M^{-1}U\), the perturbation has rank at most \(r\), so at least \(d-r\) singular values are \(\le h/b\) by restricting the input to its kernel; all are \(\le (h+a)/b\). Every singular value of \(D_E+m_hI\) is at least \(m_h\) by accretivity. Therefore, on every original field,
\[
 {p_A\over p_{B_h}}
 \le (1+a/h)^{r_Q/2}\left({h\over h+a}\right)^{(d-r)/2}.
\]
On any chosen good set with \(\mu_h\ge\mu_*>0\) (or \(E_h=\varnothing\)), one also has \(d\le r_Q\), the hard \(M\) determinant is at least one, and the lower bound on \(\Re L\) gives
\[
 {p_A\over p_{B_h}}\ge c(h,\mu_*,a_\pm,r_Q)>0 .
\]
Indeed each denominator low singular value is at most \((2h+a)/b\). Both bounds are pointwise, including exact zeros of the original bare \(D\). On zero-body fields for \(A\) the numerator simply vanishes. Finite dimension and a gauge-covariant Borel projection suffice for the pressure diagnostic; no smoothness or locality claim is made about this hard spectral step.

Consequently, if the good set has normalized \(p_{B_h}\) mass at least \(s>0\), the true normalized \(p_A\) law is dominated by \(C_h/s\) times that estimating law. On \(\mu_h\le u\) it has the same upper with the \(d-r\) suppression retained inside the estimating-law expectation. This converts one possible route to bounding the **original** angular tail into a concrete normalized condition, not an assumed comparison of the two normalizers.

An all-mode canonical mass \(m\asymp b^{-1}\) would obscure this reduction even on free fields: \(|D_m|^2=m^2+(1-m^2)|D|^2\), and a positive density of free modes lie in a fixed interval of singular values strictly between zero and one. They contribute \(\log(p_m/p_0)\ge cVm^2\), which grows like \(N^2\) at the physical fixed \(N/b\). The finite-rank true free pivot changes \(p_A/p_0\) only by a bounded factor, since the free AP gap is \(c/N\). The cluster-only determinant above removes that particular hard volume artifact exactly. It does not establish a high probability of the chosen angular event under the new estimating weight.

The included 1,125 exact rational two-plane fixtures cover empty, partly captured, and over-rank clusters and replay the determinant, gap and cluster-only mass bounds. The cutoff-uniform statements are analytic.
