# A native compensated secant and matrix-valued noncontact profile test

Work in the original antiperiodic adjoint overlap ensemble at \(\beta=3\log N/\pi^2\), with \(M=D^\dagger D\) and squared physical mass floor \(x=3/(8N^2)\). Write \(M_x=xI+(1-x)M\). All gauge integrals use the original collar and the original opposite-Weyl separated normalization \(c_1\). The comparison concerns the positive index \(+4\) contribution. Let \(g_P(s,z)\) be the calibration-matched Poisson compensator and \(G(z)=\det g_P(M,z)^{1/4}\). The scalar hypotheses used here are \(g_P(0,z)=z\), \(g_P(1,z)=1\), monotonicity in \(z\), and
\[
 0\le g_P(s,\rho z)-s\le \rho (g_P(s,z)-s),\qquad 0<\rho<1 .
\]
For the calibrated mixture the last inequality is the scalar excess contraction, not a convexity claim about its determinant.

## A true fifth-gap test from the same two weights

The nonunit singular slots occur in quartets: nonreal GW-circle eigenvalues have conjugate chirality partners and each is quaternionically doubled. At zero, the chiral nullities are even and their difference in this sector is four, hence the total nullity is a positive multiple of four. Thus every extra exact quartet gives a further factor \(\rho\) to \(G(\rho x)/G(x)\). A nonzero spectator quartet of squared singular value \(s\in(0,1)\) instead gives the factor \(g_P(s,\rho x)/g_P(s,x)\); all other factors are at most one. With \(w=s/[x(1-s)]\), this ratio is \(\exp(\ell(w/\rho)-\ell(w))\), tends to \(\rho\) as \(w\downarrow0\), and is continuous. Therefore the pointwise threshold \(G(\rho x)/G(x)\ge\rho^2+\epsilon\), for fixed \(\epsilon>0\), implies minimal nullity and \(\sigma_5\ge a_{\rho,\epsilon}/N\). This uses continuity at zero and does not assume monotonicity of the ratio in the singular value. Unit spectator slots are harmless.

For any auxiliary floor \(z>0\) define the **unscaled cofactor lower**
\[
 L_{\rho,z}=\frac{[G(\rho z)-\rho^2 G(z)]_+}{\rho(1-\rho)z}.
\]
It vanishes identically at higher nullity, by the two exact zero factors. At minimal nullity write \(G(z)=z(p_{\rm red}+E_z)\), where \(p_{\rm red}\) is the product over the nonzero quartets. Expansion over subsets of excess factors gives \(0\le E_{\rho z}\le\rho E_z\), so \(0\le L_{\rho,z}\le p_{\rm red}\). At each fixed cutoff \(L_{\rho,z}\to p_{\rm red}\) as \(z\downarrow0\); this asserts no uniform choice of auxiliary floor. The detector cofactor floor \(z\) does not change the physical covariance floor \(x\).

## Recover the whole profile matrix certificate by a positive filter

For a fixed family of disjoint positive profile multipliers \(f_i\), put \(F=\sum_i f_i\le I\). All are real, so commute with the quaternionic structure. On minimal nullity let \(P\) be the protected projector of quaternionic rank two. Set \(S=(xM_x^{-1})^k\) for integer \(k\ge1\), \(b=\operatorname{Tr}_{\mathbb H}(S-P)\), and \(t=\operatorname{Tr}_{\mathbb H}(FS)\). The observable \(b=\operatorname{Tr}_{\mathbb H}S-2\) also exists on every \(+4\) field. For any positive \(T\) set
\[
 e_f(T)=\frac{(\operatorname{Tr}_{\mathbb H} fT)^2-
               \operatorname{Tr}_{\mathbb H}(fT fT)}2 .
\]
The real quaternionic trace is half the complex trace in this formula, and \(e_f(T)\) is the second elementary symmetric polynomial of \(f^{1/2}Tf^{1/2}\). On \(P\) it is precisely the determinant of the protected compression. Thus the exact ordered noncontact expression in pair-determinant normalization is \(e_F(P)-\sum_i e_{f_i}(P)\); this retains the full profile matrices.

For PSD \(B,C\), \(e_2(B+C)-e_2(B)=\operatorname{Tr}B\,\operatorname{Tr}C-\operatorname{Tr}(BC)+e_2(C)\) is nonnegative. In particular each \(e_f\) is monotone in \(T\). For \(F\), take \(B=F^{1/2}PF^{1/2}\), \(C=F^{1/2}(S-P)F^{1/2}\). Then \(d=\operatorname{Tr}C\le d_*=\min(b,t)\), \(\operatorname{Tr}B=t-d\), and the increase is at most \(td-d^2/2\le td_*-d_*^2/2\). Consequently
\[
 e_F(P)-\sum_i e_{f_i}(P)
 \ \ge\
 \left[e_F(S)-\sum_i e_{f_i}(S)-td_*+\tfrac12 d_*^2\right]_+ .
\]
The right side converges to the actual profile expression as \(k\to\infty\) at fixed cutoff. Unlike a bound involving only separate profile masses, it also detects distinct quaternionic columns in different cells. Under the positive pointwise secant margin at physical floor \(x\), \(b\le C N^4(1+c_{\rho,\epsilon})^{-k}\); \(k\) a sufficiently large constant times \(\log N\) makes it small there. Without a gap hypothesis use the observable \(b\) directly.

Multiplying the matrix certificate by \(L_{\rho,z}\), taking the maximum over any fixed finite list of auxiliary floors or retaining the stronger of this and a scalar profile certificate for the same profile, and integrating against the original gauge law gives a lower bound on the original separated numerator (up to its fixed positive normalizing constant). Higher-nullity configurations contribute zero to this lower because of the secant, irrespective of the profile estimate. Dividing by \(c_1\) needs no upper on total deleted-Pf pressure. The missing step is a positive cutoff-uniform bound on the resulting joint source-weighted integral relative to \(c_1\); neither a total pressure bound nor an eligible fifth-gap event alone supplies the matrix profile. No score or original gate changes.
