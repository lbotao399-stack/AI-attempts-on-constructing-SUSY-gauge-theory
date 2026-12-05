# True quartic jet with only the terminal hard overlap mark removed

Use the original AP overlap at one fixed field, \(D_m=m+(1-m)D\), \(0<m\le1/2\), and its original spectral split \(G=G_h+G_l\), \(G=D_m^{-1}\), \(G_h=GE_{\{|D|\ge\eta\}}\) and \(G_l=GE_{\{|D|<\eta\}}\). These two matrices are accretive and \(\Gamma\)-Hermitian; \(\|G_h\|\le2/\eta\), as in the hard terminal relative comparison. Let \(W=J^2\) be the actual strictly positive finite patch anchor, \(J\) real compatible and commuting with \(\Gamma\); \(Q\) is the actual fixed-rank norm-\(\le1\) terminal row of one chirality, satisfying the same quaternionic compatibility as its physical projection. \(t\ge0\) is the literal terminal strength (later \(t=\xi_b\)). No assertion is made for row mixtures that do not have this fixed chirality or original positive contact representation.

On the J channel set \(A_J=I+JGJ\). Freeze all true soft terms and vary only the Q involvement in the hard Gram. Define \(F_s=G_l+sG_h\), \(L_s=G_l+s^2G_h\), \(0\le s\le1\), and
\[
 A(s,t)=
 \begin{pmatrix}
 A_J & \sqrt t\,J F_s Q^\dagger\\
 \sqrt t\,Q F_s J & I+t\,Q L_s Q^\dagger
 \end{pmatrix},\qquad
 \mathcal T_s=Q[L_s-F_s J A_J^{-1}J F_s]Q^\dagger .
\]
This is exactly the full two-channel matrix with positive/soft attachment \((J,\sqrt t Q)^T\) and hard attachment \((J,s\sqrt t Q)^T\), not an independent replacement of the low data. Thus \(\Re A(s,t)\succeq I\). Its Schur determinant is \(\det A_J\,\det(I+t\mathcal T_s)\). Each \(\mathcal T_s\) is Hermitian on the chosen terminal chirality because \(G_l,G_h,A_J^{-1}\) are \(\Gamma\)-Hermitian, and compatible with the actual quaternionic structure. The signs here are those of the physical positive Pfaffian and plus-exponent contact, not a swapped Wick sign. At \(s=1\), Woodbury gives \(\mathcal T_1=Q(D_m+W)^{-1}Q^\dagger\), the original terminal matrix. At \(s=0\) only the terminal hard part has been removed; the deep J–Q and Q–Q entries and all original slow contact factors are unchanged.

## Schur vector and bounded hard derivative

For \(v\) in the terminal space put \(z_s=A_J^{-1}JF_sQ^\dagger v\) and use the **actual** Schur vector \(x=(-\sqrt t\,z_s,v)\). Then \(Ax=(0,(I+t\mathcal T_s)v)\). Comparing \(\Re\langle x,Ax\rangle\ge\|x\|^2\) gives
\[
 v^\dagger\mathcal T_s v\ge\|z_s\|^2
\]
for \(t>0\), hence also for its independent coefficient at \(t=0\). In particular the source spectra remain nonnegative. For unit \(v\), let \(a_s=v^\dagger\mathcal T_s v\), \(u=Q^\dagger v\). The true hard-attachment derivative is
\[
 \mathcal T_s'=Q[2sG_h-G_hJ A_J^{-1}J F_s-F_s J A_J^{-1}J G_h]Q^\dagger .
\]
The two last compressed quadratic forms are complex conjugates: reverse their order under adjoint and insert \(\Gamma\)'s, which cancel on the single chirality and through \(J\). Hence their magnitudes are at most \(\|u\|\|G_h\|\|J\|\|z_s\|\) each. Consequently
\[
 |a_s'|\le (4/\eta)(s+\|J\|\sqrt{a_s}),\qquad
 \left|\frac d{ds}\sqrt{1+a_s}\right|\le C_J/\eta .
\]
This differentiates only the hard terminal attachment while keeping \(D\), \(Q\), and the actual soft block fixed. It is NOT a formula for a variation of fine gauge links, in which actual \(D_{12}\), \(Q'\) and contact \(N'\) must also be included. At physical scale \(t\), the analogous estimate on \(\sqrt{1+t a_s}\) is \(O_J(\sqrt t/\eta)\) for \(0\le t\le1\) (use \(t s\) and \(\sqrt t \sqrt{t a_s}\) in the numerator).

For \(0<\eta\le1\) integrate the unscaled estimate to get \(\sqrt{a_1}\le\sqrt{a_0}+C/\eta\) and its reverse. Squaring using \(2xy\le\delta x^2+\delta^{-1}y^2\) gives the actual form inequalities
\[
 \mathcal T_1\preceq (1+\delta)\mathcal T_0+C_J(1+\delta^{-1})\eta^{-2}I
\]
and conversely. This requires no deep-mode lower bound nor \(\|G_l\|\) uniform bound.

## Coefficients and the same shell

By the exact Schur polynomial, the original rooted source Pfaffian at \(s=1\) is \(p_W\det_{\mathbb H}(I+t\mathcal T_1)\), where \(p_W=\operatorname{Pf}(C(D_m+W))\) in the existing positive charge normalization. Its raw quartic coefficient is exactly \(p_W e_2(\mathcal T_1)\); the matched comparator coefficient is \(p_W e_2(\mathcal T_0)\), a polynomial constructed using the same J anchor and soft source. This does not use any \(t\to\infty\) limit or coefficient extraction from a fixed-\(t\) relative estimate. Let \(a=\sqrt t/\eta\le1\), set \(\delta=a\) in the unscaled form inequality (the case \(t=0\) follows separately without weighting), and multiply by \(t\). Then
\[
 t\mathcal T_1\preceq(1+a)t\mathcal T_0+CaI
\]
and the reverse comparison. Quaternionic min-max of the nonnegative paired eigenvalues and the elementary symmetric polynomial yield
\[
 |e_2(t\mathcal T_1)-e_2(t\mathcal T_0)|
 \le C_{J,r}a\,[e_2(t\mathcal T_0)+e_1(t\mathcal T_0)+1].
\]
For the reverse estimate use the forward eigenvalues again to bound the new \(e_1,e_2\) factors by the corresponding lower-degree polynomials of \(t\mathcal T_0\). The constant is for fixed terminal rank.

The proof is valid on exact physical zero fibers as well. \(D_m+W\to D+W\) stays invertible fieldwise since \(W\succ0\) at finite cutoff, so \(p_W,\mathcal T_1\) are continuous. Each entry of \(\mathcal T_0(m)\) is rational in \(m\) with the **fixed original** hard/soft projectors; the form comparison to \(\mathcal T_1\) rules out any pole, hence gives a finite compatible and positive limit. Poised at \(m=0\), this holds as a true raw rooted source coefficient comparison at every field, not a quotient by a zero Pfaffian.

Integrate against the original gauge law over any actual shell \(\mathcal E\), using the original vacuum normalizer \(Z_0\). The error in the \(t^2\)-weighted quartic coefficient is bounded by \(Ca\,Z_0^{-1}\int_{\mathcal E}p_W\det_{\mathbb H}(I+t\mathcal T_0)\). A bounded literal source-contact spectator may be included, using its actual absolute coefficient in the same pressure bound (the rooted ancestry estimate supplies one such coefficient norm). This is an **absolute** coefficient error in a mixed-degree native shell budget, not a relative comparison to a standalone quartic integral or to a possibly cancelling Ward scalar. In particular the required lower-grade pressures and deep rooted source size are not yet proved. At fixed rank and actual \(t\asymp b^{-1}\), \(a\to0\) on the moderate \(\eta\gtrsim\beta^{-1/8}\) window. No score change or law modification.