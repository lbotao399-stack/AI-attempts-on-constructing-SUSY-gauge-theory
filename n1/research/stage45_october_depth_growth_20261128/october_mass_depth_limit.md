# The exact conditional October mass coefficient converges with depth

Use the actual ratio-three October kernels at the identity terminal gauge field, the original fine Wilson exponent \(4S_W/g^2\), and the original normalized W5 Majorana maps. The gauge coefficients after removing \(g^{-2}\) lie in a fixed positive compact interval as in [PR 201][depth]. Let \(L=3^k\) and \(\alpha_k\) be the conditional scalar coefficient of [PR 194][mass] with positive W5 penalties. With uniform \(C\),
\[
 \left|\alpha_k-\alpha_*\right|\le C(1+k^2)3^{-k}
 \quad\hbox{for all effective pins }a>0.
 \tag{1}
\]
If each W5 penalty \(a_j\) is uniformly bounded away from zero as in PR 201, the rate improves to \(C(1+k^3)9^{-k}\). Here \(\alpha_*\) is the unconditioned transverse Gaussian Wilson coefficient in [PR 183][transverse]. This is a limit of true fixed-depth compact conditional coefficients. The gauge quotient and the actual fixed-path pin both enter the bound. The result concerns the scalar estimator at the identity terminal gauge field.

## 1. The one effective pin in the actual forest chart

Integrate all internal \(\psi_j\) of the normalized Gaussian errors. The exact W5 coisometries compose, their noises add with covariance \(a^{-1}C^{-1}\), and the result is the one effective pin with \(a=(\sum_{j<k}a_j^{-1})^{-1}\). In the nested forest chart all the W5 paths are identity. The resulting \(Q\) is the fixed \(L\)-cell average with coefficient \(L^{-2}\) at each fine site. This keeps the actual pin paths. Its favorable form uses the exact fine and coarse gauge fixing along these paths, which must also be reflected in the fine gauge covariance.

In the nonzero terminal Bloch fiber \(\xi\in[-\pi,\pi)^4\), let \(G_0=D_W(I,0)^{-1}\) on all its fine aliases, and \(G_a=(D_W(I,0)+aQ^\dagger Q)^{-1}\). Put
\[
 R_a(\xi)=(a^{-1}+QG_0Q^\dagger)^{-1}.
\]
The Woodbury formula is exact:
\[
 G_a-G_0=-G_0Q^\dagger R_a(\xi)QG_0 .
 \tag{2}
\]
The coefficient difference in the scalar bracket of the actual [conditional Hessian contraction][mass] comes only from replacing \(G_0\) by \(G_a\) in \(-D_1G_0D_1\), evaluated between globally constant fine spinors. The second-order Wilson term is identical. The real spin-color trace of the unpinned bracket is gauge invariant under a fine longitudinal angle shift, so the unpinned contraction \(\alpha_k(0)\) uses only the transverse fine covariance. This unpinned bracket is an auxiliary coefficient in each nonzero Bloch fiber. The uniform integrable bound below supplies the needed finite trace per cell.

## 2. The exact effective pin is small on almost all its Bloch fiber

In a normalized fine alias basis \(p=(\xi+2\pi n)/L\), the squared cell-average multiplier is
\[
 w_n(\xi)=\prod_{\mu=0}^3
 \frac{\sin^2(\xi_\mu/2)}{L^2\sin^2(p_\mu/2)},\qquad \sum_n w_n=1 .
 \tag{3}
\]
Use continuous values at zero. The free inverse has \(W(p)=\sum_\mu(1-\cos p_\mu)\), and can be written
\[
 QG_0Q^\dagger=\sigma(\xi)I-i\sum_\mu\gamma_\mu b_\mu(\xi),
 \qquad b_\mu=\sum_n
       w_n\frac{\sin p_\mu}{W(p)^2+\sum_\nu\sin^2p_\nu},
 \qquad \sigma\ge0 .
\]
This matrix is normal. In particular \(\|R_a\|\le (|b|^2+(a^{-1}+\sigma)^2)^{-1/2}\).

For \(0<\xi_\mu<\pi\), keep all other aliases fixed. In the coordinate \(\mu\), the Wilson denominator is \(2B(\cosh E-\cos p_\mu)\) where \(B=1+\sum_{\nu\ne\mu}(1-\cos p_\nu)>0\) and \(E\ge0\). After including the one-axis factor of (3), the sign-sensitive summand is a positive constant times
\[
       f(p)=\frac{\cot(p/2)}{\cosh E-\cos p}.
\]
It is odd and positive decreasing on \(0<p<\pi\). Since \(L\) is odd, pair \(p_j^+=(\xi_\mu+2\pi j)/L\) with the negative alias of magnitude \(p_j^-=(2\pi(j+1)-\xi_\mu)/L\), for \(j=0,\ldots,(L-3)/2\). Each difference is nonnegative and there is one remaining positive alias. Moreover
\[
 \frac{f(p_0^-)}{f(p_0^+)}
       \le \frac{\cot(p_0^-/2)}{\cot(p_0^+/2)}
       \le \frac{\xi_\mu}{2\pi-\xi_\mu}
\]
because \(x\cot x\) decreases on \(0<x<\pi/2\). The same sign rule holds after summing all remaining aliases. Keep the first difference with the other coordinates at their lowest aliases. All four low weights in (3) are bounded below by a fixed positive constant. The lowest-alias \(\sin p_\mu\) is bounded below by \(c\xi_\mu/L\), and its free denominator is at most \(C|\xi|^2/L^2\). Reflection gives the result also at negative \(\xi_\mu\). Thus
\[
 |b_\mu(\xi)|\ge
       cL\,\frac{|\xi_\mu|(\pi-|\xi_\mu|)}{|\xi|^2}
 \tag{4}
\]
for nonzero \(\xi\) in the cube, with the trivial boundary convention.

Let \(\mathcal S=\{0,\pm\pi\}^4\) and \(r=|\xi|\). For \(0<r\le1\) some coordinate has magnitude at least \(r/2\) and distance from \(\pi\) at least a positive constant. On the rest of the cube, the largest coordinate distance to \(\{0,\pm\pi\}\) is at least half the distance to \(\mathcal S\). Therefore
\[
 \|R_a(\xi)\|\le \frac{C}{L}
  \begin{cases}
    r,&0<r\le1,\\
    \operatorname{dist}(\xi,\mathcal S)^{-1},&r>1 .
  \end{cases}
 \tag{5}
\]
Only the finite set \(\mathcal S\) can make the second bound infinite. These points have zero weight in the thermodynamic Bloch trace. The estimate uses no bound on \(a\).

## 3. Keeping the exact longitudinal gauge chart in the source row

At level \(j\) split the forest-fixed angle into horizontal and gradient parts \(u_j=A_j^\perp+d_j\vartheta_j\), writing \(d_j\) for the lattice gradient on site functions and the curl on link arrays. Let \(\mathcal Q_j\) denote the actual prediction derivative before gauge fixing. The quotient decomposition of the exact joint quadratic energy is
\[
 \|d_0 A_0^\perp\|^2+
     \sum_{j<k}c_j\left(
     \|A_{j+1}^\perp-\bar{\mathcal Q}_j A_j^\perp\|^2
                 +\|y_j\|^2\right),\quad A_k^\perp=0 ,
 \tag{6}
\]
where \(\bar{\mathcal Q}_j=P^\perp_{j+1}\mathcal Q_j|_\perp\) and \(y_j=P^\parallel_{j+1}(u_{j+1}-\mathcal Q_j u_j)\). This is the actual change of variables of the [quadratic gauge conditioning][quotient]. To see the inverse, let \(y_j=d_{j+1}\tau_j\) and \(P^\parallel_{j+1}\mathcal Q_j A_j^\perp=d_{j+1}\eta_j\). Gauge covariance of the predictor gives the site-function relation
\[
 \vartheta_j(\mathrm{root}(x))=
  \vartheta_{j+1}(x)-\tau_j(x)-\eta_j(x).
 \tag{7}
\]
The finite tree path increment of \(\vartheta_j\) away from that root is minus the integral of \(A_j^\perp\) along the forest path, since \(u_j\) is zero on that path. Starting with \(\vartheta_k=0\) fixes every \(\vartheta_j\). There is no harmonic component inside a nonzero terminal fiber. The map is linear with constant Jacobian and the longitudinal \(y_j\) in (6) remain independent Gaussians with bounded covariance. In particular the correlated fine forest gradient is recovered, rather than integrated out of the observable.

The marginal covariance of every \(A_j^\perp\) is bounded by \(C(d_j^\dagger d_j)^{-1}\) on its transverse space, uniformly in depth and conditioning. Here and below covariance inequalities may be read fiberwise, and the inverse of the curl form is diagonal in fine Fourier variables with eigenvalues \(\widehat p^{-2}\). One proof uses the actual predictor quotient bounds \(\|\bar{\mathcal Q}_j\|\le1/3\) and \(\|d_{j+1}\bar{\mathcal Q}_j A\|\le\|d_j A\|\). Apply them along the history to give
\[
 \|d_j A_j^\perp\|\le
      \|d_0 A_0^\perp\|+
        C\sum_{\ell<j}3^{-(j-1-\ell)}
                 \|A_{\ell+1}^\perp-\bar{\mathcal Q}_\ell A_\ell^\perp\|.
\]
The right hand side is bounded by a uniform constant times the square root of the unconditioned truncated energy. Minimizing over the preceding history gives the covariance bound in the truncated marginal. Integrating normalized Gaussian future noises leaves that marginal unchanged before terminal conditioning. Gaussian covariance decreases on conditioning the terminal transverse output. These steps can all be done inside the larger terminal fiber. The one-step quotient inequalities follow from the actual centered predictor identity \(\mathcal Q_j=\overline T_j-d_{j+1}\bar h_j\), with \(\overline T_j\) the averaged thin link operator and \(\bar h_j\) the local derivative of the anchored minimizing frame. The centered weights have uniform residues modulo three. Jensen on straight lines and on plaquette rectangles gives exactly \(1/3\) and \(1\), respectively, as in [the exact predictor calculation][predictor].

The scalar \(\tau_j\) has covariance at most \(C/\widehat p^{\,2}\) at level \(j+1\) by the gradient inverse in (6). The scalar \(\eta_j\) has the same covariance upper bound. In more detail, \(\bar h_j\) has fixed finite support and bounded entries from the one-step minimizing frame Hessian. In the remaining averaged thin term, compute in a one-step coarse fiber \(p\). The low alias \(p/3\) has multiplier equal to a fixed scalar identity plus \(O(|p|)\) at the origin in midpoint coordinates. Its fine transverse projection maps to a coarse longitudinal scalar after applying the gradient inverse with bounded norm. Indeed the normalized fine and coarse gradient directions differ by \(O(|p|)\), and the extra factor \(O(|p|)\) cancels the gradient inverse \(O(|p|^{-1})\). Its input covariance is bounded by \(C/\widehat p^{\,2}\). The other aliases have a fixed one-step infrared gap near \(p=0\), and the scalar multiplier is at most \(C/|\widehat p|\). The estimate follows from the input covariance operator inequality, including when the conditioned covariance is not diagonal on the aliases.

For any level \(j\), write \(R=3^{k-j}\). In a terminal fiber, one site evaluation or any fixed one-level local row of a covariance dominated by \(C/\widehat p^{\,2}\) has variance
\[
        \frac{C}{R^4}\sum_n\widehat{((\xi+2\pi n)/R)}^{-2}
          \le C(1+r^{-2}) .
 \tag{8}
\]
The normalized alias coefficient at a fixed site is \(R^{-2}\) in modulus. The low alias is bounded by \(C/(R^2r^2)\) after the factor \(R^{-4}\), and the remaining sum is bounded because \(\sum_{0<|n|\le CR}|n|^{-2}\le C R^2\) in four dimensions. The same estimate holds at the adjacent scale for \(\tau_j,\eta_j\). The forest term in (7) has uniformly bounded path length at the level where it is evaluated, so it also obeys (8). Iterating (7) and applying the finite-sum Cauchy–Schwarz bound over all levels yields, at each fine site of a terminal cell, \(\mathbb E|\vartheta_0(x)|^2\le C k^2(1+r^{-2})\) in the fiber. Jensen in the \(L\)-cell then gives, for each fixed unit constant fine spin-color polarization \({\bf q}\),
\[
 L^{-4}\mathbb E\,\|Q X_{\vartheta_0}{\bf q}\|^2
   \le C k^2(1+r^{-2}) ,
 \tag{9}
\]
where \(X_{\vartheta_0}\) is the on-site adjoint infinitesimal gauge rotation. The normalization \(L^{-4}\) turns the squared coisometry output of \(Q\) into the squared arithmetic mean on a cell.

## 4. The volume-uniform pin error and full coefficient convergence

Write \(Z=QG_0D_1(u_0){\bf q}\). The linear vertex of the pure gauge field \(d_0\vartheta_0\) is \([X_{\vartheta_0},D_0]\) up to the gradient orientation convention, so \(G_0D_1(d_0\vartheta_0){\bf q}=\pm X_{\vartheta_0}{\bf q}\) in the nonzero fiber. Its bound is (9). For the transverse vertex, covariance is dominated by the free transverse operator at fine level. The free \(D_1(A_0^\perp){\bf q}\) multiplier is bounded because it uses nearest-neighbor hops and the incoming spinor is constant. The free inverse has norm at most \(C/|\widehat p|\). Hence this part contributes at most
\[
  L^{-4}\mathbb E\,
        \|QG_0D_1(A_0^\perp){\bf q}\|^2
        \le C L^{-4}\sum_n w_n(\xi)|\widehat p|^{-4}
        \le C r^{-4}.
 \tag{10}
\]
The fine Wilson scalar \(\widehat p^{\,2}/2\) and kinetic dispersion give the inverse bound throughout the Brillouin zone, including near the doubler points. The last bound uses \(\widehat p^2\ge c r^2/L^2\) for every alias in the terminal cube.

The left vector from (2) is \(QG_0^\dagger D_1(u_0)^\dagger{\bf q}\). It is the right vector with \(\gamma_5\) on both spin arguments, by \(\gamma_5\)-Hermiticity and the spin-scalar \(Q\). The sum of their square norms over an orthonormal spin-color basis is the same. The pin correction in the normalized scalar coefficient is therefore bounded by the integral of \(\|R_a\|\) times the sum of (9)–(10), up to a fixed normalization:
\[
 \left|\alpha_k-\alpha_k(0)\right|
 \le C\int\|R_a(\xi)\|
     \left(r^{-4}+k^2(1+r^{-2})\right)
                     \frac{d^4\xi}{(2\pi)^4}
 \le C(1+k^2)/L .
 \tag{11}
\]
The \(r^{-4}\) term is integrable because the pin norm vanishes like \(r/L\) at the origin. Away from zero the only possible inverse factors of (5) have an integrable first-order singularity at a finite set.

Finally, conditioning the unpinned fine transverse covariance removes a positive semidefinite matrix of rank at most nine in each fiber, corresponding to the three transverse terminal link polarizations in each of three colors. In the hard conditioning limit this is \(C_\xi^{1/2}\Pi_\xi C_\xi^{1/2}\), with \(\Pi_\xi\) of rank at most nine and \(\|C_\xi\|\le C L^2/r^2\). Finite positive gauge stiffness removes no more covariance. In the unpinned scalar bracket the transverse Wilson multiplier is bounded between \(I/3\) and \(2I/3\) with the original \(4S_W/g^2\) convention. The loss in the coefficient is therefore between zero and \(CL^{-4}\int L^2 r^{-2}\,d^4\xi= C L^{-2}\). This is the weak-pin comparison of [the oscillator calculation][weak-pin], and it also follows directly from the rank estimate and that bounded multiplier. Together with (11) it proves (1).

## 5. Exact spin parity improves the rate for bounded elementary pins

Assume \(a^{-1}=\sum_j a_j^{-1}\le Ck\). Split spin maps into even and odd parts under conjugation by \(\gamma_5\). The even part of the fine transverse first variation \(D_1(A_0^\perp){\bf q}\) vanishes. This even part is the Hermitian Wilson first variation, proportional to the fine lattice divergence of \(A_0^\perp\) on a constant incoming spinor, since the two adjacent derivative terms of each forward and backward shift come with opposite signs. The remaining kinetic vertex is odd. The longitudinal contribution to \(Z\) is the spin scalar in (9). Thus \(Z_o\), the odd part of \(Z\) as a map of the constant spin-color vector, uses only the scalar free inverse \(W/(W^2+\sum_\mu\sin^2p_\mu)\le1/2\) times the transverse kinetic vertex. This bound follows from \(W^2+\sum_\mu\sin^2p_\mu\ge2W\), by the sum of the single-axis identities and positive Wilson cross terms. Repeating the normalized alias calculation in (10) gives, also for the spin-color Hilbert–Schmidt norm,
\[
 L^{-4}\mathbb E\|Z_o\|_{\rm HS}^2\le C L^{-2}r^{-2},\qquad
 L^{-4}\mathbb E\|Z_e\|_{\rm HS}^2\le C\bigl(r^{-4}+k^2(1+r^{-2})\bigr).
\tag{12}
\]
Here \(Z_e\) includes the forest gradient and the potentially singular odd part of the free inverse times the odd kinetic vertex.

The even part of \(R_a\) is the scalar \((a^{-1}+\sigma)/[(a^{-1}+\sigma)^2+|b|^2]\). Since \(0\le\sigma\le1/2\) and \(a^{-1}\le Ck\), (4) bounds \(\|(R_a)_e\|\) by \(Ck L^{-2}r^2\) near zero and by \(Ck L^{-2}\operatorname{dist}(\xi,\mathcal S)^{-2}\) away. Its odd part obeys (5). In the spin trace of the Woodbury correction the left amplitude is \(\gamma_5 Z\gamma_5\). A product that is odd under \(\gamma_5\) has zero spin trace, so the even pin part pairs only \(Z_e\) with \(Z_e\) or \(Z_o\) with \(Z_o\). The odd pin part pairs only mixed amplitudes. For the even pin, (12) is integrable against its bound and contributes at most \(C(1+k^3)L^{-2}\). For the odd pin, Cauchy–Schwarz bounds the normalized mixed norm by \(C L^{-1}(r^{-3}+k r^{-1}\sqrt{1+r^{-2}})\). Multiplication by (5) and integration gives \(C(1+k)L^{-2}\). Both inverse distance powers are integrable off the origin in four dimensions. Hence \(|\alpha_k-\alpha_k(0)|\le C(1+k^3)L^{-2}\); adding the transverse loss proves the sharper rate.

For the original normalized growing-depth compact root of [PR 201][depth] with \(g_N^2=K_0/\log N\), take any compatible sequence \(k=k_N\to\infty\) with \(k_N\le c_0\log\log N\) for small enough \(c_0\). The exact transported scalar root then obeys
\[
 m_{k_N,N}
   =-\alpha_*g_N^2
     +O\!\left((1+k_N^3)9^{-k_N}g_N^2+
           e^{Ck_N}g_N^3+
           e^{Ck_N}e^{-e^{-Ck_N}N}\right)
   =-\alpha_*g_N^2+o(g_N^2).
\]
This yields the unconditioned transverse coefficient as a limit of the actual pinned conditional estimator. A Ward-scale remainder \(O(N^{-1})\), and the denominator on the original unconditioned shifted trajectory, are separate open estimates.

Run `OPENBLAS_NUM_THREADS=1 python3 -B verify_october_depth_alias.py` to replay the exact cell alias multipliers, the signed one-coordinate lower bounds near the origin and the exceptional corner set, the alias variance budgets, and the Woodbury pin at several positive strengths against the full direct Wilson inverse. The numerical replay supplements the uniform pairing and quotient arguments above.

[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/194
[depth]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201
[transverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/thermal_schur_mass.md
[quotient]: october_history_quadratic_conditioning.md
[predictor]: october_history_nonlinear_distributed_lift.md
[weak-pin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/200
