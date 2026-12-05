# B08.5: native nonflat fields with an order-one pure-unretained terminal reentry

December 5, 2026. This constructs genuine admitted AP overlap histories, not a small synthetic GW matrix, on which the pure-unretained \(h_\xi^F\) coefficient is of order \(b\). They are outside any \(O(b^{-1})\) compatible global flat cap, but have only a fixed number of defects; no ambient frequency or pressure lower bound is claimed. All pivots and root transports below are the original ones. Set \(b=3^j\), fix an odd terminal side \(M\ge3\) and let \(N=M b\). The estimates are uniform when \(\alpha b,\eta b\) stay in fixed positive compact intervals.

## Exact free native comparison at the antiperiodic top coarse momentum

Use the real AP seam, trivial gauge field and normalized original rooted block \(Q\). The free comparison uses a diagnostic \(E=I\) only as a reference for the nonflat fields below; it is not asserted that the natural trivial field itself is marked. Let \(P=Q^\dagger Q\) and \(F=I-P\). For the original source choose a normalized kinetic coarse vector \(\nu\) with zero spatial coarse momentum and \(k_4=\pi\), which is an allowed AP coarse momentum for odd \(M\). Its color/spin vectors can be any fixed normalized components. The spatial geometric sums select exactly zero fine spatial momentum. The temporal aliases are \(p_j=(\pi+2\pi j)/b\) in the fine principal interval and have true weights
\[
 w_j=\frac{\sin^2(\pi/2)}{b^2\sin^2(p_j/2)},\qquad \sum_jw_j=1.
\]
At the actual donor height \(\kappa=1/2\) in the native normalization the spatial-zero half-overlap symbol is
\(D_0(p)=(1-\cos p+i\gamma_4\sin p)/2\), and \(D_0^{-1}(p)=I-i\gamma_4\cot(p/2)\).
The alias set is invariant under \(p\mapsto-p\) modulo the clock, with the same weights and opposite cotangents. Therefore \(QD_0^{-1}Q^\dagger=I\) on this relevant coarse Fourier block, and the original compressed action \(G_0=\alpha Q(D_0+\alpha P)^{-1}Q^\dagger\) equals \(\alpha/(1+\alpha)\to0\) there.

For the pure-unretained diagnostic, \(A_{F0}=D_0+\alpha P+\eta F=D_0+\eta I+(\alpha-\eta)P\). Pairing the same aliases shows \(\eta Q(D_0+\eta I)^{-1}Q^\dagger=f_b I\) on this block, where \(0\le f_b\le1\) and
\[
 f_b\ \ge\ 2\,w_{\pi/b}
       \frac{\eta\,[\eta+(1-\cos(\pi/b))/2]}
       {[\eta+(1-\cos(\pi/b))/2]^2+\sin^2(\pi/b)/4}
 \ \ge\ c_* >0 .
\]
All other real alias contributions are nonnegative, including the \(\pi\) self-alias if present. The last lower bound follows from \(w_{\pi/b}\to4/\pi^2\), \(\eta b\) bounded above and below, and the elementary sine scale; there is no continuum substitution in the form. By exact block Woodbury,
\[
 G_{F0}\nu=
 \frac{(\alpha/\eta) f_b}{1+(\alpha/\eta-1) f_b}\nu .
\]
The denominator is between \(\min(1,\alpha/\eta)\) and \(\max(1,\alpha/\eta)\) and is real. Thus \(\|(G_0-G_{F0})\nu\|\ge c>0\) at all sufficiently large \(b\) for the actual AP Fourier row. This is a many-alias contact effect, with no near-zero long toron.

## Actual admitted nonflat histories with the original guard \(E=I\)

In each \(b\)-cell choose one link crossing its \(+x_1\) boundary at the transverse center. Modify this link by \(e^{\delta X_B}\), where \(X_B\) is a fixed unit su(2) generator and \(0<\delta\ll1\) is fixed independent of \(b\). All other links remain identity. Distinct defect placements are separated by order \(b\). Each such link creates genuine adjacent plaquette chord of order \(\delta\) in the true neighborhood of the corresponding cell. The original threshold is \(c_0/b^2\); at large \(b\) every cell and therefore the original whole-cell guard is marked, so \(E=I\) exactly. The native root paths of \(Q\) stay inside their own cell and never traverse these boundary links; \(Q\) and \(P\) are exactly the free ones. The fine AP seam is unaffected. The plaquette cap and smooth collar are satisfied by taking fixed \(\delta\) small, not by any scaling to a flat field. At least one actual plaquette has chord bounded below independently of \(b\); therefore no gauge choice puts all links within \(C/b\) of any flat connection for a fixed \(C\). One may use distinct noncommuting generators on two defect links; framed plaquettes based at a common vertex via links avoiding all defects then do not commute.

Let \(\mathcal R\) be the finite set of defect-link incident sites, of size \(O(M^4)\). If \(W=e^{a\,d(\cdot,\mathcal R)}\) for fixed sufficiently small \(a>0\), the true overlap difference \(\Delta D=D-D_0\) satisfies
\[
 \|W\Delta D\|\le C_M\delta .
\]
Indeed the Hermitian Wilson donor difference is a finitely supported hopping perturbation \(\Delta H\) of norm \(O(\delta)\). The actual donor gap on the admitted configuration and the free gap are fixed positive constants. Use the convergent resolvent-difference identity for \(\operatorname{sgn}H-\operatorname{sgn}H_0\): the integrand on \(it\) is a product of \((H-it)^{-1}\), \(\Delta H\), and \((H_0-it)^{-1}\), with an overall sign immaterial for the norm. Conjugating the left resolvent by \(W\) changes the donor by \(O(a)\), since the position weight log is 1-Lipschitz and the native donor is finite-hop. Choose \(a\) below the uniform donor gap so the conjugated resolvent is \(O((1+|t|)^{-1})\), as is the right free resolvent. Since \(W\Delta H=\Delta H\) up to a fixed bounded factor on its support, the integral gives the claimed genuine weighted norm. This uses no assumption about a positive real part of the actual shift, moving gauge measure, or truncated sign approximation.

The inverse columns of \(D_0^{-1}\) and of \((D_0+\eta I)^{-1}\) are uniformly bounded in \(\ell^2\). For \(D_0^{-1}\) this is the normalized free 4D AP sum of \(O(|p|^{-2})\) near its only zero, with the exact AP gap \(\pi/N\), and bounded terms away; the grid count gives a uniform dyadic sum. For \(D_0+\eta I\) it also follows modewise from the normal overlap and nonnegative real part. The full-space compressed Woodbury corrections preserve this column bound: \(\alpha\|D_0^{-1}Q^\dagger\|\le C_M\), since \(\|D_0^{-1}\|\le C N\); the fine-to-coarse contact denominator is an inverse contraction. For \(T_{F0}=A_{F0}^{-1}\), the same argument uses \(|\alpha-\eta|\|(D_0+\eta I)^{-1}\|\le C\) and
\[
 \left\|[I+(\alpha-\eta)Q(D_0+\eta I)^{-1}Q^\dagger]^{-1}\right\|\le\max(1,\eta/\alpha).
\]
For \(\alpha\ge\eta\) the latter is accretivity. For \(\alpha<\eta\) use \(\|Q(D_0+\eta I)^{-1}Q^\dagger\|\le1/\eta\) and a geometric series. Thus both \(S_0=(D_0+\alpha P)^{-1}\) and \(T_{F0}\) have uniform sitewise inverse columns and global operator norm \(O_M(b)\).

Consequently \(\|S_0 W^{-1}\|_{\rm HS},\|T_{F0}W^{-1}\|_{\rm HS}\le C_M\): sum the uniform column squares against the exponentially decaying site weight, with a fixed finite defect count. It follows that \(\|S_0\Delta D\|,\|T_{F0}\Delta D\|\le C_M\delta\). Choose the fixed \(\delta\) so these are \(<1/2\). True original \(S\) and diagnostic \(T_F\) then have norm \(O_M(b)\) by Neumann expansion, and the same holds on the interpolation of the regular pivots, keeping the original positive Pfaffian orientation from the free field. The actual contact identities imply
\[
 \|G-G_0\|+\|G_F-G_{F0}\|
 \le \alpha\|Q S_0\Delta D S Q^\dagger\|
     +\alpha\|Q T_{F0}\Delta D T_FQ^\dagger\|
 \le C_M \delta .
\]
Taking \(\delta>0\) fixed smaller than the free comparison's bound proves \(\|(G-G_F)\nu\|\ge c/2\) on these genuine admitted fields. Every condition persists on a strictly open positive-Haar-measure neighborhood at each fixed volume (one can choose the neighborhoods to keep uniform lower on the correction). No lower bound on the normalized measures of these neighborhoods is asserted.

## Consequence for the genuine ultrasoft right pressure

Use exactly the pure-unretained guard's right source \(v_F=F T_FQ^\dagger\nu\) and spectral split of the original \(D\), at any \(\xi=f(b)/b\) with \(f(b)\to\infty\), \(f(b)=o(b)\). The proved same-history hard part is \(O((b\xi)^{-1})\), so the nonzero correction just constructed must stay in
\(\alpha\eta QA^{-1}\mathbf1_{[0,\xi)}(|D|)v_F\).
The exact positive identity for that low residual gives a pointwise lower of order \(b\) for the original normalized first coefficient \(h_\xi^F\)'s *integrand* \(\operatorname{Re}\langle r_\xi,A^{-1}r_\xi\rangle/(2C b^2\|\nu\|^2)\), matching the deterministic \(O(b)\) upper. The assertion is for this literal canonical coarse kinetic row; it is not an assertion for every separate composite physical mark. This excludes a uniform-in-history \(o(b)\) route even away from the old compatible flat cap, but does not bound the true annealed/conditional coefficient without a genuine gauge-law prevalence or signed cancellation estimate. No B08.5 closure or score claim.


For the specific tested Fourier row the **signed real compression** is even stable to \(O_M(\delta/N)\), not just \(O_M(\delta)\). In the free adjoint solutions \(S_0^\dagger Q^\dagger\nu\), \(T_{F0}^\dagger Q^\dagger\nu\), the original additive Woodbury correction only multiplies the \(\pi\) coarse block by a uniformly bounded scalar, and the initial fine alias amplitudes have \(\sqrt{w_j}\le C/(1+|j|)\) under centered alias indices. Their modewise inverse norms are bounded by \(Cb/(1+|j|)\) in the true principal interval. Absolute summation over aliases therefore gives genuine pointwise \(O_M(b/\sqrt V)\) at every site. The weighted defect comparison above, with \(\|W^{-1}S_0^\dagger Q^\dagger\nu\|\) and its stable counterpart now \(O_M(b/\sqrt V)\), bounds each diagonal compressed correction by \(O_M(\delta b/\sqrt V)=O_M(\delta/N)\). Thus \(\operatorname{Re}\langle\nu,(G_F-G)\nu\rangle\ge c>0\) along the actual defect sequence, independent of additional smallness of \(\delta\) relative to the free contrast once the Neumann argument holds.

The accompanying exact finite-field verifier checks 95,144 AP alias, contact, actual boundary-edge cell-label, and general-twist recurrence identities for \(b\) as large as 2187. The analytic estimates supply positivity, actual overlap locality, and physical normalization, not field arithmetic alone.


## All fixed nonzero AP coarse time momenta at zero spatial momentum

The obstruction is not tied to the top coarse time momentum. In a fixed \(\gamma_4\) eigenspace let \(S\) denote the actual unit shift with \(D_0=(I-S)/2\) and \(S^b=z=e^{\pm ik_4}\), choosing the sign matching the eigenspace. Write \(q\) for the normalized constant cell vector. Directly on the one physical Floquet cell,
\[
 \langle q,S^r q\rangle= 1-r/b+zr/b,\quad 0\le r<b.
\]
For \(\rho=(1+2\eta)^{-1}\), \(e=\eta b\), and \(E_0=\rho^b\), summing the exact geometric resolvent series in each cell gives
\[
 f_b=\eta\langle q,(D_0+\eta I)^{-1}q\rangle
     =1-\frac{(1-z)(1-E_0)}{2e(1-zE_0)}.
\]
Equivalently, for \(z\ne1\),
\[
 \frac{f_b}{1-f_b}
 =e\,\frac{1+z}{1-z}+
   e\coth\!\big(\tfrac b2\log(1+2\eta)\big)-1 .
\]
The \(\eta\downarrow0\) limit of \(f_b/\eta\) gives \(C_0=1+b(1+z)/(1-z)\) exactly. The stable compressed contact is the same Möbius function \(w\mapsto\alpha w/(1+\alpha w)\) at
\[
 C_0+\Delta_b,\qquad
 \Delta_b=b\coth\!\big(\tfrac b2\log(1+2\eta)\big)-\eta^{-1}-1 .
\]
For \(\eta b\) in a fixed positive compact interval, \(\Delta_b/b\) approaches \(\coth e-1/e>0\) uniformly in \(e\). Thus the exact norm of the difference on every fixed nonzero allowed AP coarse temporal \(k_4\) at spatial zero is at least a positive constant depending on \(M\) and the contact interval, including the lowest \(\pi/M\). Indeed that difference is the norm of
\(\alpha\Delta_b/[(1+\alpha C_0)(1+\alpha(C_0+\Delta_b))]\).
The complex same-row defect comparison still changes it by \(O_M(\delta/N)\), using the same centered AP alias absolute sum; the fixed smallest \(k_4\) only changes the constants. Positivity of the real contrast was shown above for \(k_4=\pi\), and is not needed or asserted for all other clocks.
