# Native flat all-sector microscopic mass avoidance

At the original flat adjoint AP pi seam, keep \(D_m=mI+(1-m)D\), \(P=Q_0^\dagger Q_0\) and the actual \(\tau=2/(b-1)\), with \(b\asymp n\). Let \(R\) be the eight charged covariantly constant spin modes. Then \(D R=D^\dagger R=0\), \(P|_R=1\), and \(R\) reduces \(D,P,\Gamma\). These are all bare zero modes by the exact free overlap symbol with the seam momentum shift. On the full complement, put \(U=\operatorname{Re}D=D^\dagger D\), \(K=D-U\). The GW circle gives \(0\le U\le1\); \(U\) commutes with \(\Gamma\), \(K\) is skew-adjoint and flips chirality. The free symbol has an isolated linear zero without doublers, so \(U|_{R^\perp}\succeq u_* I\) with \(u_*=c/n^2\), uniformly. This follows from the allowed zero-shifted charged or half-shifted neutral lattice momenta, each nonzero momentum at least \(\pi/n\) from the unique zero, and the compact-symbol lower bound away from zero.

Write \(t=1-m\), \(a=m+\tau\). For either sign, use \(\sigma H_m\) and its positive chirality space \(\Gamma=\sigma\) first. At eigenvalue \(a+s\), its complement has upper block \(m+tU_++\tau P_+-a-s\), lower block \(-B\) with \(B=2m+\tau+s+t U_-+\tau P_-\), and coupling \(t L\), with \(L\) the actual off-diagonal block of \(\sigma\Gamma K\). Use \(|s|<\tau/2\), so \(B\succ0\) on genuine positive microscopic masses. Its exact Schur complement is
\[
S(t,s)=tU_+-\tau(I-P_+)-sI+t^2 L B^{-1}L^\dagger.
\]
Neither the real terminal nor any coarse sector has been dropped. Differentiation yields
\[
-S_s= I+t^2 L B^{-2}L^\dagger,\qquad
S_t=U_++2t L B^{-1}L^\dagger+
t^2 L B^{-1}(2I-U_-)B^{-1}L^\dagger .
\]
Since \(2I-U_-\succeq I\), \(S_t\succeq u_*(-S_s)\). Thus all ordered eigenvalues of \(S(t,0)\) are strictly increasing (slope at least \(u_*\) in finite difference), each crossing zero at most once.

Fix any interval \(m\in[\eta_1/n^2,\eta_2/n^2]\) with fixed \(0<\eta_1<\eta_2\). The total crossing count in this interval, including multiplicity and both signs, is bounded uniformly in \(n\). To see this, for each sign the negative count of the original operator shifted by \(a\) equals the fixed dimension of its negative-chirality block plus the negative count of \(S(t,0)\), by block congruence. Strict monotonicity counts one unit per crossing; endpoints can be included by slightly expanding the interval, still at strictly positive mass. The shifted original operator is \(2\)-Lipschitz in \(t\), so only eigenvalues within \(O(n^{-2})\) of its threshold at the midpoint can change inertia. By the additive norm bound \(m+\tau\) to \(\sigma\Gamma D\) before the scalar threshold shift, the midpoint count is bounded by the number of bare modes with \(|D(p)|\le C/n\). This is \(O(1)\) because \(b\asymp n\), the zero is linear and unique, and the charged and neutral fine-grid spacings are \(2\pi/n\). This count concerns the full fine matrix, including every coarse sector.

Choose a point \(t_*\) a distance at least \(d=c'/n^2\) from all crossings of both signs and both interval endpoints (largest gap among a uniformly finite set). For \(0<|s|<u_*d/2\), follow rays \(s'(t)=u_*/2\). Along each such ray the displayed derivative is \(\succeq (u_*/2)I\). Consequently \(S(t_*-2|s|/u_*,0)\prec S(t_*,s)\prec S(t_*+2|s|/u_*,0)\) in the sense needed for strict ordering of eigenvalues (one comparison is additionally obtained by monotonicity in \(s\)). Both unshifted endpoints have the same inertia and are nonsingular. Min-max then makes \(S(t_*,s)\) nonsingular as well, so
\[
\operatorname{dist}\big(\{\pm(m_*+\tau)\},\operatorname{spec}(\Gamma[D_{m_*}+\tau P]|_{R^\perp})\big)\ \ge\ c'' n^{-4}.
\]
The mass can be selected on a predetermined grid of \(O(1)\) points of spacing of order \(n^{-2}\), with a sufficiently large constant in its count; at least one grid point has the same lower gap. This does not show isolation at every specified mass or at the eventual true local renormalized zero.

At the selected bona fide positive microscopic mass, the earlier two-band off-Cartan chart is now a perturbation of a **fully isolated eight-mode cluster**, including all cross-sector comparisons. Its hard-return calculation still applies because the available modes and actual terminal on each return are unchanged. Thus the two isolated Kramers doublets from the unequal quadratic radii can be placed in the full fine operator for sufficiently small deformation. The admissible deformation need not be at thermal scale. This is a flat-family spectral result, not a normalized collar sign, actual RG probability estimate or B08.5 gate closure.
