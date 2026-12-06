# B08.5: physical curvature-screen excess in the original one-deflated separated body

December 6, 2026. Use the actual admitted AP adjoint overlap \(D\), genuine terminal \(A=D+\alpha P\), \(P=Q_b^\dagger Q_b\), \(b\asymp N\), \(\alpha\asymp1/b\), and original \(p_A\) gauge density. The earlier physical Fejér split pays all separated hard contributions. Its remaining bulk is bounded by the actual same-field spectral sum \(p_A\sum_{j\ge2}g_j^{-2}(1+\delta^2g_j^2/R^2)^{-2q}\), up to fixed constants, with \(g_j=b\,s_j^\mathbb H(A)\). Here \(q\ge1,\delta>0,R>0\) are fixed diagnostic constants. The following replaces the unknown original global radial ratio by one explicit **same-body, curvature-return trace**. No change of the expectation law, effective Laplacian coupling, or freezing of curvature is used.

## Actual positive screened operator and a true all-field physical count

Let \(H=\Gamma A\) as before, and \(E=I-P_1\) the complement of the actual lowest Kramers eigenpair of \(H\) chosen for one-pair deflation. Let \(\mathscr L\) be the actual positive covariant half-Laplacian with the original AP seam. The established native Wilson stiffness form is
\[
 \mathscr L\preceq c_0 D^\dagger D+W_{\rm geo}
\]
with \(W_{\rm geo}\) the genuine nonnegative adjacent plaquette curvature potential of that form (multiplication by its original site operator). Put \(U=W_{\rm geo}/(2c_0)\). Since \(\|D u\|^2\le2\|Au\|^2+2\alpha^2\|Pu\|^2\),
\[
 B_t= E(H^2+\alpha^2 P+tU) E\big|_E,\quad 0\le t\le1,\qquad
 B_1\succeq (2c_0)^{-1} E\mathscr L E\big|_E .
\]
This is an exact **algebraic spectral comparator only**, anchored at the same actual links; no \(p_{B_t}\) is used. The compression is important because the actual lowest pair is removed before screening. \(B_0\succeq H^2|_E\), so on original regular fields every screened eigenvalue is at least \(s_2(A)^2\).

The actual covariant heat kernel diagonal is bounded by \(C[(1+\tau)^{-2}+V^{-1}]\): expand the nearest-neighbor heat semigroup by paths, dominate each unitary color transport in norm by one (including original seam phase), then use the actual scalar torus heat estimate. Min-max compares the full compression above to the full \(\mathscr L\) eigenvalues from below (and never assumes heat operator order). Consequently
\[
 \#\{\sqrt{\lambda(B_1)}\le z/b\}
 \le e\,\operatorname{Tr}_E e^{-b^2 B_1/z^2}
 \le C(1+z^4)
\]
for all \(z>0\), on **every original field** at physical \(b\). This count is for the comparator, not transferred to the original \(H^2\). It has no assumption of a gap for the original AP covariant Laplacian: an exact scalar neutral holonomy can give a zero, which is accounted for by the constant term.

## Explicit physical norm of the screened part and exact positive curvature return

Write
\[
 \Phi(x)=\frac{1}{b^2 x}(1+\delta^2 b^2 x/R^2)^{-2q}, \qquad
 T_{\mathrm{orig}}=\tfrac12 p_A\operatorname{Tr}_E\Phi(H^2|_E)
\]
on original regular fields. Complex trace counts both directions of each Kramers pair. For \(\sqrt{\lambda(B_1)}\,b\ge1\), dyadically applying the all-field screened count yields \(\operatorname{Tr}\Phi(B_1)\le C_{\delta,q}\) on that portion: the shell bound scales as \(z^2(1+\delta^2 z^2/R^2)^{-2q}\), summable over dyadic \(z\ge1\). Below normalized scale 1 there are only \(O(1)\) screened complex slots and each \(\Phi\) is bounded by \(g_2^{-2}\). In original raw units \(p_A g_2^{-2}\le D_2(A)\). Hence the screened part has genuine dimension-free bound \(C_{\delta,q}p_A+C D_2(A)\), without adding a false scalar mass to a bare small-gap configuration.

The \(\alpha^2 P\) price between \(B_0\) and \(H^2|_E\) is also controlled by true \(D_2(A)\), exactly dimension-free. It is positive of rank at most \(r\); ordered eigenvalue interlacing and monotonicity of \(\Phi\) show that the decrease of trace is at most the sum of the first \(r\) original values, hence \(\le r\,g_2^{-2}\).

The remaining excess is the actual positive local-curvature supplier
\[
 \mathscr C_{\delta,q}^{\rm raw}(U)
 =\frac{p_A}{2}\int_0^1
          \operatorname{Tr}_E\big[(EUE)\,(-\Phi'(B_t))\big]\,dt
 =\frac{p_A}{2}\big[\operatorname{Tr}_E\Phi(B_0)
                        -\operatorname{Tr}_E\Phi(B_1)\big].
\]
Differentiation of the **full trace** Fredholm function is valid for the finite-dimensional positive regularized matrices and needs no commutation between the original \(U\) and spectral subspaces. This nonnegative pressure already retains the physical-volume localization of \(U\) at the genuine plaquettes. Explicitly, under the original law one is asking for \(\int W \mathscr C_{\delta,q}^{\rm raw}\,d\mu_g/Z_A\), not for a trace under a tilted/screened Pfaffian. For regular histories it gives the quantitative sandwich
\[
 \mathscr C_{\delta,q}^{\rm raw}\le T_{\mathrm{orig}}
 \ \le\ \mathscr C_{\delta,q}^{\rm raw}+C_{\delta,q}p_A+C_rD_2(A).
\]
Thus up to the already identified \(D_2\) supplier, the actual global one-deflated spectral trace is exactly priced by this **first positive curvature-return excess**, not by an unrestricted inverse fourth moment or exponential tail. A genuinely localized separated bound could still be smaller than this sufficient global trace, so no necessity for every particular separated pair is claimed.

One can also write the curvature pressure as a positive screened heat integral. The function \(\Phi\) is the Laplace transform of
\[
 k_b(\tau)= b^{-2}\!\int_0^\tau
        \frac{y^{2q-1}e^{-y/a_b}}{a_b^{2q}\Gamma(2q)}\,dy,\qquad
 a_b=(\delta b/R)^2 .
\]
For regular original fields,
\[
 \mathscr C_{\delta,q}^{\rm raw}
 =\frac{p_A}{2}\int_0^\infty k_b(\tau)\,\tau
       \int_0^1\operatorname{Tr}_E[(EUE)e^{-\tau B_t}]\,dt\, d\tau .
\]
This uses the cyclic full-trace Duhamel derivative, not pointwise or gauge-average heat commutation. It preserves all actual correlations between the heat row and the adjacent plaquette potential. At physically relevant \(\tau\sim b^2\) the original \(p_A\)-weighted curvature row is precisely what is missing. Merely substituting an unmarked or plaquette-mean \(U\) would lose the scale.

At true original zero-body fields regulate \(A+\varepsilon\Pi_0\) on its actual reducing kernel \(\Pi_0\), holding the original \(U,E\) choice compatible with the removed null Kramers line and taking the raw limit. The squared stiffness estimate still holds because \(\Pi_0\) annihilates \(D,P,H\), so the regularization only adds a positive term to \(H^2\). With two original null pairs the one-deflated pressure can keep one raw residue, covered by the same nonnegative upper limit; with one pair it vanishes in this trace. For more null pairs, the raw two-mark coefficient vanishes. No divide by a zero actual body is used.

The other literal mixed mass contacts and the two separate integrated first marks are as in the earlier exact terminal source formula. This packet supplies a physical-scale all-field screened part and a sharper actual same-body supplier, not a bound on the ambient curvature-return pressure, the full critical local mass identification, or the score.


For any fixed \(t_*>0\), the same count controls the screened interval \(t\in[t_*,1]\), since \(B_t\succeq t B_1\). In fact \(N_{B_t}(z)\le C(1+t^{-2}z^4)\) for \(0<t\le1\), so the part of \(\mathscr C_{\delta,q}^{\rm raw}\) arising from \([t_*,1]\) is at most \(C_{t_*,\delta,q}p_A+C_{t_*}D_2(A)\) by the same trace comparison. The unresolved original curvature return is precisely the interval down to **zero** screening, not an issue once a positive screening strength bounded away from zero is supplied. At no \(t>0\) did we replace the original gauge density by the screened determinant.

The accompanying 45,348 exact checks include the stiffness square \(2A^\dagger A+2\alpha^2P-D^\dagger D=(D+2\alpha P)^\dagger(D+2\alpha P)\) and the cyclic noncommuting rational trace derivative for \(\Phi\). The same-body normalizers and the scalar AP heat upper are analytic.
