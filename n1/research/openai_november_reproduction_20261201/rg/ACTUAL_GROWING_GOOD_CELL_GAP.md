# A scale-sharp good-cell gap on the actual growing forward history

Continue [the physical marked forward calendar](PHYSICAL_MARKED_FORWARD_LOGLOG_CALENDAR.md). Let \(d\ge1\) be the actual ratio-three depth, \(L=3^d\), \(A=9+4C_R\ge9\), and \(\rho_d=c_0A^{-d}\). An \(L^4\) terminal cell is good if all fine plaquette and native noise checks for its complete ancestral hull are satisfied, including the fine plaquettes used to slide rooted paths inside the cell. The enlarged hull has the same radius \(O(L)\) and label count \(O(L^4)\) in the probability proof. Keep the actual transport at every stage, not an independently reset fine path.

At fixed gauge/tag history the composed polynomial Gaussian kernel has mean \(L^{-1/2}Q\lambda\), \(Q=Q_d\cdots Q_1\), and the [same complete site-local contact recursion](../../cliff40_20261126/01/composed_kernel_and_gap.md). The latter uses only the actual contraction bound \(\|Q_j\|\le1\) and the nested cell supports, so \(I/3\preceq c_L\preceq I/2\) also at realized intermediate fields. The fluctuation precision is
\[
 {\cal L}_d=D_W(m)+L^{-1}Q^T c_L^{-1}Q.
\]
We will prove \(\operatorname{Re}{\cal L}_d\succeq mI+(2L^2)^{-1}P_G\) for sufficiently small fixed \(c_0\), with \(P_G\) the projection onto the fine sites of the good cells.

## Put all levels in a single fine-rooted frame

Inside a good fine cell, choose a coordinate-ordered axial-tree path from the center to each fine site, taking its actual fine links. In this frame an internal nearest-neighbor link differs from the identity by at most \(C L\rho_d\) in adjoint norm. Indeed the path to the next point differs from the old ordered path followed by that one edge by moving the edge through at most \(4(L-1)\) coordinate steps and cancelling any opposite pair. Every swap inserts a parallel conjugate of one plaquette (or its inverse); chord distance is bi-invariant and subadditive. Fix the spin seam on cell boundaries, or use its real local trivialization inside the cell. This transformation does not change the estimates or the AP seam between cells.

Use the fine tree frame evaluated at the retained centers as the frame at **each** actual stage. Under the independent site changes of gauge, align the comparison \(\check V_j\) and the noise/predictor through the actual common ancestry, as in the preceding calendar. A geometric straight \(3^j\)-edge fine transporter within this cell is within \(C L3^j\rho_d\) of identity after this change. Its actual stage-\(j\) counterpart differs from it by at most \(C A^j\rho_d\) by the already established matched-edge recurrence. Thus every edge used by \(Q_{j+1}\) within this terminal cell is within \(C(L3^j+A^j)\rho_d\) of identity in the one common frame; the same holds for its adjoint transport with fixed constants.

Let \(Q_{j,0}\) be the flat normalized cellular average at the same stage. Each possible stage path has length at most four; telescoping its factors then every normalized endpoint vector gives \(\|Q_{j+1}-Q_{j+1,0}\|\le C(L3^j+A^j)\rho_d\). Here the row Cauchy–Schwarz argument is on the disjoint cells, each with \(3^4\) pieces and endpoint weight \(3^{-2}\). Actual intermediate averages are contractions. Telescoping their product gives, in a terminal cell,
\[
 \|Q-Q_{\rm flat}\|\le C\rho_d(L^2+A^d)\le C'c_0.
 \tag{1}
\]
The product \(Q_{\rm flat}\) is the coisometric ordinary normalized \(L^4\)-site average; write \(P=Q_{\rm flat}^TQ_{\rm flat}\).

## Do not perturb the small Neumann gap in operator norm

Use only the covariant Wilson kinetic energy of edges inside the good cell. In the tree frame \(\|s+t\|^2\ge \frac12\|s\|^2-\|t\|^2\) on each bond gives
\[
 W_{U,\mathrm{int}}\succeq \tfrac12 W_{0,\mathrm{int}}- C L^2\rho_d^2 I
 \succeq L^{-2}(I-P)-C c_0^2 L^{-2}I.
\]
The flat Neumann half-Laplacian has exact first eigenvalue \(2\sin^2(\pi/(2L))\ge2/L^2\) on the nonconstant subspace. The error estimate uses \(L^2\rho_d^2\le c_0^2/L^2\) from \(A\ge9\). It is a quadratic-form comparison, not an \(O(L\rho_d)\) first-order eigenvalue error.

Now \(\|Q_{\rm flat}\psi\|^2\le2\|Q\psi\|^2+2(C'c_0)^2\|\psi\|^2\) from (1), while \(L^{-1}Q^Tc_L^{-1}Q\succeq(2/L) Q^TQ\). Adding the two forms in the good cell gives at least
\[
 L^{-2}(1-C''c_0^2)\|\psi\|^2+
             (2/L-2/L^2)\|Q\psi\|^2.
\]
It is at least \((2L^2)^{-1}\|\psi\|^2\) for small fixed \(c_0\). Intercell Wilson terms and bad-cell lifts are positive semidefinite; they need not be approximated. This proves the stated localization. Even flat fields cannot give a scale-independent fine-coordinate gap for the single collapsed fluctuation: with even fine periods divisible by \(L\), AP normal seam and periodic spatial directions, take a spatial \(p_1=2\pi/L\) plane wave times the lowest AP temporal wave. Its flat cell average vanishes. Its Rayleigh value is exactly \(m+1-\cos(2\pi/L)+1-\cos(\pi/N)=m+O(L^{-2})\) for \(N\ge L\).

## Compression and the negative angular window

If \(m\ge-1/(4L^2)\), the good compression has real gap at least \(1/(4L^2)\). In the logarithmic calendar \(d\le\eta\log\log N\), \(\eta<(2\log A)^{-1}\), one has \(L^2=o(\beta)\). Thus this compressed gap holds **through the full negative angular running window** \(-b/\beta\le m\le0\) for large \(N\), uniformly over good cells, with the original disordered \(U\) and realized \(V_j\). No gap on the bad compression is inferred.

The same cellwise endpoint bound \(\|Q(X,x)\|\le L^{-2}\) gives a row and column absolute block-sum bound \(3/L\) for the lift, at fine-coordinate range at most \(4L\). For a fine 1-Lipschitz weight \(f\) the conjugation error is bounded by \(C(e^\alpha-1)+(3/L)(e^{4L\alpha}-1)\). Choose \(\alpha=c/L^2\) small; this is at most half the gap uniformly in \(L\). Inverting the conjugated good compression shows the weighted inverse norm is \(O(L^2)\). The exact good Gaussian can therefore be eliminated as in the [two-shell Schur calculation](TWO_SHELL_GOOD_COMPRESSION_AND_BAD_SCHUR.md) at every such history, with no inverse of the complete fluctuation. Between two bad regions \(X,Y\), the transmitted Schur term is bounded by \(C L^2 e^{-c\,\mathrm{dist}(X,Y)/L^2}\) in operator norms (one may include the fixed stencil extension); at fixed history and geometry its mass derivative has an analogous \(O(L^4)\) weighted prefactor. The \(O(L^{-2})\) gap and these fine-coordinate kernel widths are not the source-normalized physical continuum claim.

This combines the probability bound on original weighted source histories with an algebraically exact good elimination on the same history up to the proved \(O(\log\log N)\) depth. It does not control the signed bad Schur integral, tune the naked Wilson mass to the SUSY Ward condition, or show that the terminal effective law supplies the next-shell admissibility conditions at a fixed physical scale.
