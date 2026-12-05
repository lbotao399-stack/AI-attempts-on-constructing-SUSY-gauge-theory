# Physical-scale Schatten bridge: uniform canonical ratio at each fixed small coset

This closes the physical \(\mu\asymp N^{-1}\) cutoff loss of ADJOINT_OVERLAP_RANK_ONE_STABILIZER_SMALL_COSET.md **at every fixed sufficiently small coset**, for the weak static Abelian spatial family and exact rank-one Wilson conditional law specified there. It does not estimate the full top-weighted probability of those cosets. All operators are the actual half-normalized adjoint overlap with AP and original canonical Gaussian source at fixed rank. The new point is an off-diagonal Schatten estimate at physical scale, not a stronger massive Combes--Thomas exponent.

## Separate angular supports, with \(1/N\) derivatives, by exact gauge ramps

In the exact quotient representation \(\Omega=g(n)h,\ h\in U(1)\), first put g and h on two temporally separated sheets using the Cartan gauge change (which leaves the static Abelian spatial links unchanged). Choose two intervals of length proportional to N adjacent to their sheets, separated by a fixed fraction of N. Independently spread each angular link into its own interval by an exact time-dependent gauge ramp. For example a sheet link g is cancelled by the gauge transformation taking the value g at its immediately following endpoint and identity at the preceding endpoint, then decreasing from g to identity along the interval. Parameterize along \(g(s)=\exp(sX)\), \(h(u)=\exp(uY)\) with bounded generators/parameter lengths. The new temporal links are successive increments of the ramps; their derivatives are \(O(N^{-1})\). Spatial links in the g interval are conjugated; since each is \(I+O(N^{-1})\), the angle derivative of that conjugation is \(O(N^{-1})\) too. The h ramp leaves spatial links unchanged. The ramps are disjoint, so the two genuine Wilson kernel derivatives \(A,B\) have disjoint temporal supports S,T separated by \(cN\), operator norm \(O(N^{-1})\) by bounded coordination, and zero mixed Wilson derivative. Actual gauge transforms preserve the AP boundary condition and all original rooted canonical sources. They are not physical differences inserted into the Wilson weight.

For all intermediate angular pairs the resulting links are weak \(I+O(N^{-1})\) around the free AP Wilson kernel, so it retains its uniform gap. The doubled true overlap
\[
 L=\begin{pmatrix}0&D\\D^\dagger&0\end{pmatrix}
\]
has actual uniform low singular count \(C(1+Ns)^4\) by the established norm comparison to the free AP operator (equivalently the off-static count from the small-coset packet). This holds even where the full massless determinant vanishes. The uniform Wilson contour gap yields exponential locality for L and each elementary Wilson resolvent W, with full spin and color. Nothing is being replaced by a bare spatial Fourier approximation in the gauged angular profiles.

## Physical-scale off-diagonal bounds

Fix \(\mu=L_0/N\) with any convenient positive constant \(L_0\) and \(m\ge3\). For the nonreal log-cap roots \(z_j=\mu e^{i(2j+1)\pi/(2m)}\), \(R_j=(L-z_j)^{-1}\) has
\[
 \|R_j\|_{\mathsf S_p}\le C_p N\quad(p>4),\qquad
 \|R_j\|_{\mathsf S_4}\le C N(1+\log N)^{1/4},\qquad
 \|R_j\|_{\mathsf S_2}\le C N^2 .
\]
These follow by dyadic summation of the actual count against \((|s|+\mu)^{-p}\), since root imaginary parts are comparable to μ. They are not heat-kernel assumptions about an ambient critical field.

Pick a real scalar temporal cutoff χ with χ=1 on S, χ=0 on T and Lipschitz constant \(O(N^{-1})\) in periodic time. For any exponentially localized \(M=L\) or W, the kernel formulas for commutators give \(\|[\chi,M]\|\le C/N\) and \(\|[\chi,[\chi,M]]\|\le C/N^2\); these are uniform by exponential row/column sums. Since the two restrictions have cutoff values 1 and 0, exactly \(P_S R_jP_T=P_S[\chi,[\chi,R_j]]P_T\). The double resolvent commutator is the sum of a product of three root resolvents and two single commutators of L, and a product of two root resolvents and one double commutator of L (sign immaterial for this bound). Schatten Hölder with the displayed S6 and S4 bounds gives
\[
 \|P_S R_jP_T\|_{\rm HS}
 \le C(N^{-2}\|R_j\|_{\mathsf S_6}^3+N^{-2}\|R_j\|_{\mathsf S_4}^2)
 \le C N .
\]
This bound remains valid for the Wilson-dressed bridge \(P_S W_1R_jW_2P_T\), including bounded gamma/spin factors: expand the double cutoff commutator by Leibniz. A first commutator landing on W costs \(1/N\) and combines with \(\|[\chi,R_j]\|_{\rm HS}\le C N(1+\log N)^{1/2}\); a double W commutator costs \(1/N^2\) times \(\|R_j\|_{\mathsf S_2}\). The analogous bounds hold if more than one bounded exponentially localized Wilson factor is grouped on either side. Wilson-only bridges between the separated supports are exponentially small in HS (one may bound by \(\sqrt{\dim}\) times their operator norm).

## Actual angular canonical ratio at fixed small coset

Use the physical capped scalar \(\widetilde F_\mu=\exp[(1/4)\operatorname{Tr}\ell_\mu(L)]\), \(\ell_\mu(x)=(2m)^{-1}\log(x^{2m}+\mu^{2m})\). Its g,h mixed logarithmic derivative is the real average of \(\operatorname{Tr}(R_j L_{gh}-R_j L_g R_j L_h)\) times the fixed Pf factor. The actual \(L_g,L_h\) are Wilson contour products with A or B; \(L_{gh}\) involves both insertions, and has a Wilson-only bridge across the separated supports. Cyclically arrange the quadratic trace as an \(A\)-to-\(B\) loop through two Wilson-dressed root bridges. The bound is
\[
 \|A\|\|B\|
 \|P_S W R_j W P_T\|_{\rm HS}
 \|P_T W R_j W P_S\|_{\rm HS}=O(1).
\]
The linear \(L_{gh}\) term is smaller by its exponential Wilson bridge. These arguments integrate over the true Wilson sign contours with uniform constants. Hence \(|\partial_g\partial_h \log\widetilde F_\mu|\le C\) at the physical cutoff, uniformly for the genuine separate angular supports. At g=I the previously proved static magnetic cutoff-\(1/N\) temporal alias bound gives a bounded h-phase contrast. Integrating along bounded g and h paths therefore gives
\[
 c\,L(g)\le\widetilde F_\mu(g,h)\le C\,L(g),\qquad L(g)=\widetilde F_\mu(g,h_*),
\]
with the actual possibly g-dependent overall scalar retained.

As before, for \(\theta\le\theta_0\) and h in a fixed good Cartan AP interval, weak-ramp comparison with the static commuting symbol gives actual \(\sigma_{\min}D\ge c/N\). The four-dimensional fine count and \(\mu=L_0/N\) give now an \(O(1)\), not \(\log^4N\), logarithmic raw/cap loss there. At all h, including genuine zeros, the exact canonical shift satisfies \(T_b\le C_r\widetilde F_\mu\) by rank and \(t/\mu=O(M_t)\). The unchanged physical canonical density is \(T_b\exp(\chi^T CD_b\chi/2)\), with its actual rooted \(Q_b\), \(t=(bc_b)^{-1}\) and \(c_b^{r/2}\). Positivity is the admitted real zero-center orientation; if unavailable, this is an absolute-Pf comparison.

It follows, uniformly for **each fixed sufficiently small coset**, that
\[
 \frac{\int_G \operatorname{Pf}(CD(g,h))dH(h)}
 {\int_{U(1)}T_b(g,h)dH(h)}\ge c>0.
\]
The exact rank-one Wilson conditional has Haar stabilizer h, and any further admissible collar is invariant under this right stabilizer in this aligned family. Thus its own top-tilted conditional law at fixed coset sees the true retained spectral event with constant mass: on G use the physical \(D_b^{-1}=a_bI+b^{-1}Q_b(D^{-1}-I)Q_b^\dagger\) and the good fine gap. Any mixture supported on these small cosets preserves the same bound, irrespective of the unknown scalar L(g). No claim for the full coset top marginal: comparing the g-dependent capped pressure to the Wilson polar exponent still remains, as does extension beyond this weak static spatial conditional family. No score claim.
