# A rational enclosure and singular-value certificate for the reduced h=4 margin

Scope: use a fixed actual cap-admitted adjoint-overlap Wilson link defect in identity flat exterior, already proved to have native index of magnitude four on increasing even AP tori. This is a strategy with explicit error budgets and a quantitative implication, not a claimed numerical pass of the candidate defect. Assume a verified rational pair \(0<g\le|H_U|,|H_0|\le M\) for the Wilson kernels; the canonical strict collar supplies such a pair. Exact rational unit quaternions can be obtained by stereographic rational points in SU(2); an approximation to any previously index-verified strictly admitted native patch preserves admissibility and kernel inertia under a sufficiently small link perturbation. One must actually verify both margins for the chosen input.

## Wilson sign enclosure without a large-volume SVD

Write \(q=1-g^2/M^2<1\), \(\rho\in(0,1)\cap\mathbb Q\) with \(\rho^4>q\), and \(W_x=\rho^{d(x,S)}\) around the endpoint site set \(S\) of the variable links. The sign series is
\[
\operatorname{sgn}H = (H/M)\sum_{\ell\ge0}a_\ell (I-H^2/M^2)^\ell,
\quad a_\ell=\binom{2\ell}{\ell}/4^\ell\le1.
\]
The \(\ell\)-th endpoint-difference term has operator norm at most \(2q^\ell\) and support in *both* legs at distance at most \(2\ell+1\) from \(S\): telescoping each polynomial word forces a changed link at one location, and all factors are nearest-neighbor or onsite. Since \(\Delta D\) has an extra unitary chiral factor and a factor \(1/2\), \(W^{-1}\Delta D W^{-1}=T\) is the norm limit of the actual finite weighted polynomial sums with tail bounded by
\[
E_T(K)=\rho^{-2}\frac{(q\rho^{-4})^{K+1}}{1-q\rho^{-4}}
\]
after level \(K\). No volume factor or fine overlap gap was used. The finite polynomial can be evaluated exactly in a fixed support by sparse paths, with rational matrix entries in a rational Euclidean gamma convention. Place an open computational buffer outside all paths of length \(2K+1\) that contribute; do not approximate an endpoint by an artificial cut kernel with a possibly different gap.

## Free AP localized inverse enclosure

Set \(R=W S_{0,\infty} W\) and \(M_\infty=I+RT\). A uniform site-block bound \(C_0\) for \(S_{0,\infty}\) follows from the integral of \(C/|p|\), using \(D_0^\dagger D_0=h(p)I\), \(h(p)\ge W_{\rm Wilson}(p)/16\), and \(W_{\rm Wilson}(p)\ge2|p|^2/\pi^2\) on the Brillouin cube. For a cut \(P\) containing all sites with \(d(x,S)\le R_*\), the trace-norm tail obeys
\[
\|R-PRP\|_1 \le 24 C_0 \left(\sum_x W_x\right)\left(\sum_{d(x,S)>R_*} W_x\right).
\]
This follows by summing site block trace norms, dimension 12 per site, over either discarded endpoint; the lattice shells are bounded by \(|S|\) times explicit four-dimensional polynomial shell counts, so the geometric tail is computable.

Finite AP grid \(L^4\) means approximate each block by the midpoint sum of \(e^{ip\cdot(x-y)}D_0(p)^{-1}\) using midpoint offsets in the three periodic directions consistent with either exact standard representatives or a centered coordinate cell grid; the AP time grid guarantees distance at least \(\pi/L\) from the sole singular point. Compare periodic grid points with their symmetric periodic cells, using wrapped cubes where necessary. Away from \(p=0\),
\[
\|D_0(p)^{-1}\|\le C|p|^{-1},\quad
\|\partial_{p_\alpha} D_0(p)^{-1}\|\le C'|p|^{-2}.
\]
The derivative uses the exact inverse derivative and a uniform derivative of the smooth free Wilson sign (whose Hermitian kernel gap is at least one). Cut out the \(O(1)\) mesh cells centered within four mesh steps of the origin. Both their integral and sampled contribution are \(O(L^{-3})\) using the AP distance. On other cells the integrand derivative is bounded by \(C'|p|^{-2}+C|x-y||p|^{-1}\); the dyadic annular sum of mesh volumes times these bounds is finite uniformly in \(L\). Thus the block error is at most \(C''(1+|x-y|)/L\), with computable constants from the displayed free bounds and annular volumes. The same argument for the first mass jet uses \(|p|^{-2}\) and \(|p|^{-3}\), still integrable in dimension four. For a fully rational enclosure, enclose \(\pi\), trigonometric values and scalar square roots in each finite sample with arbitrary rational outward accuracy (e.g. convergent arctangent/Taylor and bisection) and propagate through the nonzero free AP denominator. Bound the resulting weighted trace norm by the sum of site block nuclear bounds rather than by matrix dimension. This separates the discretization error, discarded spatial weight, and finite arithmetic error. For very tight margins the global \(O(L^{-1})\) bound is conservative; it is nonetheless a finite exact test.

## Inertia test and explicit lower coefficient

Let \(\widetilde R,\widetilde T\) be the finite rational approximants; extend \(\widetilde M=I+\widetilde R\widetilde T\) by identity. Combine the trace/normal error bounds, e.g. \(\|M_\infty-\widetilde M\|\le E_R\|T\|+\|\widetilde R\|E_T\). Pick a positive rational threshold \(\delta<1\) with total error \(\epsilon<\delta\). Run exact rational symmetric-pivot LDL/inertia on the finite Hermitian matrix \(\widetilde M^\dagger\widetilde M-\delta^2 I\). Count both negative and zero eigenvalues; at most four is a lower bound on the fifth singular value, hence \(\sigma_5(M_\infty)\ge\delta-\epsilon>0\). This is a check of an exact Hermitian quadratic form, not the rounding-sensitive reporting of an SVD. Actual finite index and norm convergence supply at least four zero modes in the infinite Fredholm problem; the certificate implies exactly four, and eventually the finite AP fifth singular value is bounded below by \(\delta_0=(\delta-\epsilon)/2\) with exactly four zeros. All quantities can be enclosed uniformly if desired by the same finite polynomial support argument and free AP sums.

For the quantitative limit, write \(B\ge\sup_N\|M_N(0)-I\|_1\), \(J_N\) the orthonormal partial isometry from the four-dimensional right to left null space, and \(d_*=\min(1,\delta_0)\). The inverse of \(M_N(0)+J_N\) is bounded by \(d_*^{-1}\), by its orthogonal splitting. Applying \(|\det(I+X)|\le\exp(\|X\|_1)\) to its inverse gives
\[
|\det(M_N(0)+J_N)|\ge \exp[-(B+4)/d_*].
\]
The earlier physical pairing gives \(L^*M_N'(0)R_0=-I\) in orthonormal physical zero-mode coordinates, with \(R_0\psi=W\psi\), \(L\phi=T_N^*W\phi\). In the Euclidean orthonormal Fredholm bases, the compressed first derivative therefore has least singular value at least \(1/(\|W\|\|T_N^*W\|)\): its inverse is the product of the two coordinate changes (one adjointed). In the exact rank-four determinant extraction this gives the oriented reduced coefficient
\[
 A_N \ \ge\ \exp[-(B+4)/(2d_*)]\,(\|W\|\|T_N^*W\|)^{-2}.
\]
An upper bound on \(\sup_N\|T_N\|\) suffices to make this a strictly positive audited constant. Thus one actual finite fifth singular certificate would yield the reduced h=4 Pfaffian margin needed for conditional sector phase estimates without any pointwise fine Wilson-overlap inverse on nonzero-massless continuum modes, and without analytic continuation at infinite volume. The candidate's rational link list and an evaluated threshold are not supplied here; the ambient sector weights and signed B08.5 gate remain open.
