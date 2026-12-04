# Exterior-sensitive global Gibbs coupling for the original absolute Ward reference

This controls the true full exterior chain, not just a frozen one-link ratio. On the full \(N^4\) torus write \(\pi(dU)\propto e^{\Phi(U)}A(U)d\mathcal H(U)\), with the original Wilson action \(\Phi\), product \(SU(2)\) Haar \(\mathcal H\), and \(A=\sum_j\lambda_j|F_j|\) for the complete original raw signed rows (vacuum included if present in the chosen reference). Each row has degree at most a fixed \(d\) in a single quaternion, uniformly in the exterior; use the degree of the actual raw cofactor/source polynomials, not that of a normalized rational readout. The arguments permit arbitrary exterior sign patterns, nodal sets and common zeros of the rows. There is no lower bound on their arbitrary amplitudes. The positive-reference law exists when the full \(A\) is not identically zero.

## Coupling for two actual exteriors, including differing sources and staples

For a link, two arbitrary frozen exteriors produce staples \(h_i\in\mathbb R^4\) (\(|h_i|\le6\beta\)) and mark functions \(A_i(q)\), \(i=1,2\). Both \(A_i\) are nonzero if the two states are in the positive-support set. Denote the exact conditional densities by \(p_i(q)=e^{h_i\cdot q}A_i(q)/\int e^{h_i\cdot q}A_i(q)d\mathcal H(q)\). Let \(h_*=(h_1+h_2)/2,\ H=|h_*|\), and let \(w_*\) be the **normalized** one-link Wilson law with that staple. With \(a_i^*=\sup_{S^3}A_i\), cancellation of bounded normalizer ratios gives
\[
 p_i(q)\ge e^{-|h_1-h_2|} w_*(q)\,A_i(q)/a_i^* .
\]
Indeed the pointwise exponential and its normalizer each cost at most \(e^{|h_i-h_*|}\) in either direction, and the subsequent mark normalizer is at most \(a_i^*\).

Rotate stereographic coordinates \(q(y)=((1-|y|^2),2y)/(1+|y|^2)\) so that \(q(0)\) is along \(h_*\) (any choice if \(H=0\)). Set \(r=(1+H)^{-1/2}\) and \(y=rz\) with \(z\in[-1,1]^3\). The normalized Wilson density in \(z\) is bounded below by an absolute constant on this whole cube, independent of \(H\). To see it, \(H(1-q_0(rz))\le 6\), the stereographic Haar Jacobian is bounded below before the factor \(r^3\), and
\[
 \int e^{H(q_0-1)}\,d\mathcal H(q)\le C(1+H)^{-3/2}
\]
by the Haar axial density \(2\sqrt{1-q_0^2}/\pi\), comparison to \(\sqrt{2(1-q_0)}\), and the elementary Gamma integral (take the trivial bound for \(H\le1\)). Thus this cap does not cost a factor \(r^3\) in the normalized midpoint law.

Here is an elementary polynomial overlap estimate in the common cap. If \(p\) is any nonzero degree-\(d\) polynomial function on the sphere, its stereographic numerator \(Q(y)=(1+|y|^2)^d p(q(y))\) has total degree \(\le2d\), and \(\|Q\|_{\rm coeff,1}\ge \|p\|_\infty\) since every monomial divided by \((1+|y|^2)^d\) has magnitude \(\le1\). Thus \(Q(rz)\) has coefficient norm at least \(r^{2d}\|p\|_\infty\). Norm equivalence on fixed-degree cube polynomials gives \(\sup |Q(rz)|\ge c_d r^{2d}\|p\|_\infty\). For an explicit norm equivalence, interpolate on the tensor of \(D+1\) uniform points on each interval, \(D=2d\). On one interval each Lagrange basis polynomial has coefficient norm \(\le D^D\) for \(D\ge1\); hence the cube coefficient norm is at most \([(D+1)D^D]^3\) times the cube supremum.

Uniformly, on more than three quarters of the normalized cube volume,
\[
 |p(q(rz))|\ge c'_d r^{2d}\|p\|_\infty .
\]
For completeness, on any one-dimensional measurable subset of normalized length \(s>0\), greedily choose \(D+1\) nodes with mutual separation at least \(s/(D+1)\); fewer choices exclude total length less than \(2s\). Lagrange interpolation bounds the full interval supremum by \(L_D(s)=(D+1)(2(D+1)/s)^D\) times the subset supremum. If a three-dimensional set has normalized volume at least \(s\), the two-dimensional set of fibers of length at least \(s/2\) has normalized area at least \(s/2\). Repeat twice to get the subset-to-cube bound \(\prod_{\ell=1}^3 L_D(s/2^\ell)\). Apply at \(s=1/4\) to the bad-value set for \(Q(rz)\), using a threshold less than half the reciprocal of that bound times the cube supremum; the denominator of \(p(q(rz))\) is at most \(4^d\). Constant rows \(d=0\) are immediate. These constants are explicit and independent of the orientation and coefficients.

For each \(A_i\) choose a row maximizing \(\lambda_j\|F_{ij}\|_\infty\); this norm is at least \(a_i^*/m\) for \(m\) rows. Its good cube set overlaps the other exterior's good set on at least half the cube. Therefore the exact maximal coupling probability is bounded below by
\[
 \int\min(p_1,p_2)\,d\mathcal H
 \ \ge\ \gamma(h_1,h_2)
 :=C_{d,m}(1+|(h_1+h_2)/2|)^{-d} e^{-|h_1-h_2|}.
\tag{1}
\]
Neither a determinant lower bound nor equality of source marks between exteriors was used. The gain over a flat Haar comparison is that when the Wilson staples are close the overlap lower bound is polynomial, rather than exponential, in the local field strength. It is an overlap bound, not control of the full influence matrix near identical exteriors.

## Genuine finite-volume convergence and an exact signed confidence interval

Update every link once in a fixed order, using its exact one-link conditionals. A proposal using stereographic coefficient envelope and the Wilson axial draw realizes each Gibbs update; the previous polylog single-block acceptance theorem concerns this local implementation. Keep the chain on \(A>0\): at any such state every link conditional is nonzero, and accepted conditional draws stay on that set almost surely. Thus the exact scan fixes \(\pi\).

Let \(L=4N^4\), \(\gamma_0=C_{d,m}(1+6\beta)^{-d}e^{-12\beta}\le1\), and \(\eta=\gamma_0^L\). Couple two arbitrary starting configurations on this support by a maximal coupling at each conditional update, using identical draws once states agree. At every link the conditional success probability, even given all previous couplings, is at least \(\gamma_0\). If all \(L\) draws agree, all links agree at the end of the sweep. Hence the genuine sweep Dobrushin contraction is \(\le1-\eta\), and after \(b\) sweeps from any positive-support start the TV distance to \(\pi\) is at most \(\delta_b=(1-\eta)^b\). This proof needs neither a common density minorizer at individual updates (their zeros may move) nor an equilibrium exterior draw to start.

For an original bilinear signed readout \(\theta=\mu^TB\mu\), \(\mu=\mathbb E_\pi F/A\), take independent histories \(X,Y\) and place \(f(X,Y)=(F(X)/A(X))^TB(F(Y)/A(Y))\). If \(M_B=\sum_{ij}|B_{ij}|/(\lambda_i\lambda_j)\), then \(|f|\le M_B\). Two independent \(b\)-sweep histories have product TV error \(\le2\delta_b\), bias \(\le4M_B\delta_b\). For \(T\) **independent pairs** started and run this way, Hoeffding gives at failure level \(\alpha\) the interval centered at the empirical mean with radius
\[
 4M_B\delta_b + M_B\sqrt{2\log(2/\alpha)/T}.
\tag{2}
\]
One can also apply (2) after an exact original-reference conditional projection to each history if using a valid uniform bound on its readout. This is a finite original-measure confidence construction, not a proof of the endpoint sign. No physical chain was executed. In the worst case at \(\beta=4\log N\), the proven sweep time is exponential in \(N^4\log N\); statistical certification at target tiny Ward margin can cost much more than local sampling. Getting useful time and sign bounds needs control of staple disagreements and transported mark/source overlap in the actual exterior dynamics, or a separate deterministic sign proof.
