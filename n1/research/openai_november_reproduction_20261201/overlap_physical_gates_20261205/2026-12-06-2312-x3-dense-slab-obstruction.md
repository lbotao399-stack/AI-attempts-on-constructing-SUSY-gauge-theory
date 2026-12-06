# X3: dense slab soft obstruction and exact free odd-singlet contrast

Use the actual free identity AP regulator in four dimensions, physical literal \(D_m=m+(1-m)D\), \(m=1/N\), and contact-subtracted kernel \(F_m=(1-D)D_m^{-1}\). Consider site slabs A with time in \([0,N/8]\) and B with time in \([N/4,3N/8]\), including all spatial sites. The unmarked cut and marked cubic cut have sharply different behavior.

## Unmarked cut is large despite macroscopic separation

On spatial momentum zero and the free Wilson stencil \(W(p)=1-\cos p-M\), \(0<M<2\), \(\rho=\sqrt{W^2+\sin^2 p}\), set \(\lambda(p)=\sin p/(\rho-W)\). Since \(D=(1+V)/2\), its exact Cayley identity reads
\[
 F_m(p)=(m+(1+V)/(1-V))^{-1}=(m+i\gamma_4\lambda(p))^{-1}.
\]
At \(V=1\) the physical expression is zero (the Cayley formula is interpreted by continuity). Thus on a norm-one spin \(s\) with \(s^\dagger\gamma_4s=0\) the multiplier is the scalar real \(R_N(p)=m/(m^2+\lambda(p)^2)\). Such an s exists by taking equal norms in the two \(\gamma_4\) eigenspaces. On the physical representative momenta \(p_k=2\pi(k+1/2)/N\in[-\pi,\pi)\), the estimate \(|\lambda(p)|\ge c_0|p|\) follows from its unique simple zero, the pole at \(\pi\), and compactness elsewhere. With \(c=(2M)^{-1}\),
\[
 N^{-1}R_N(p_k)\longrightarrow \frac1{1+c^2(2\pi(k+1/2))^2},\qquad
 |N^{-1}R_N(p_k)|\le C(1+k^2)^{-1}.
\]
Extend the coefficient sequence by zero outside the finite momentum range. Dominated convergence in \(\ell^1(\mathbb Z)\) shows uniform trigonometric convergence in the scaled time difference \(r=(t_B-t_A)/N\), not just pointwise convergence between special time slices. The limiting real scalar kernel, for \(0\le r\le1\), is the AP image sum of \(e^{-|r|/c}/(2c)\):
\[
 G_{\rm AP}(r)=\frac{e^{-r/c}-e^{-(1-r)/c}}{2c(1+e^{-1/c})}.
\]
It is strictly positive on the whole slab separation interval [1/8,3/8], hence the finite scalar kernel is bounded below there uniformly for large N. Test with the normalized constant spatial wave \(N^{-3/2}\), same spin and color at both ends, and unit normalized uniform time amplitudes in each slab. Their bilinear across the cut is at least a constant times \(\sqrt{|I_A||I_B|}\), hence \(\gtrsim N\). On the other hand the full \(F_m\) has norm \(\le1/m=N\). It follows that the actual free unmarked cross operator has norm \(\Theta(N)\), and its Hilbert–Schmidt norm cannot be small. This also obstructs direct extension of the cross-Cauchy Taylor disk based on small unmarked off-diagonal norm to full dense slabs, despite macroscopic geometric distance. It is not an obstruction to a determinant identity that retains the soft block exactly.

## Original cubic singlet cross operator is nevertheless small

For a fixed on-site cubic gauge singlet \(O_s(x)=\epsilon_{abc}(s\cdot\psi^a)(x)(s\cdot\psi^b)(x)(s\cdot\psi^c)(x)\), all free same-side contractions vanish by \(\epsilon_{abc}\delta_{ab}=0\), with the ordinary literal charge and reflection spin factors included. Therefore the exact free odd/odd kernel is a linear combination solely of three-cross products (for identical fixed spin tests it is a constant signed cube). At macroscopic torus distance the uniform AP dyadic estimate for \(F_m\) gives \(O(N^{-3})\) for each line, hence the cubic kernel is \(O(N^{-9})\). There are at most \(N^4\) sites in either slab, so its row and column Schur norms, and hence its slab-to-slab operator norm, are \(O(N^{-5})\), despite the unmarked \(\Theta(N)\) coupling. This contrast isolates why an exact soft and genuine color/Grassmann marked structure is needed. It neither proves a dense interacting estimate nor calculates the original phase cancellation or ambient X3 gate.


## Free-hard removal for two dense native conditional groups

Here the varied gauge links and fixed marks are contained in two disjoint dense slabs of total ordinary volume \(O(N^4)\), not just a sparse chart. Their torus distance is at least \(aN\), \(a>0\). The exterior is pinned AP identity. Allow arbitrary originally admitted link configurations in the two groups subject to a uniform Hermitian Wilson sign gap at the four physical endpoints (none, A only, B only, A+B). No small amplitude, moment assumption, or thermal product factorization is needed for the following pointwise ratio estimate. The literal mass is essential: \(m=1/N\), so for *any* overlap background the singular values of \(D_m=(1+m)/2+(1-m)V/2\), V unitary, are at least m, giving \(\|D_m^{-1}\|\le N\). The gapped Wilson sign, not a gap for the massless fine operator, localizes additive perturbations.

Put disjoint support projectors \(P_A,P_B\) on the gauge and source slabs thickened by \(aN/8\). The exact imaginary-axis Wilson sign resolvent difference writes each one-group difference as a pair of gapped resolvents enclosing the finite-range changed Wilson stencil. Combes–Thomas bounds show removing either projected outside leg costs operator norm \(O(e^{-cN})\) after integration. The exact two-change mixed resolvent identity always contains the segment between the two stencil supports, and has the same exponentially small bound. These assertions hold for dense support because the change stencil has uniformly bounded operator norm (fixed short hopping range and unitary matrices), while Combes–Thomas controls operator norms of separated sets, not individual entries. Nuclear versions cost at most \(O(N^4)\) by ambient dimension. Consequently we may replace the literal massive native operator by \(D_{0,m}+\Delta_A+\Delta_B\) with \(\Delta_i=P_i\Delta_iP_i\), paying \(N^{O(1)}e^{-cN}\) for the oriented Pfaffian ratio and fixed normalized marks. Indeed the actual inverse is at most N, the interpolated perturbation eventually smaller than \(1/(2N)\), and \(|\log\det(I+E D_m^{-1})|\le 2\|E D_m^{-1}\|_1\); the same orientation is followed along this nonsingular interpolation. The analogous replacement works at each isolated endpoint.

Write \(P=P_A+P_B\), \(S=P D_{0,m}^{-1}P\), \(\Delta=\Delta_A+\Delta_B\) restricted to P, and \(B=I+\Delta S\). The reduced native determinant is \(\det B\); the free covariance on P is \(S C^{-1}\) in the charge convention. The projected interacting inverse is
\[
 K=S(I+\Delta S)^{-1},\qquad
 (I+\Delta S)^{-1}=I-\Delta K .
\]
The additive native approximation remains invertible with inverse at most \(2N\), so \(\|K\|\le2N\) and \(\|B^{-1}\|\le C N\). The analogous left inverse also has norm \(O(N)\). These estimates do not assume patch-by-patch Neumann convergence.

For \(d=N^\alpha,\ 0<\alpha<1\), split \(F_{0,m}\) exactly with a smooth even cutoff \(\chi(dp)\) supported in \(|p|\le2/d\) and one in \(|p|\le1/d\); use \(D_{0,m}^{-1}=I+(1-m)F_{0,m}\). For any fixed integer \(k>4\),
\[
 \|\partial^k[(1-\chi(dp))F_{0,m}]\|_{L^1}\le C_k d^{k-3}.
\]
This follows from the free symbol's order −1 derivative bounds away from its unique massless pole, with \(m=1/N\) harmless on the hard support; the differentiated cutoff has the same scaling. Fourier decay and signed AP images give off-diagonal hard entries between \(P_A,P_B\) of size \(C_k d^{k-3}N^{-k}\); each row/column has \(O(N^4)\) entries. Deleting only those hard off-diagonal blocks changes S to \(S'\) with \(\epsilon=\|S'-S\|\le C_k N(d/N)^{k-3}\). Given \(\alpha<1\), take k large enough for an arbitrary desired inverse power. The hard *diagonals*, original contact, original \(\Delta_i\), and the entire exact off-diagonal free soft term are unchanged.

The reduced determinant changes by the exact multiplicative factor \(\det[I+B^{-1}\Delta(S'-S)]\), giving a relative oriented Pfaffian error \(O(N^5\epsilon)\) because rank \(\le C N^4\) and \(B^{-1}\) is \(O(N)\). Smallness keeps every matrix invertible along the interpolation and preserves continuation of the physical orientation. Projected normalized covariance changes by \(O(N^2\epsilon)\) from
\[
 K'-K=(I+S'\Delta)^{-1}(S'-S)(I+\Delta S)^{-1}.
\]
Finite literal source moments follow by Wick minors (or the oriented raw Pf polynomial), retaining their original covariance contacts; for any fixed number of bounded localized source legs, their approximation has an arbitrarily small inverse power error by choosing k. Integration with the original chart Wilson–Haar/collar measure restores the true normalized physical law with the same type of errors: compare denominators by the uniform relative bound before using the polynomial bound on fixed covariance marks. No inverse-normalization error exponential in the number of gauge variables appears.

Finally, the only remaining cross block is the free soft Fourier subspace, rank \(O((N/d)^4)\) including spin/color and the two cut orientations. The exact determinant lemma relative to the two isolated projected blocks leaves a small-*rank*, not small-*norm*, soft determinant and its marked Schur factors; it need not be expanded and can be retained at its actual values. This gives a genuine dense conditional reduction beyond the earlier sparse row criterion. It does not bound the exact soft determinant or phases, and appropriate macroscopically pinned identity separators are not shown to dominate the unrestricted chart.
