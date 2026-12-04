# Wick contact extension on static noncommuting Wilson links

Fix the original finite Wilson–Majorana Gaussian matter transfer, ordinary AP clock of circumference one and trivial temporal gauge seam. In a fixed trivialization take constant spatial links \(U_i=\exp(A_i/N)\), for fixed \(A_i\in\mathfrak{su}(2)\) not necessarily commuting, and the bare mass \(m_N=\mu/N\). Gauge is held fixed. For example \(A_1,A_2\) nonparallel give a noncentral plaquette for all large \(N\). The positive gauge scalar of the fixed background cancels in its AP normalization. No fluctuating measure, Gauss projection or Ward-compatible counterterm claim is made.

We construct a contact extension with **two explicitly specified subtractions**: first the free-Gaussian onsite Wick subtraction at this actual background, then a time-diagonal ordered pair subtraction. The first matters: color is not diagonally conserved and Wick covariance must not simply be imported from identity links.

## One-particle continuum identification

Write \(a=1/N\) and use the exact positive Nambu matrix \(S\) of AP_NATIVE_NONFLAT_STATIC_COLLISION, with signed generator \(D_N=a^{-1}\log S\) in its creation convention. Translation invariance puts the spatial momenta \(n,-n\) into finite paired blocks. The same-mass static comparison gives \(\|D_N-D_{0,m_N}\|\le C_A\) uniformly. Thus each nonnegative physical creation energy associated with a momentum block obeys
\[
 \max(0,c\|n\|_\infty-C_A)\ \le\ \omega\ \le C(1+\|n\|_\infty)
\]
with \(C\) depending on the fixed background and \(\mu\). The lower bound follows from the free mesh dispersion and signed operator-norm comparison (or paired singular values); the upper bound uses the same-mass free estimate. A fixed block has \(T_i=I+a(2\pi in_i+\operatorname{ad}A_i)+O(a^2)\), \(b=I+a\mu+O(a^2)\), \(P=O(a)\) in the pinned Nambu matrix. Consequently \(D_N\) converges on each fixed block to its first-order signed self-adjoint matrix, retaining the noncommuting \(A_i\). Uniform heat trace follows from the displayed spectral count and fixed multiplicity.

For full-sequence convergence assume these limiting fixed blocks have no zero eigenvalues. This is a genuine domain: choose \(|\mu|\) larger than the uniform physical generator perturbation from \(A_i\) by a fixed margin, using the free continuum gap \(|\mu|\). For each block the positive/negative spectral projections then converge. Transport the fixed limiting creation space into the lattice projections by the polar unitary of \(P_NP+(1-P_N)(1-P)\) (well-defined once \(\|P_N-P\|<1\)). This respects the paired Majorana real structure. Use arbitrary compatible bases for the finitely many early exceptions and escaping Nyquist representatives. If a limiting block is singular, the assertion below instead holds along a subsequence on which the zero-block quasifree polarizations converge: only finitely many blocks can be singular by the displayed energy bound; compactness of finite-dimensional compatible polarizations then suffices. A zero-creation-energy block may use any compatible vacuum polarization. This subsequence claim does not establish polarization independence.

## Native onsite and pair prescriptions

Let \(p_c\), \(c=1,2,3\), be the same real onsite canonical row in each color. Put \(X_c=N^{3/2}p_c\); let \(C_{cd,N}=\langle0_N|X_c X_d|0_N\rangle\) at the actual static Gaussian vacuum. The original normalized blade is \(iX_1X_2X_3\). Its Wick cubic and exact local difference are
\[
 \mathcal U_N=i:X_1X_2X_3:_N
 =i\big(X_1X_2X_3-C_{12,N}X_3+C_{13,N}X_2-C_{23,N}X_1\big).
\]
The alternating signs are CAR signs, not eventual continuum constants. In particular the prescription handles off-diagonal color covariance and does not claim any of these coefficients vanish or have a bounded bare limit. At a site the subtraction lives in the onsite Clifford algebra; the static vacuum-dependent coefficients need not be local functionals of the gauge history. Its original balanced partner (fixed Hermitian phase understood) is
\[
 \mathcal W_N(t)=a^{-1}\big(\mathcal U_N(t+a/2)-\mathcal U_N(t-a/2)\big)
             =\int_{-1/2}^{1/2}\partial_t\mathcal U_N(t+a\theta)\,d\theta .
\]
The single-insertion subtraction and transfer derivative commute, since the static vacuum is time invariant.

Consider the actual ordered AP half-transfer with test \(f(s,d)\) smooth up to \(d=0\), \(d=ra>0\), both times strictly inside the reflected half with uniform buffer. Choose smooth \(\rho(d)=1\) near zero, cutoff small enough to preserve the buffer on all subtraction supports. Before differentiation, expand the product of the two Wick cubics by CAR: only cross-contractions between the two ordered triples occur, but any colors can pair. A choice of \(j\) disjoint cross pairs has its exact CAR sign, and the unpaired \(6-2j\) field operators are in a single vacuum-normal product \(B\). Resolve each of \(j\) cross contractions into its actual creation spectral modes; for their energy sum \(E\) the coefficient at shifted times \(t_1=s+d+a\theta,t_2=s+a\phi\) is \(e^{-E[d+a(\theta-\phi)]}\) times its fixed spectral weight. No interaction between the color labels of those mode coefficients is presumed.  The two balanced derivatives give the exact factor
\[
 e^{-E[d+a(\theta-\phi)]}
 (\partial_{t_1}-E)(\partial_{t_2}+E)B.
\]
Separate \(E^b D_b\), \(b=0,1,2\), with \(D_0=\partial_1\partial_2,\ D_1=\partial_1-\partial_2,\ D_2=-1\). For \(j\ge1\), set \(m_{j,b}=3j+b-1\), and replace \(F(s,d)=f(s,d)D_bB(s+d+a\theta,s+a\phi)\) by
\[
 F(s,d)-\rho(d)\sum_{k=0}^{m_{j,b}}\frac{d^k}{k!}\partial_d^k F(s,0).
\]
For \(j=0\) do not subtract. The counterterm is an exact linear functional of the diagonal test jets. For every chosen energy tuple and shift, its \(k\)-th coefficient (before the spectral weights and CAR sign) is the finite original-lattice moment
\[
 \frac{E^b e^{-a(\theta-\phi)E}}{k!}
     a\sum_{r\ge1}(ra)^k\rho(ra)e^{-raE}.
\]
Zero modes are harmless since the time cutoff is compact. The maximal diagonal jet orders per cross-contraction count are 4, 7, 10, in agreement with the flat vacuum lower result, but no assertion here requires them all to be indispensable in each color-mixed channel. At finite \(N\) the operator coefficients can also be taken at a single center clock \(s\): in the \(k\)-jet replace the two shifted external factors by their joint Taylor polynomial in the two shifts through total order \(m_{j,b}-k\).

## Buffered Hilbert–Schmidt convergence with arbitrary color mixing

In each paired momentum block a normalized onsite row \(X_c\) has norm bounded by an absolute constant (Fourier factor \(N^{-3/2}\) was canceled), also after orthonormal Bogoliubov rotation. Thus every spectral weight for a cross-contracted pair is bounded independently of \(N,n\), even off-diagonal. For external modes of a normal product, create first and annihilate last. Multiplying by the half-heat kernel and temporally transporting the modes costs at most \(e^{-\eta\sum_{\rm ext}\omega}\) in Hilbert–Schmidt norm, times the original free AP partition square root, for a positive common time buffer \(\eta\). Indeed a creation mode acquires \(e^{-(L-t)\omega}\) when the half-length \(L=1/2\) heat passes it, and annihilation costs \(e^{-t\omega}\); each unheated CAR factor has norm at most one. Any fixed number of derivatives adds only powers of individual energies. This bound is uniformly summable over all external blocks, independent of color and Wick pairing, by the lower spectral bound.

For internal tuples, \(aE\le C'\) and \(e^{-a(\theta-\phi)E}\) is bounded. Taylor remainder supplies \(d^{3j+b}\) where \(\rho=1\); off that neighborhood the same bound holds after increasing the constant. The exact positive geometric estimate \(a\sum_{r\ge1}(ra)^q e^{-raE}\le C_q E^{-q-1}\) for \(E>0,\,aE\le C'\) then leaves \(O(E^{-3j-1})\). For large centered momentum radius \(R\), \(E\ge cR-jC_A\); there are \(O(R^{3j})\) absolute tuples in a dyadic shell, so the ultraviolet tail sums as \(O(R^{-1})\). Bounded shells including zero cost only bounded support. \(j=0\) is an external heat-controlled Riemann sum. For the literal single-clock jets, the absolute coefficient before subtraction has summed growth \(O(a^{-(m_{j,b}-k)})\) when \(k<m_{j,b}\), and \(O(1+|\log a|)\) at equality, by the same geometric bound and shell count up to \(R=O(1/a)\). Their external shift Taylor remainder is \(O(a^{m_{j,b}-k+1})\), so the two prescriptions differ by \(O(a(1+|\log a|))\) in the buffered norm.

On a fixed finite collection of paired blocks the signed generators, chosen polarizations, row coefficients, and original Riemann sums converge. Individual energy eigenvectors inside a degeneracy need not converge: sums over them are finite matrix functions and the channel coefficients use the unprojected positive-branch covariance. The Fock spaces embed as vacuum-preserving subspaces of the direct-sum limiting creation blocks. Heat kernels converge in Hilbert–Schmidt norm by finite-block convergence and the uniform summable bound on occupation of high modes. The uniform internal and external bounds now remove the mode cutoffs and prove norm convergence of the fully subtracted AP half-transfer including nonvacuum sectors. Division by the original positive AP partition square root has a nonzero limit by the same Fock heat trace argument. Every finite Gram of these subtracted histories converges to a positive-semidefinite Gram.

This is an explicit operator-valued extension on actual static noncommuting Gaussian Wilson histories, not an interacting claim. The onsite linear mixing and the time-diagonal destination both matter. Nothing here proves one common subtraction on time-dependent or fluctuating gauge histories, let alone compatibility with the native supercurrent Ward hierarchy. The exact companion compares the full mixed-color CAR Wick expansion with direct original finite Fock multiplication and checks the contact-degree arithmetic. The replay passed 8,524 exact checks, including 44 mixed-color coefficient fixtures with nonzero off-diagonal pairings.
