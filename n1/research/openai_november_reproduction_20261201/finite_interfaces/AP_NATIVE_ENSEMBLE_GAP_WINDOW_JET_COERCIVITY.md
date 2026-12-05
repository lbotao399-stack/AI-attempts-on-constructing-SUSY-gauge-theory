# Native AP ensemble jet coercivity from physical gap-window moments

Use the full original Wilson–Majorana physical transfer on the Gauss-projected space, with ordinary AP vacuum normalization, as in AP_GRADED_OS_POSITIVE_ENERGY. Use a single supported gauge-invariant positive-time word of either parity, including its exact pin, clover and contact factors inside its support. The reflected copy is its original complete coherent adjoint. No fixed gauge histories are selected, reflected exteriors are not mixed by hand, and no new line is placed across the reflection plane. The construction supplies a finite-data sufficient test for a quantitative lower Gram bound on the **actual physical ensemble**. It does not assert that the required interacting data have been measured.

## Moment data from actual positive-time words

With \(H\ge0\) the cutoff physical transfer Hamiltonian and \(\mathcal Z\) the actual ordinary AP trace, use
\[
 B_u=e^{-uH} M e^{-(g-u)H}/\sqrt{\mathcal Z},
 \qquad D=H_{\mathrm L}-H_{\mathrm R}.
\]
Here \(g\) is the fixed total exterior gap and \(M\) is the complete word slab. Translating its support by \(ja\) gives \(B_{u+ja}=\exp(-jaD)B_u\); \(a>0\) is a genuine allowed lattice time step or integer multiple thereof, with every translated support in the strict interior. Negative spectral gaps are retained. Write \(\mu(E)=\|\mathbf1_E(D)B_u\|_2^2\), and set
\[
 X_a(\lambda)=\frac{e^{-a\lambda}-1}{a},\qquad \nu=(X_a)_*\mu,\qquad m_k=\int x^k\,d\nu(x).
\]
Let \(\mathcal D^i_a M\) denote the original linear combination of \(i+1\) translated supported words with forward coefficients \(a^{-i}(-1)^{i-j}\binom ij\). Its half amplitude is \(X_a(D)^i B_u\), so the genuinely reflected jet Gram satisfies \(G_{ij}=m_{i+j}\). To obtain moments through order \(2r+2\) it suffices to use jets through \(r+1\), with \(i+j=k\) on each needed antidiagonal. There is no need to shift by \(2r+2\) steps on either half. The equality is on the original gauge-invariant Hilbert space; a gauge-variant color dipole killed by the Gauss projector cannot supply the required moments.

## Certified lower mass in an actual gap window

For an interval \(I=[l,u]\), \(l<u\), form the finite localizing matrix from these moments:
\[
 (L_I)_{ij}=(l+u)m_{i+j+1}-m_{i+j+2}-lu\,m_{i+j},\quad 0\le i,j\le r .
\]
For any real polynomial \(R=\sum_{i=0}^r r_i x^i\), \(F=(x-l)(u-x)R(x)^2\) is nonpositive everywhere outside \(I\). On \(I\), it is at most
\[
 C_{I,R}=\frac{(u-l)^2}{4}
 \left(\sum_i |r_i|\max(|l|,|u|)^i\right)^2 .
\]
Consequently, whenever \(r^T L_I r>0\),
\[
 \nu(I)\ \ge\ w_I:=\frac{r^T L_I r}{C_{I,R}}>0 .
\]
Equivalently this addresses an actual transfer gap window under the inverse \(X_a\) when \(I\) is chosen inside the transform range; endpoints outside the range can also be intersected with it. The bound is valid on the entire doubled gap spectrum, including both signs and arbitrary tails: omitting off-window tails could only *increase* the polynomial integral. No auxiliary spectral cutoff or reconstruction of a thermal Pfaffian is used. For directed data, let \(F=\sum f_k x^k\) and \(m_k\in[\tilde m_k-\eta_k,\tilde m_k+\eta_k]\). The numerator admits the exact lower certificate \(\sum f_k\tilde m_k-\sum |f_k|\eta_k\). Numerical extraction of a trial \(R\) is permitted, but only this directed lower test certifies the mass. A nonpositive \(L_I\) for one finite moment budget is not a proof of zero mass.

## Quantitative strict ensemble Gram and continuum scaling

Take \(q\) disjoint ordered intervals \(I_1,\ldots,I_q\) with distances \(\eta_{ij}=\inf_{x\in I_i,y\in I_j}|x-y|>0\) and certified masses \(w_i>0\). The determinant identity for the first \(q\) jet amplitudes is
\[
 \det G=\frac1{q!}\int_{\mathbb R^q}
       \prod_{i<j}(x_i-x_j)^2\,d\nu^{\otimes q}
 \ \ge\ \prod_i w_i\prod_{i<j}\eta_{ij}^2 .
\]
The identity follows by expanding two Vandermonde determinants (the integrability required is only the stated finite Gram moments). The lower bound uses all \(q!\) perms of distinct windows; every other term is nonnegative. Thus if its actual trace \(\sum_{i=0}^{q-1}m_{2i}\) is at most \(C_{\rm tr}\),
\[
 \lambda_{\min}(G)\ \ge\
 \frac{\prod_i w_i\,\prod_{i<j}\eta_{ij}^{\,2}}{C_{\rm tr}^{\,q-1}} .
\]
This preserves the scale of the original interacting word: if the measured window masses are at least \(c_i Z_{\rm pin}\) and the measured trace at most \(C Z_{\rm pin}\), the lower bound is of order \(Z_{\rm pin}\), not \(Z_{\rm pin}^{q}\). Multiplying the entire test by a common renormalization is accounted for homogeneously. For physical windows inside \(|\lambda|\le K\) with separation \(\delta_{ij}\), their transformed gaps have \(\eta_{ij}\ge e^{-aK}\delta_{ij}\) by the mean-value theorem. Hence the estimate is uniform in the ultraviolet time step for fixed \(q,K\), assuming uniform certified masses and trace at the native normalization. The same test with transform \(x=e^{-b\lambda}\) and unscaled words proves strict conditioning for \(q\) positive clocks in arithmetic progression with physical spacing \(b>0\). The proof does not identify which words or windows survive on the actual interacting critical trajectory.

At fixed finite cutoff a strictly positive jet Gram is impossible if the physical gap measure is supported on fewer than \(q\) distinct gaps: the annihilating polynomial gives an exact null combination. Conversely, finite positive moments and at least \(q\) distinct support points imply strict Gram (a polynomial of degree \(q-1\) cannot vanish on all those points). The window certificate above is designed to identify usable support plus scale from actual signed-to-positive physical Gram data, not from mere finite absence of exact zeros.

This is an ensemble coercivity **criterion**, not a proof of interacting data, compactness, support at the actual critical mass, or closure of X4. The fixed-history \(N^{-5}\) dipole Gram does not supply the needed ensemble localizing numerators. The next executable measurement is \(q=2\) on one original gauge-invariant word, using distinct physical gap windows and evaluating a directed localizing test on the full AP measure. Evaluate any boundary or literal fixed-slice contact prescription separately.

Companion replay: 9,010 exact integer comparisons, 170 finite spectral fixtures. It verifies localizing-polynomial identities, directed certificates on separated windows, exact signed gaps in Cauchy–Binet, the trace/determinant bound ingredients, and finite-support null combinations. The fixtures are algebra tests, not physical ensemble calculations.


## Unconditional finite physical example: three independent even jets

There is one strict full-ensemble instance that needs no measured windows. Take the local even spatial plaquette insertion \(F(U)=2+\tfrac12\operatorname{ReTr}U_p\), with four distinct bonds and the entire time insertion strictly inside the positive half. It is gauge invariant, bounded, selfadjoint, and \(F\ge I\). Since it is scalar multiplication, it commutes with the slice dressing and corresponds to the actual original supported scalar marked word. In the native factorization \(T=A^{1/2} K A^{1/2}\), the spatial Wilson and positive fermion slice dressing \(A\) is bounded and invertible on each finite cutoff in the positive-slice mass domain. The full link Wilson convolution \(K\) is positive, compact and injective at \(\beta>0\). Indeed each one-link spin-\(j\) Fourier multiplier is a positive constant times \(I_{2j+1}(\beta)/\beta\): using the class angle \(\theta\), integration by parts transforms \(\int_0^\pi e^{\beta\cos\theta}\sin\theta\sin((2j+1)\theta)d\theta\) into \((2j+1)/\beta\) times the cosine Fourier coefficient of \(e^{\beta\cos\theta}\), positive by its series in \(e^{\pm i\theta}\). Smoothness of the finite product kernel gives Hilbert–Schmidt compactness (the fermion Fock tensor factor is finite dimensional). Gauge projection commutes with the full transfer and the restriction to the nonzero physical invariant subspace retains positivity, compactness and injectivity.

For every real \(c\), the level \(F=c\) is product-Haar-null: fix all links except one of the distinct plaquette links, and its product around that plaquette is still Haar with the continuous SU(2) class-angle law. Hence multiplication by \(F\) has no eigenvectors, even in the physical subspace of the Haar/Fock Hilbert space. If \(F\) lacked all transfer matrix elements between distinct eigenvalues of \(T\), compactness and injectivity of \(T\) would make every nonzero finite-dimensional transfer eigenspace invariant under \(F\). Its selfadjoint restriction would have an eigenvector, contradiction. Thus some \(F_{ij}\ne0\) links distinct transfer energies. Selfadjointness gives \(F_{ji}\ne0\) as well. The physical spectral measure of \(D\) in \(B_u(F)\) therefore has positive atoms at both \(\pm(E_i-E_j)\), since its finite-cutoff thermal dressing factors are strictly positive. Also \(F\ge I\) gives a strictly positive gap-zero weight. It follows that the first three actual thermal jet amplitudes are linearly independent and their physical reflected Gram strictly positive at each eligible finite cutoff, including full gauge and fermion integration. The argument uses no fixed-field inference. It gives no cutoff-uniform size for the two nonzero-gap masses, proves nothing about a specified odd or SUSY word, and is not a joint limit claim.


### Explicit native commutator witness (still not a renormalized margin)

There is also a direct link-kinetic witness of the nonzero commutator. In the physical space before slice dressing choose the constant link function times a gauge-singlet Fock vacuum \(\xi_0\), and the plaquette character half-trace \(f_p=F-2\) times that same vector. They are eigenvectors of \(K\) with distinct eigenvalues \(\lambda_0^{L}\) and \(\lambda_{1/2}^{4}\lambda_0^{L-4}\), where \(L\) is the number of spatial links and \(\lambda_j\) its genuine per-link spin multiplier. The four plaquette factors are all fundamental representations, even for inverse orientations. Strict \(\lambda_{1/2}<\lambda_0\) follows directly by taking the integral of the normalized character \(f(q)=\tfrac12\operatorname{ReTr}q<1\) almost everywhere against the strictly positive kinetic density. The Haar norm of \(f_p\xi_0\) is \(1/2\). Since \(F\) commutes with \(A^{1/2}\), the ordinary commutator satisfies
\[
 [T,F]=A^{1/2}[K,F]A^{1/2},\qquad
 \|[T,F]\|\ \ge\
 \frac{\lambda_0^{L}\bigl[1-(\lambda_{1/2}/\lambda_0)^4\bigr]}{2\|A^{-1}\|}.
\]
This is a nonzero exact finite-cutoff bound for the original ensemble operator and physical Gauss subspace. It is not a lower bound for the **thermal reflected** gap mass: both ends of a transition there retain their original AP heat factors, and replacing either by an identity or an inverse norm is unjustified. The gap-window test above is intended for that distinct quantitative step.


## Strict finite odd ensemble Grams for local gauge-dressed cubic tests

There is a separate full-ensemble strictness family in the odd sector, not an energy-window or continuum result. Fix one local spin-orbital label at site \(x\) and take the legitimate normal-ordered color-singlet coherent insertion \(\epsilon_{abc}\bar\psi_{x,a}\bar\psi_{x,b}\bar\psi_{x,c}\) at one positive-time slice. Its bare Fock creation operator \(C^\dagger\) is the product of three distinct color creators, with the fixed nonzero antisymmetric multiplier. It preserves Gauss invariance because adjoint \(SU(2)\) acts on the three colors by a determinant-one rotation and the orbit label is unchanged. For the exact pure-bar coherent tape, its spatially dressed insertion on a slice is \(\widehat C=A^{1/2}C^\dagger A^{-1/2}\), by the same \(F[\bar\psi^3]=F C^\dagger\) ordering as the original coherent source theorem (a fixed overall sign does not matter). This is one supported word; no multiplication of separately dressed fermionic pins or boundary collision rule is used.

Use a fixed genuine spatial plaquette scalar \(F_p=2+\tfrac12\operatorname{ReTr}U_p\) and test the \(q\) genuine supported words \(F_p^j\widehat C\), \(0\le j<q\). Multiplication by \(F_p\) is scalar on the Fock fibers, so the coefficient remains in the original marked multiplication at that slice. For any nonzero polynomial \(P\) of degree \(<q\), evaluate \(P(F_p)\widehat C\) on the physical vector \(A^{1/2}\xi_0\) with the constant link function and gauge-singlet Fock vacuum \(\xi_0\). The output is \(P(F_p) A^{1/2} C^\dagger\xi_0\), nonzero in the physical Hilbert space: the Fock vector is nonzero, the slice dressing is invertible, and \(P(F_p)\neq0\) almost everywhere by the diffuse plaquette law. Thus the marked operators are linearly independent. Strictly positive unmarked powers of the original injective selfadjoint \(T\) have zero kernel and dense range, so \(M\mapsto T^j M T^k\) is injective on bounded marked operators when both powers are positive. The original normalized reflected AP Gram of these odd words is therefore strictly positive for every finite \(q\) at every admissible finite cutoff. It is the full physical ensemble ordinary trace, not a statement about reflected subsets of gauge histories. Odd/even blocks remain exactly orthogonal by parity.

This tests genuine local color-singlet odd words, but does not infer a lower bound at the desired continuum normalization or independence of clock translates of the particular canonical cubic tested elsewhere. The family here varies the gauge scalar dressing at one supported time. It does not use a literal fermion product on the reflection plane.
