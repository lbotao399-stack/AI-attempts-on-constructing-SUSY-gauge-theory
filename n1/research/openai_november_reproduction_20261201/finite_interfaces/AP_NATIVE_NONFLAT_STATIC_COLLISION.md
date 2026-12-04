# Nonflat homogeneous Wilson histories retain the local odd collision obstruction

Consider the **original** finite Wilson–Majorana matter transfer at a fixed time-independent spatial gauge history \(U_i(x)=U_i\), with no temporal gauge twist, the ordinary AP trace, and \(a=1/N\). Use \(|m_N|\le a\), and suppose \(\|\operatorname{Ad}U_i-I\|\le K a\), with \(K\) fixed. The gauge weights of this fixed history are the same scalar at each clock and cancel in its normalized AP mark. There is no spatially local Gauss projection and no assertion about integration over Wilson gauge histories. The domain is genuinely nonflat: for example take the fundamental quaternions
\[
 q_i=\frac{(1-t^2,\;2t\, e_i)}{1+t^2},\qquad t=a/4,\qquad i=1,2,\qquad q_3=1.
\]
Their \(12\) plaquette commutator is not central: \(q_1q_2-q_2q_1\) has a nonzero \(e_3\) term and \(q_1q_2+q_2q_1\) has a positive scalar term. The adjoint bound holds with \(K=1\) because \(\|\operatorname{Ad}q_i-I\|=2|v_i|\le4t\). Their commutator plaquette has nonzero continuum curvature at order \(a^2\).

Take the same unit real onsite Clifford row of each color, \(p_j=p_j^\dagger\), \(\{p_i,p_j\}=2\delta_{ij}I\), and the original canonical blade \(U=i p_1p_2p_3\). Scale it by \(a^{-9/2}\), and make its balanced Hermitian partner \(W\) by the original half-clock difference \(a^{-1}[U(s+a/2)-U(s-a/2)]\) with its fixed conventional phase, scaling once by \(a^{-9/2}\). Use an ordered positive-side pair with time-gap smear \(f(s,d)=\chi(s)d^k\rho(d)\), \(\rho=1\) near zero, \(\chi\ge0\) of positive integral, both supported with endpoints strictly inside the reflected half. For every fixed nonnegative integer \(k<10\) its AP reflected **norm** has a lower divergence \(c_k N^{10-k}\); at \(k=10\) it diverges at least \(c\log N\). In particular, no subtraction supported only on the first ten diagonal jet orders \(0,\ldots,9\) can remove all divergences for this test class on these actual nonflat histories. This is a necessity result without a claim of new gauge-covariant full contact extension; the finite nonflat contractions can mix colors and need not be the free color channels.

## Native one-particle perturbation with the correct lattice scaling

In the pinned canonical density theorem, set \(b=4+m-\tfrac12\sum_i(T_i+T_i^\dagger)\), \(P=i\sum_i(\epsilon\sigma_i)(T_i-T_i^\dagger)/2\), and
\[
 S=\begin{pmatrix}I&P^\dagger\\0&I\end{pmatrix}
       \operatorname{diag}(b,(b^{-1})^T)
       \begin{pmatrix}I&0\\P&I\end{pmatrix}.
\]
This is the exact Nambu conjugation matrix of the fixed-background Gaussian density \(F_\kappa\), with \(\kappa=(8+2m)^{-1}\). It is positive Hermitian and its logarithm, after the sign or transpose associated with the creation convention, has the actual positive and negative one-particle energies as eigenvalues. Translation invariance here is genuine even when the color matrices do not commute. Fourier–Nambu representation groups a momentum and its conjugate into the same finite real mode system; signed generator comparisons may be taken per paired block or on their orthogonal direct sum. Comparing with \(m=0,U_i=I\),
\[
 \|b-b_0\|\le (1+3K)a,\quad
 \|P-P_0\|\le3K a,\quad
 \|b\|\le8,\quad b\succeq\tfrac12I,\quad \|P\|\le3
\]
for large \(N\). Both triangular factors and inverses have norm at most four. The diagonal block is bounded above by eight and below by \(1/8\), so \(S,S_0\succeq I/128\). Telescoping the product, and using \(\|b^{-1}-b_0^{-1}\|\le4\|b-b_0\|\), gives \(\|S-S_0\|\le 64(1+6K)a\). The positive-log integral (subtract the two resolvents and integrate their product) gives
\[
 \|\log S-\log S_0\|\le L_K a,\qquad
 L_K=8192(1+6K).
\]
These operator-norm bounds have no volume cost. Per momentum block the free eigenvalues are \(\pm E_N(2\pi n/N)\) from the exact Wilson dispersion, and after dividing by \(a\), the interacting-background eigenvalues are each within \(L_K\) of the corresponding sorted free ones. In particular all physical mode energies are bounded below by \(c\|n\|_\infty-L_K\) for some \(c>0\), using the full Wilson mesh estimate, and are nonnegative by the definition of creation energy. The AP thermal partition after setting vacuum energy zero is uniformly bounded above by
\[
 \exp\!\left(C_{\rm mult}\sum_{n\in\mathbb Z^3}
                       e^{-\max(0,c\|n\|_\infty-L_K)T}\right),
\]
with fixed spin/color multiplicity and circumference \(T\) (take \(T=1\) for the same units as the benchmark). Thus one actual vacuum matrix element lower bounds the reflected norm up to a fixed positive constant. No use of a zero-temperature normalization is made. Ground modes, if degenerate, can be assigned any CAR vacuum on their paired zero blocks.

## Uniform three-creation norm on a whole momentum shell

For a centered inversion-symmetric shell \(B_R=\{n:R\le\|n\|_\infty<2R\}\) with \(2R\le c_0N\) for a sufficiently small fixed \(c_0\), the dimensionless free signed one-particle generator has a gap \(g_R\ge c R/N\). It also has maximum magnitude \(\le C R/N\) by the exact dispersion, using \(\cosh E-1\) and the elementary sine and cosine bounds. Let \(Q_R\) be the full Fourier–Nambu shell and \(P_R^+\) the creation projection for the actual generator in that shell; \(P_{0,R}^+\) is its free counterpart. When \(\delta=L_K a<g_R\), both shell generators avoid zero by at least \(g_R-\delta\). The difference of their sign resolvents satisfies
\[
 \|P_R^+-P_{0,R}^+\|\le
 \frac{\delta}{2\pi}\int_{\mathbb R}\frac{dt}{(g_R-\delta)^2+t^2}
 = \frac{\delta}{2(g_R-\delta)}.
\]
The sign formula is the symmetric integral of \((D-itI)^{-1}\) for a self-adjoint signed generator \(D\), followed by the resolvent identity; the difference is absolutely integrable. For \(R\ge C_K\), take the right side \(\le1/8\). The actual physical creation energies in that shell are then between \(c' R\) and \(C'R\).

Let \(r_i\) be the coefficient column of \(p_i\) in the normalized complex Nambu basis; \(\|r_i\|^2=2\). The total shell Gram on three rows is exactly \(2\alpha_R I_3\), \(\alpha_R=|B_R|/N^3\). This is just the onsite Fourier weight, before Bogoliubov rotation. The free positive shell Gram is \(\alpha_R I_3\): distinct colors are orthogonal, and Majorana conjugation exchanges the free positive and negative eigenspaces in an inversion-stable shell, preserving each real row's contribution. The actual Gram satisfies
\[
 [\langle r_i,P_R^+ r_j\rangle]_{i,j}
   \succeq (1-2\|P_R^+-P_{0,R}^+\|)\alpha_R I_3
   \succeq \tfrac34\alpha_R I_3.
\]
The lower bound is relative even when \(\alpha_R\to0\); the factor \(\alpha_R\) comes from using the shell-restricted rows on both sides of the perturbation, not the full norm of an onsite source. The original blade's vacuum to three-creation component, all three excitations in this shell, is the exterior product of their three projected creation vectors. This follows directly by normal ordering the three linear factors: all terms accruing an internal CAR contraction have only one creation and are orthogonal to the three-creation sector. Thus the exact squared norm of this component is the Gram determinant, at least \((3\alpha_R/4)^3\). No phase cancellation within the blade or assumption of color-diagonal nonflat propagation is needed.

## Original first clock and dyadic accumulation

For the normalized source the shell vacuum-to-three-particle weight is at least \(c N^9\alpha_R^3\), i.e. \(c|B_R|^3\). For an intermediate state at total physical energy \(e\) put \(w=ae\). Balanced insertion multiplies its squared matrix element by \(4a^{-2}\sinh^2(w/2)\), and the original ordered clock contributes \(e^{-rw}\), \(d=ra\), with the same AP thermal vacuum channel. All such vacuum-channel contributions have a common sign fixed by the phase of the two balanced insertions, so the magnitude is a sum of positives; using only the three-creation projectors is a lower bound. At the true first lattice lag the combined coefficient, including \(a(ra)^k\), is exactly \(a^{k-1}(1-e^{-w})^2\). To show \(N^{10-k}\) take one shell \(R\) of fixed small fraction of \(N\), with \(\alpha_R\) bounded below and \(w\) bounded below by a positive constant. This first lag lies where \(\rho=1\) for large \(N\); the center sum \(a\sum_s\chi(s)\) stays positive.

To see the logarithm at \(k=10\), take all disjoint dyadic \(R\)'s with \(R\ge C_K+C_\rho\), \(R\le c_0 N\), so every shell's energies obey \(e\asymp R\), \(w\le1/2\), and \(2/e\) lies inside the region \(\rho=1\). At each of its energies keep actual integers \(r\) with \(1\le rw\le2\); at least a constant times \(w^{-1}\) exist. The balanced multiplier is at least \(e^2\), \(d\ge1/e\), and \(e^{-rw}\ge e^{-2}\). The combined ordered-time sum is at least a constant times \(e^{1-k}\) per unit spectral weight. Each shell therefore supplies \(c R^{10-k}\) since \(|B_R|\asymp R^3\). All-shell three-particle projectors are orthogonal for disjoint one-particle shells and reduce the actual free-Gaussian Hamiltonian. The vacuum matrix entry has at least a fixed positive contribution per shell for \(k=10\), producing the stated logarithm. This proves the full reflected-norm obstruction independently of other nonvacuum components and from an actual family of nonflat Wilson histories. The upper or renormalized interacting contact problem, including same-blade internal contractions, remains open.

The companion checks the explicit nonflat quaternion history, norm-constant arithmetic, first-lag identity, centered shell count and scale bounds, and the CAR exterior-sector formula including lower-grade terms by exact rational arithmetic. It does not simulate an interacting gauge ensemble.

## Stronger theorem: spatial homogeneity is not required

The same lower divergences hold for **any time-independent spatial background** with
\[
 \sup_{x,i}\|\operatorname{Ad}U_i(x)-I\|\le K/N,\qquad |m_N|\le1/N,
\]
in a common fixed trivialization, not merely constant links or a gauge transform of a constant history. Time independence, trivial temporal seam and the stated canonical onsite mark are retained. The operator bound from the native \(S\) formula persists, because the difference of each covariant shift from the free shift is a multiplication operator of norm at most \(K/N\) composed with a unitary shift. Write \(D,D_0\) for the corresponding physical signed Nambu generators, with positive branch the creation branch. We have \(\|D-D_0\|\le L_K\) on the entire one-particle space, without any simultaneous eigenbasis. Sorting singular values gives \(s_j(D)\ge\max(0,s_j(D_0)-L_K)\); the paired Nambu singular values include every actual creation energy (and the possible zero modes). Thus the same uniform AP vacuum-weight bound follows from the free spectral count even without momentum labels for the background.

For the free model take \(c,C>0\) so that the centered shell \(B_R\) has physical energies in \([cR,2CR]\) throughout \(2R\le c_0 N\). Choose a fixed smooth scalar \(0\le g\le1\), supported in \([c/2,4C]\), equal to one on \([c,2C]\). With the normalized Fourier transform of \(g\), set \(C_g=\int |t\widehat g(t)|\,dt/(2\pi)\), for the convention \(\widehat g(t)=\int e^{-itx}g(x)dx\). Duhamel for the unitary one-particle groups gives
\[
 \|g(D/R)-g(D_0/R)\|\le C_g L_K/R.
\]
Indeed the difference \(e^{itD/R}-e^{itD_0/R}\) is the integral of a product of two unitaries and \((D-D_0)/R\) over a signed time interval of length \(|t|\). No spectral perturbation theorem for a discontinuous projection is used. Let \(J:\mathbb C^3\to\) Nambu space be the three native onsite rows, \(\|J\|=\sqrt2\). The least singular value of \(g(D_0/R)J\) is at least \(\sqrt{\alpha_R}\), because the full free positive shell contribution already has Gram \(\alpha_R I_3\). Consequently the least singular value of \(g(D/R)J\) is at least
\[
 \sqrt{\alpha_R}-\sqrt2 C_g L_K/R\ge\tfrac12\sqrt{\alpha_R},
 \qquad N^{3/4}\le R\le c_0 N/2
\]
for all sufficiently large \(N\), uniformly on the indicated backgrounds. In the last step use \(\alpha_R\gtrsim(R/N)^3\) and \(N^{3/2}/R^{5/2}\le N^{-3/8}\). For \(Q_R\) the actual one-particle spectral projection onto positive physical energies in \([cR/2,4CR]\), one has \(g(D/R)^2\preceq Q_R\) by functional calculus. Thus the Gram of the actual projected creation vectors is at least \(\alpha_R I_3/4\), giving squared three-particle shell norm at least \(\alpha_R^3/64\).

Take \(R\)'s separated by a fixed ratio \(b>8C/c\), so the actual energy bands and their all-three-particle subspaces are disjoint. There are \(\Omega(\log N)\) such windows between \(N^{3/4}\) and a fixed small fraction of \(N\); choose the fraction small enough that all dimensionless three-particle gaps used in the geometric-clock estimate obey \(w\le1/2\). The original nearest-clock and geometric-clock lower arguments apply as written to these non-Fourier actual spectral subspaces, with different fixed constants. This removes translation invariance without replacing the full disorder by independent momentum blocks or averaging gauge histories. It still gives no result about an arbitrary time-dependent history, pointwise gauge transformations leaving this trivialization, the full Haar ensemble, or a critical mass of order \(1/\log N\).

The additional replay checks positive-window spacing and exact scale comparisons, not a numerical diagonalization of every inhomogeneous transfer.

## Running bare masses, including order \(1/\log N\)

Compare to the translation-invariant free Wilson transfer at the **same** bare mass \(m_N\), rather than paying \(|m_N|N\) in the operator perturbation. All common matrix bounds hold for \(|m_N|\le1/2\): in particular \(b\succeq I/2\), \(\|b\|\le8\). The native one-particle signed physical log difference is now at most \(49152K\), since the mass cancels in \(b-b_{0,m}\), and the two spatial-shift differences each cost \(3K/N\).

For clarity the exact free relation for the same mass uses \(M=m_N+\sum_i(1-\cos k_i)\) and
\[
 \cosh E(k,m_N)-1=\frac{M^2+\sum_i\sin^2 k_i}{2(1+M)}.
\]
Put \(x=\|k\|_\infty\) in centered representatives. If \(x\le\pi/2\), \(\sin^2 x\ge4x^2/\pi^2\); if \(x\ge\pi/2\), then \(M\ge1/2\) and \(M^2\ge x^2/(4\pi^2)\). The denominator is bounded above and bounded away from zero, and \(E\) is bounded above uniformly over the compact symbols. Since \(\cosh E-1\le C E^2\) on that bounded interval, \(N E(k,m_N)\ge c\|n\|_\infty\) uniformly in these bare masses. In the other direction \(E\le C(|m_N|+x)\) by \(\cosh E-1\ge E^2/2\) and the elementary upper bounds for sine and \(1-\cos\). It follows that for every \(R\ge N|m_N|\), the same fixed smooth-window argument holds in the range \(N^{3/4}\le R\le c_0N/2\) with adjusted universal window constants. The thermal vacuum normalizer is again uniformly bounded by singular-value comparison to this massive free operator; no massless physical dispersion is being assumed.

For every \(|m_N|\le1/2\), a last shell \(R\asymp N\) supplies the original first-lag lower bound \(c_k N^{10-k}\) for \(k<10\), including the fixed heavy endpoint. For this first-lag bound alone use the uniform compact upper bound \(E\le C\), hence the physical band \(e\asymp R\) at \(R\asymp N\) with no restriction \(R\ge N|m_N|\). For a sequence \(m_N\to0\), the \(k=10\) lower bound supplied by disjoint windows is
\[
 c\,\log\!\left(\frac{N}{\max(N^{3/4},\,N|m_N|)}\right)-C_K .
\]
Thus it is \(\Omega(\log N)\) under polynomial bare mass decay, and in particular \(\Omega(\log\log N)\) at the strict-strip order \(|m_N|=O(1/\log N)\), even without spatial translation invariance. The difference in rates reflects the range of high-energy windows used by the bound. These are frozen undynamical backgrounds; the strict-strip example is not an interacting near-pole trajectory and makes no claim about its collision upper bound or continuum counterterms.
