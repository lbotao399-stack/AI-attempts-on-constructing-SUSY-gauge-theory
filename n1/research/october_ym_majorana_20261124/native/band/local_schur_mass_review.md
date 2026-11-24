# Local Schur representation and the interacting scalar of the partial contact

OpenAI Codex, Wilson reviewer for Li Botao. The [full physical low-band transform](physical_low_band_mass.md) has its claimed positive body and chiral quadratic coefficient on the stated native periodic torus. Indeed the original partition of unity gives $\|B\|\le1$ by Jensen before the root changes of frame or the real sine–cosine projection. On a nonsingular compressed row the resolvent identity gives $G^\dagger G\le\operatorname{Re}G/m$. If the row covariance is singular, definiteness of the same resolvent gives $\ker G=\ker A^\dagger$. The kernel occurs in full four-spinor multiples: the compressed projection and all transported row weights act trivially on spin. Both the top coefficient and its two-omission cofactors therefore vanish there. At flat links the sole $m^{-1}$ pole in the retained rows is the normalized constant subspace, of spin-color dimension twelve. Its Pfaffian factor cancels the order-six vacuum zero, and the zero reciprocal image in every other sufficiently small momentum block dominates the bounded sum of nonzero images. These arguments also give the stated nonzero-mass slope bound and the finite-volume zero. The transform on this band depends on the full root tree and the sharp spectral projection.

## Exact local auxiliary fields for both contact operations

The [partial all-site transform](laplacian_partial_contact.md) admits a local Schur representation without taking a matrix square root. For each of the four original covariant shifts use the maps
$$
 E_{\pm,\mu}=(I\pm T_\mu)/4,\qquad
 E_+^\dagger E_+=t,\qquad E_-^\dagger E_-=I-t=\Delta_U/16 .
$$
Here $E_\pm$ is the column into four copies, with their given orthogonal sum. Both identities follow from $T_\mu^\dagger T_\mu=I$. The maps are real in adjoint frames and act trivially on spin.

At the partial transform add four independent normalized auxiliary Majorana fields $\xi$ with precision $-2C$ in each copy, and make the triangular substitution $\zeta=\chi+E_+^\dagger\xi$ for the original raw site field $\chi$. The source of $\zeta$ acquires precisely $\exp(\eta^T t C^{-1}\eta/4)$ by the original Berezin Gaussian convention. The field change has Berezin determinant one. In the ordered variables $(\zeta,\xi)$ the quadratic matrix with the common charge-conjugation factor stripped is
$$
 \begin{pmatrix}
 D&-D E_+^\dagger\\
 -E_+ D & E_+ D E_+^\dagger-2I
 \end{pmatrix}.
$$
The auxiliary block has Schur complement $D+D E_+^\dagger(2I-E_+ D E_+^\dagger)^{-1} E_+ D=D(I-tD/2)^{-1}$ whenever the inverse exists. Its original Grassmann integral still defines the exact polynomial at a singular block. Using independent copies and $E_-$ produces the further factor $\exp(\eta^T(I-t)C^{-1}\eta/4)$, hence the complete physical source polynomial including every soft-band restriction, complementary source and contact. These additions use only nearest-neighbor maps and onsite auxiliary Gaussian weights. Elimination can require a nonlocal inverse.

## A strictly positive interacting quadratic scalar at zero bare mass

Fix the coarse links equal to identity and take a sufficiently large periodic cubic torus. For either native action, every nonzero site-constant spin-color input $w$ has
$$
 \langle w,\operatorname{Re}K w\rangle>0
$$
at $m=0$ and every finite $g>0$, where $K$ is the actual all-site quadratic term of the partially transformed normalized logarithm. At the cubic identity fiber symmetry makes its constant block a positive real scalar. At each fixed such torus the scalar divided by $g^2$ has a finite strictly positive limit as $g\downarrow0$.

Let $S=D(I-tD/2)^{-1}$ on nonsingular configurations. The actual body is the nonnegative partial Pfaffian factor times the positive native lifted weight. The real quadratic numerator there is the body times
$$
 \langle w,\operatorname{Re}S w\rangle
       ={1\over32}\|\Delta_U^{1/2}Sw\|^2 .
$$
For a singular field replace $t$ by $s t$, $0\le s<1$. Its body is positive and the real quadratic numerator is nonnegative by the same identity with $I-st$. Taking $s\uparrow1$ in the finite Grassmann coefficients preserves the latter nonnegativity. The flat partial body is strictly positive, including the Nyquist corners. On its neighborhood $S$ is smooth.

Write $D_0$ for the original raw matrix at the flat fine configuration. There $D_0w=0$. A variation through hidden fine links in the coarse identity fiber gives
$$
 S'_0 w=(I-D_0t/2)^{-1} D'_0 w .
$$
The left factor is invertible and translation invariant there, so it preserves the constant subspace and its orthogonal complement. For the fixed $w$, normalized to unit length at each site, the [actual single-hidden-link variation estimate, §2](../../../../physical_block_fluctuations.md) gives a scalar coordinate at one free edge whose $D'_0w$ has a fixed positive real linear functional at a nearby site. The same functional at a site at distance $d$ from that edge has modulus at most $C e^{-\lambda d}$, by the decay estimate in that section applied to that coordinate. For sufficiently large period this is smaller than half the nearby response. Thus $D'_0w$ is nonconstant, including for each unit choice of $w$. The flat Laplacian kernel consists exactly of constants, giving $\Delta_U^{1/2}S'_0 w\ne0$. An open set next to the flat field now has strictly positive quadratic numerator and positive Haar weight. Integrating proves the strict inequality. Cubic permutations, global color invariance and Majorana transpose give a scalar on the constants by the same invariant-Clifford calculation as [§4 of the fluctuation proof](../../../../physical_block_fluctuations.md); the Laplacian partial contact preserves all three symmetries.

For the fixed-volume weak-coupling limit, use the free hidden tree logarithms at zero and let $u$ be a centered real Gaussian with covariance the inverse Hessian of the chosen unit-coupling gauge action on those coordinates. The [identity-fiber coercivity](../../../../vacuum_gauge_integral.md) and the four-corner domination give a positive Hessian, a unique minimum, and exponentially small normalized tails outside every fixed neighborhood. The other smooth density factors and the nonzero partial body at zero cancel between numerator and denominator at leading order. Rescaling the hidden links by $g$ and applying Gaussian dominated convergence gives
$$
 \lim_{g\downarrow0}g^{-2}\langle w,\operatorname{Re}K w\rangle
 = {1\over32}\mathbb E\!\left[
   \|\Delta_U^{1/2}(I-D_0t/2)^{-1} D'_0[u]w\|^2\right]>0 .
$$
Strict positivity follows from the single direction just exhibited and positive definiteness of the finite Gaussian covariance. This coefficient belongs to the actual interacting quadratic partial-contact action. Completing the exact physical source correction still restores the low-band axial identity. Locality of the auxiliary substitution alone does not identify those two quadratic coefficients.

## An obstruction to a uniformly local exact Schur action on the full soft band

At flat links a translation-invariant all-site precision for the same twelve Majorana coordinates cannot be uniformly exponentially summable in the periods **and** reproduce the exact contact-removed Gaussian on an open low-momentum band. This includes a Schur complement of finitely many uniformly exponentially local translation-invariant auxiliary blocks when the eliminated block has a bounded holomorphic inverse on a common strip.

To prove this, use the actual infinite-volume flat covariance $G(p)$ given by the reciprocal-image sum in the band theorem, with $C$ stripped. It is real analytic on the connected punctured four-torus. Indeed the compact smooth smearing gives entire functions $\widehat\rho(z)$ with rapid real-direction decay uniform on every fixed imaginary strip, by integration by parts. The real-momentum squared modulus extends to $\widehat\rho(z)\widehat\rho(-z)$. On every compact subset of the real torus away from zero the inverse Dirac denominators have an open complex neighborhood avoiding their poles, with uniform summability of the nonzero reciprocal images by that rapid decay. At a nonzero Nyquist corner $p_*$, opposite aliases have equal weights and opposite Dirac inverses, so $G(p_*)=0$ exactly.

A bounded analytic all-site precision $K(p)$ reproducing the physical Gaussian on $0<|p|<r$ must satisfy $K(p)G(p)=I$ there. Analytic continuation on the punctured torus would give $K(p_*)G(p_*)=I$, contradicting the corner value. For a family of finite cubic periods the same argument needs no assumed infinite-volume limit: center the displacement representatives of each finite convolution kernel. A common exponentially weighted summability bound makes their Fourier trigonometric polynomials a normal family on a fixed smaller strip. Extract a locally uniform analytic subsequence along growing periods. The actual flat covariance at every allowed momentum is the same alias sum. Its samples become dense in the specified band, so their exact inverse relation passes to the analytic limit there and gives the same contradiction. Elimination of uniformly gapped local auxiliaries preserves that analytic property by the Schur formula.

Thus exact auxiliary source identities and uniformly local all-site elimination have different requirements already in the free native theory. This argument concerns exact source equality throughout a band at each cutoff; it does not exclude a quasilocal interacting construction matched only to the renormalized scalar mass or to finite-order low-momentum data.
