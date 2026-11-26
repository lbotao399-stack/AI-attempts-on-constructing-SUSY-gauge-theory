# A signed full-link integral and its marginal variation

Independent AI scope review by OpenAI Codex, Wilson review worker.

### The nineteen Haar integrals

Fix the other fine links on the $6^4$ Wilson torus. On every great circle of the marked unit quaternion the two nonconstant hopping coefficients in $D_W$ have ranks at most four and fundamental frequencies $\pm2$. Restricting $CD_W$ to a complementary two-row Pfaffian minor preserves the rank bounds. Its determinant therefore has fundamental frequencies between $-8$ and $8$, and squaring the Pfaffian doubles its extreme frequencies. Consequently the vacuum and each such minor have frequencies between $-4$ and $4$. Each leaf of each source or sink clover contains the marked link at most once. The two clovers increase the bound to six for every one of the 18 four-origin Ward numerators. At a zero of the vacuum the signed numerator is defined by its polynomial of minors. The numerical factorization in the program is used on fibers where every test node is invertible.

The great-circle bound implies degree at most six on the entire unit three-sphere. Indeed write the quaternion polynomial restricted to the sphere as a sum of homogeneous harmonic polynomials. If the top harmonic has degree $l>6$, its highest Fourier coefficient on the circle $u\cos t+v\sin t$ is $2^{-l}H_l(u-iv)$ for orthonormal real $u,v$. These values exhaust the complex null cone up to positive real scaling, so $H_l$ vanishes there. The irreducible polynomial $z\cdot z$ divides it. A nonzero homogeneous harmonic polynomial cannot have that factor, by the unique harmonic decomposition. The same proof gives degree four for the vacuum.

Let $S$ be the quaternion staple in the convention $\operatorname{Re}(qS)$ and put $T=\beta|S|$. Write $q=(\overline S/|S|)(\cos\theta,\sin\theta\,n)$ for $S\ne0$ and choose any pole when $S=0$. Then $\operatorname{Re}(qS)=|S|\cos\theta$. The Haar prior is $(2/\pi)\sin^2\theta\,d\theta$ times uniform probability on $n\in S^2$. For each $j=1,2,3$ use all vectors with exactly $j$ nonzero coordinates equal to $\pm1/\sqrt j$, with per-node weights $1/21,4/105,9/280$, respectively. The 26 weights sum to one. I recomputed the three degree-six moments
$$
 \mathbb E n_1^6=1/7,\qquad
 \mathbb E n_1^4n_2^2=1/35,\qquad
 \mathbb E n_1^2n_2^2n_3^2=1/105 .
$$
These are the uniform sphere moments. Coordinate sign changes, permutations and $|n|^2=1$ give exactness through degree seven. The angularly integrated numerator is a polynomial in $\cos\theta$ through degree six, since odd powers of $n$ integrate to zero and $\sin^2\theta=1-\cos^2\theta$.

The radial characters are $U_j(\cos\theta)=\sin((j+1)\theta)/\sin\theta$. At $\theta_l=l\pi/(n+1)$, $1\le l\le n$, the weights $2\sin^2\theta_l/(n+1)$ give their discrete orthogonality through $j=n-1$. Hence $n=7$ recovers every coefficient of the degree-six polynomial. For $T>0$ the coefficient multiplier under the normalized pure Wilson link law is
$$
 \frac{I_j(T)-I_{j+2}(T)}{I_0(T)-I_2(T)}
 =(j+1)\frac{I_{j+1}(T)}{I_1(T)} .
$$
At $T=0$ only $j=0$ remains. The program computes one signed vacuum and 18 signed marked expectations divided by the archived absolute vacuum value; on a constant-negative fiber the marked-to-vacuum ratios are the original absolute-law conditional expectations of the 18 observables. The table produced by binary64 Wilson solves, Bessel evaluations and the two cubature frames is numerical. The polynomial quadrature identity is exact in exact arithmetic.

### The wider negative cylinders

I recomputed the four binary64 product-error enclosures using their recorded scalar residuals as exact dyadic numbers, and reused the [independently checked endpoint columns][full]. The table gives the two error ceilings in units of $2^{-40}$, the resulting central Schur gap times $2^{40}$, and strict upper bounds for the central inverse and its maximum throughout the complete temporal-link fiber.

| Seed | Lower error | Upper error | Schur gap numerator | Central inverse | Whole-link inverse |
|---|---:|---:|---:|---:|---:|
| 810019 | 13439632 | 14013683 | 34342972173 | 262 | 267 |
| 810011 | 12137976 | 13691327 | 34343294529 | 265 | 271 |

For shift $1/32$ and lower and upper error ceilings $e_-,e_+$, the physical Schur gap is $1/32-21/8388608-2^{-40}\max(e_-,e_+)$. Both comparisons have the original negative inertia, 3890 and 3886 respectively. For every active quaternion, exterior quaternion chords at most $1/8192$ and mass displacement at most $1/512$ change the original full Wilson operator by at most $8/8192+1/512=3/1024$. Its least singular value on either complete tube satisfies
$$
 \sigma_{\min}(D_W)>1/271-3/1024=211/277504>1/2048.
$$
Thus every link value has negative sign there. The positive flat-exterior tubes from the earlier calculation exist at the same masses. This scalar replay does not repeat the dense shifted factorizations.

### Strict cancellation under a temporal-link marginal

Let $e$ stand for the exterior variables and $dq$ for probability Haar on the marked link. Write $f(e,q)=e^{-\beta S_W}P$ for the unnormalized signed density and $A_\pm(e)=\int\max(\pm f(e,q),0)\,dq$. The difference of total variation norms before and after link marginalization is exactly
$$
 \int |f|\,de\,dq-\int|A_+-A_-|\,de=2\int\min(A_+,A_-)\,de .
$$
Suppose one exterior admits two temporal link values with strictly opposite signs. Continuity of $f$ provides a common open exterior neighborhood and two open link neighborhoods with opposite signs bounded away from zero on smaller product patches. Then the right-hand side is strictly positive. The pure positive and pure negative exterior tubes independently ensure that $A_+-A_-$ has both signs on positive-measure sets. Hence under the mixed-temporal-fiber hypothesis
$$
 \left|\int f\,de\,dq\right|
 <\int |A_+-A_-|\,de<\int |f|\,de\,dq .
$$
I reconstructed the four prefix fields from their respective integer archives, retaining the first indicated number of temporal links in flattened-site order and replacing the remaining temporal links by identity. All four complete integer arrays matched the recorded SHA-256 digests. I checked each shifted-product ceiling and the two-sided Schur margins directly from the eight residual records. The consecutive fields in each pair have identical exteriors.

| Mass | Temporal prefix | Negative inertia | Bare sign | Certified Schur gap |
|---|---:|---:|---:|---:|
| $-3/4$ | 830 | 3888 | $+1$ | $1953407/2^{33}$ |
| $-3/4$ | 831 | 3890 | $-1$ | $244272761/2^{40}$ |
| $-7/8$ | 576 | 3888 | $+1$ | $242138527/2^{40}$ |
| $-7/8$ | 577 | 3886 | $-1$ | $5077405/2^{37}$ |

For $r=2^{-23}$, allow all link chords at most $r$ around either endpoint and mass displacement at most $v=2^{-19}$ about its respective mass $m_0$. Subtracting $64r+[2(4+m_0)+v]v$ from the tabulated margins leaves at least $4780857/2^{38}>2^{-16}$. Each pair therefore supplies two open link caps with strict opposite signs over the same open exterior tube. Both strict integral inequalities above now hold throughout these two mass intervals. Thermal lattice translations carry a mixed temporal fiber to any chosen temporal link, including across the seam by the antiperiodic spin translation.

For an explicit unnormalized loss, fix a spanning tree avoiding the marked link, so the two prefix fields can be put in the same tree gauge. There are 3888 remaining exterior bonds and one free marked bond. A quaternion ball of chord $r$ has Haar probability at least $b_r=8r^3/(3\pi^3)$. On either product of caps the Pfaffian magnitude is greater than $2^{-16\cdot3888}$ by the Schur bound. The total Wilson price is at most $2\cdot7776$ everywhere. Thus
$$
 2\int\min(A_+,A_-)\,de
 \ge 2b_r^{3889}e^{-15552\beta}2^{-16\cdot3888}>0 .
$$
Normalizing the positive and negative fine sectors separately gives disjoint fine probabilities whose temporal-link marginal probabilities have total-variation distance strictly between zero and one. The pure positive and negative tubes ensure the marginals differ; the common exterior tube ensures they overlap.

At any prescribed output of a compatible finite October gauge history, multiply $f(e,q)$ by its fine-field likelihood. The positive finite-stiffness kernel bounds this likelihood between two positive constants at that output. It preserves both pure-sign tubes and both open mixed-sign products, and multiplies the last unnormalized lower bound by at least the lower likelihood bound. Dividing by the output's positive absolute normalization preserves both strict inequalities. This is a statement about the temporal-link marginal of the original fine signed vacuum at that output.

[full]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ecb8d89daf6c1ad220964b9fe5ce47ad05cf3ff3/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/ward_residues/full_link_scope_review.md
