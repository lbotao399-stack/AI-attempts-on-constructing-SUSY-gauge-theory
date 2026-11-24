# A finite-range compact change of variables with the prescribed gauge Hessian

Wilson–Majorana, actual first step. Human operator Li Botao. Derivation by OpenAI Codex. Use the original staircase and the complete 244 nonforest links per side-three cell. A nonforest link is \(U_e=E_e W_e\) with \(W_e\in SU(2)\). Keep the 80 forest Haar variables and the complete original physical measure. The following changes the nonforest integration variables. All constants below are independent of the periodic volume, and all norms include the three Pauli coordinates at every link. [Staircase curvature domain and Hessian, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_locality_20261124/background/zero_centered_compact_support.md)

## A small fractional whitening matrix

The actual staircase Hessian \(H_0\) obeys \(2cI\le H_0<32I\) on the stated coupled real coarse domain. Both matrix and background dependence have range \(R_0=40\) in the inherited fine-link metric. At the staircase each of the 81 paths equals the same coarse link. Consequently the quaternion mean \(M\) has \(\sqrt{\det M}=1\) there, and every first fine variation of this scalar vanishes: after division by the common group element each path derivative is traceless. Write \(Z\) for the exact one-link Haar normalizer. In the Hessian of \(g^2\log Z(4\sqrt{\det M}/g^2)\) only \(4(\log Z)'(4/g^2)\) times the second derivative of \(\sqrt{\det M}\) survives. The scalar coefficient lies in \([0,4]\) by its normalized Haar expectation. All remaining entries of \(H_0\) are finite sums of fixed-length compact gauge words and their first two fine variations. The preceding determinant derivative is a polynomial in the entries of \(M,M^{-1}\) and those variations at \(\det M=1\). These statements continue as identities on coarse \(SL(2,\mathbb C)\) links by using group inverses. In particular the local words have dimension-independent suprema and bounded first derivatives on a fixed product tube, independently of \(g\). Multiplicities of words and all incidences are bounded by the fixed stencil. The block Schur test gives a constant \(C_0\) such that a simultaneous coarse Pauli increment of coordinate radius \(r\) in that tube changes \(I-H_0/32\) by at most \(C_0 r\) in operator norm. [Local relative action and normalizer](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/integration/curved_relative_stability.md) · [All 81 paths at the staircase](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage35_followup_20261124/compact/staircase_reconstruction.md)

Put \(q=1-c/32<1\). Choose a fixed positive outer coarse radius so that \(C_0 r\le c/32\); then \(P=I-H_0/32\) has operator norm at most \(q\) also on this entire complex tube about every allowed real center. For an integer \(p\ge1\) put \(s=1/(2p)\) and set

$$
I+A_N=32^{-s}\sum_{k=0}^N\frac{(s)_k}{k!}P^k.
$$

Here \((s)_0=1\) and \((s)_k=s(s+1)\cdots(s+k-1)\). For \(k\ge1\), \((s)_k/k!\le s\). With the original link ball count \(B(r)=4(2\lceil r\rceil+3)^4\), define the fixed finite number \(D=\log 32+\sum_{k\ge1}B(kR_0)q^k\). A majorant for the compact and complex block \((e,f)\) of \(A_N\) is

$$
d_{ef}=s\log32\,\mathbf1_{e=f}
+s\sum_{k=1}^N q^k\mathbf1_{d(e,f)\le kR_0}.
$$

*Each* block supremum is taken before the row/column sum; both sums are at most \(sD\). Fix \(p\) once and for all so that \(a=sD\le1/128\). This choice precedes \(N\) and \(g\). The block depends only on actual coarse links within radius \(NR_0+4\) of \(e\). The triangle bound on \(P(z)^k-P(0)^k\) improves this to an \(N\)-independent Lipschitz bound on the row/column majorant for the *change* in \(A_N\): replace \(q^k\) in the sum by \(kq^{k-1}C_0r\).

For real centers the infinite series equals \(H_0^{-s}\). In the unweighted block row/column norm the omitted tail is bounded by \(s\sum_{k>N}B(kR_0)q^k\), hence by a fixed constant times \((N+2)^4 q^{N+1}\). The real weights \(e^{\eta d(e,f)}\) with \(0<\eta<-\log(q)/R_0\) give the same bound with \(q\) replaced by \(qe^{\eta R_0}<1\). Telescoping the \(p\)-th powers shows that \((I+A_N)^p-H_0^{-1/2}\) obeys this same exponentially decaying estimate with a finite constant depending on \(p,\eta\). Multiplication by the bounded weighted rows of \(H_0\) gives the same estimate for \((I+A_N)^p H_0(I+A_N)^p-I\).

## Real diffeomorphism and complex localization

Use right-trivialized tangent vectors \(X_e=\delta W_e W_e^{-1}\), with the bi-invariant Pauli norm \(\|ix\cdot\sigma/2\|=|x|_2\). Define

$$
u(W_e)=\tfrac12(W_e-W_e^{-1}),\qquad
a_e(W)=\sum_f (A_N)_{ef}u(W_f),\qquad
\Phi(W)_e=\exp(a_e(W))W_e .
$$

On real links \(u\) lies in \(\mathfrak{su}(2)\), has norm at most two, and \(D u_W[X]=(XW+W^{-1}X)/2\) has norm at most \(\|X\|\). Indeed on unit quaternions the imaginary-part projection is contractive in the ambient Euclidean metric. The logarithmic derivative of \(\Phi\) factors as the product of the block diagonal isometry \(\operatorname{Ad}_{\exp(a_e)}\) and \(I+K\), where

$$
K_{ef}=\left(\int_0^1e^{-t\operatorname{ad}a_e}\,dt\right)
                  (A_N)_{ef} D u_{W_f}.
$$

Thus \(\|K\|_{2\to2}\le a\) on real fields by the Schur test; its row and column bounds also hold individually. Every singular value of the differential lies in \([1-a,1+a]\). This holds on replacing \(A_N\) by \(tA_N\), \(0\le t\le1\). The map is a local diffeomorphism preserving orientation; compactness makes it a covering and its homotopy to the identity gives degree one. It is a global diffeomorphism. The product geodesic metric and the inverse derivative then give global bi-Lipschitz bounds \((1-a)^p,(1+a)^p\) for \(\Phi^p\). The same global bounds hold in the product Euclidean chord metric up to the fixed comparison constants between chord and geodesic on \(SU(2)\). It fixes every identity link simultaneously and its differential there is exactly \((I+A_N)^p\). For a nonstationary staircase, the Hessian of the *composed action* includes also its original linear force applied to \(D^2\Phi^p\); the linear whitening estimate above concerns the pullback by the differential.

The Hessian intertwines residual root gauge rotations acting by orthogonal conjugations on the relative link coordinates. Polynomial powers intertwine the same rotations; \(u\), matrix exponentiation and group multiplication are equivariant. In particular this change leaves all independent orbit variables untouched. Periodic incidences and repeated paths use their original labels.

At the \(j\)-th iterate each output link and its complex extension depend on fine and coarse arguments in a genuine ball of radius at most \(j(NR_0+R_0+8)\). On a sufficiently small fixed outer product tube about any admissible real coarse field and any real compact fine field, for every \(j\le p\), the complex iterates and their inverses have matrix norm at most two. Here and below inverses of complex links are algebraic. To see the uniformity in \(N\), compare each iterate to its real-center iterate in the supremum over link norms and inverse-link norms. As long as these are bounded by two, multiplication, inversion on this set with inverse norm at most two, \(u\) and the matrix exponential on the bounded arguments are uniformly Lipschitz by direct product and Duhamel identities. The uniform row and perturbation majorants for \(A_N\) then bound the next discrepancy by \(C\) times the sum of the previous discrepancy and initial coarse radius. The inverse-link update is \(W^{-1}\exp(-a)\), which gives the same estimate without separately assuming invertibility. Start with complex exponential increments and shrink the outer radius until the finite geometric sum for all \(p\) steps gives discrepancy at most \(1/2\). This radius can be very small but is independent of \(N\), volume and weak coupling.

## Logarithm of the full Haar Jacobian

On this complex tube the complex Pauli norm of \(u(W)\) is at most four and that of \(D u\) is at most four: for a traceless two-by-two matrix \(X=ix\cdot\sigma/2\) one has \(|x|=\sqrt2\|X\|_{\rm HS}\le2\|X\|_{\rm op}\). Also \(\|\operatorname{ad}a_e\|\le2|a_e|\), so \(\|K_{ef}\|\le4e^{8a}d_{ef}\) separately at *every* iterate. The same estimate holds after substitution of previous iterates as holomorphic functions of the original inputs. Let \(v_N\) dominate the number of coarse cells in the radius-\((p+1)(NR_0+R_0+8)\) ball, and its inverse incidence count per fixed cell. Let \(M_N\) dominate the number of coarse and fine complex Pauli coordinates on such a ball; both are \(O((p+1)^4(N+1)^4)\) with all source-independent constants fixed. On reducing the common chart radius from the fixed outer radius \(r\) to \(r/(4M_N)\), the total Cauchy coefficient cost of a single block is at most \((1-1/(4M_N))^{-M_N}\le2\). Thus its complete analytic coefficient norm has the entrywise majorant \(8e^{8a}d_{ef}\), including the zero coefficient. The row and column sums are at most \(\theta=8e^{8a}a<1/8\). The larger radius is still available for estimating first, second or higher fixed derivatives on a smaller tube. All real links, including the antipode, are covered by their own exponential-increment charts.

At each iterate the traceless adjoint action has determinant one. The real positive Haar Jacobian therefore has the convergent trace logarithm

$$
\log J(\Phi^p)(W)
=\sum_{j=0}^{p-1}\sum_{k\ge1}\frac{(-1)^{k+1}}k
\sum_{e_1,\ldots,e_k}
\operatorname{tr}\big[K_{e_1e_2}\cdots K_{e_ke_1}\big](\Phi^j(W)).
$$

For each term declare the union of the preceding balls about its successive link roots. Nonzero consecutive blocks have endpoints no further than \(NR_0\) apart, so this is a connected support of size at most \(k v_N\), with the actual fine and background arguments included. At any fixed cell, choose one of the \(k\) balls containing it; this cancels the denominator in the upper bound. At most \(244v_N\) positive nonforest links can serve as that chosen root (enlarging \(v_N\) for the two grid metrics if needed). The absolute trace is bounded by three times the product of the block norms. If \(3b_N v_N\le\log2\), the complete rooted coefficient norm at support exponent \(3b_N\) is at most

$$
732p v_N\sum_{k\ge1}(2\theta)^k.
$$

The tail of cycles with \(k>K\) is at most \(732p v_N(2\theta)^{K+1}/(1-2\theta)\). Short cycles have support cardinality at most \(Kv_N\) and diameter at most \(2K(p+1)(NR_0+R_0+8)\). Thus choosing \(K=N\) has polynomial support, inverse radius and prefactors versus an exponentially vanishing tail. The local real Jacobian atoms and their holomorphic continuations are the *same* finite functions at overlapping admissible centers: they use group words, the known staircase Hessian and finite matrix products. No chart-dependent hard boundary occurs in the compact substitution. The exact background-only term at \(W=I\) is \(p\operatorname{Tr}\log(I+A_N)\). It must be kept as a scalar reference or included in the interaction; subtracting the identity value from the other terms costs at most a factor two in the root bound. Product Haar is normalized before and after substitution and retains its full positive Jacobian. The original gauge, Majorana and source factors are evaluated at the transformed variables.

## Short compact factors and their identity subtraction

Write \(r_* = r/(4M_N)\) for the simultaneous coefficient radius just proved. On a hard-good set where each Pauli component of the original input logarithms has size at most \(g r_{\rm hard}\le r_*/2\), evaluate the above atoms in the identity exponential chart. Subtracting their value at identity deletes exactly all monomials of fine degree zero. Each remaining absolute coefficient gains the factor \(g r_{\rm hard}/r_*\); all coarse Taylor coefficients retain their original radius. This bounds the complete rooted norm of the log-Jacobian differences on such sets by

$$
\frac{g r_{\rm hard}}{r_*}\,732p v_N\frac{2\theta}{1-2\theta}.
$$

For an unrestricted rough cell set \(B\), the sum of the absolute norms of all short-cycle potentials intersecting \(B\) is at most \(2\cdot732p v_N |B|(2\theta)/(1-2\theta)\) after the identity subtraction. Their complete supports are within the enlarged hard collars once those collars contain the short-cycle diameter given above. Unrestricted long-cycle differences may instead be paid by twice the exponential tail. At identity the scalar determinant is kept exactly. For real backgrounds the scalar *per coordinate* difference between the logarithms of \((I+A_N)^p\) and \(H_0^{-1/2}\) is bounded by \(p32^s\|I+A_N-H_0^{-s}\|_{2\to2}\) by scalar functional calculus and the lower eigenvalue bound \(I+A_N\ge32^{-s}I\). The trace acquires its full dimension factor. This comparison is optional; the Jacobian of the actual map is always used.

The kinetic residual itself is a finite polynomial in \(H_0\) and has range and coarse-background support radius at most \((2pN+1)R_0+8\). The exponential tail persists in the *complete coarse Taylor norm*. On the fixed outer complex tube the absolute operator series for \((1-P)^{-s}\) converges under \(\|P\|\le q\); its powers commute, and the exact power-series identity \((H_0^{-s})^{2p}H_0=I\) holds there. Thus the residual has operator norm at most \(C_p q^{N+1}\) on that tube, by the operator-norm geometric tail and telescoping as above. Each entry has the same supremum bound. Its finite rows contain at most \(B((2pN+1)R_0)\) possible endpoint blocks. Cauchy's estimate on its entire coarse support costs at most two on decreasing the radius as above, with \(M_N\) enlarged for this ball. Its scalar support-root incidence costs at most a further polynomial in \(N\). All these factors preserve exponential decay. This handles the actual changing coarse-field kinetic residual; the separate term from the nonstationary force remains.
