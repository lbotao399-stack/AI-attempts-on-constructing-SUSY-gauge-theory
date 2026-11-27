# Local terms in the untwisted supercurrent Ward identity

At zero gluino mass the compact measure has an exact order-four axial symmetry in its physical fermion correlation functions. Under proper hypercubic rotations, the gauge-invariant spinor polynomials in curvature, gluinos and covariant derivatives with the axial character of the supercurrent divergence and engineering dimension at most $9/2$ are divergences modulo the gauge equation, the Bianchi identity, and algebraic identities. This is an operator classification for proper-hypercubic symmetry. The four-corner action is invariant under these rotations. Application to Ward identities requires a local renormalized insertion expansion, control of its remainder, and the contact terms on the physical measure.

## 1. The axial symmetry on the actual gluino integrals

Write $\lambda$ for the massless continuum adjoint Majorana field coupled to Craig's reconstructed gauge connection, $B$ for its covariant site average, and $P_\pm=(1\pm\gamma_5)/2$ for the chirality projections. At any fixed admissible links in charge $q$, a monomial of $r_+$ positive and $r_-$ negative projections of $B\lambda$ can contribute only if
$$
r_- - r_+=n_- -n_+=4q .
$$
Here $n_\pm$ are the complex kernel dimensions in the two chiralities. All zero modes must be saturated, and the inverse on their orthogonal complement pairs opposite chiralities. The site source contact term reproduces exactly that physical covariance. Therefore $\lambda\mapsto\mathrm i\gamma_5\lambda$ multiplies every nonzero amplitude by $\exp(\mathrm i\pi(r_+-r_-)/2)=1$, before gauge integration. This includes insertions with the obligatory zero modes. Both gauge actions preserve this symmetry. A scalar Majorana mass term changes sign. [Craig's interpolation](https://arxiv.org/html/2610.09093v1#A1) · [Witten's zero-mode prescription](https://arxiv.org/html/2611.05051v1#S2.SS3) · [Physical source and kernel formulas](chiral_pair.md)

In an oriented orthonormal four-frame let $\sigma^{\mu\nu}=[\gamma^\mu,\gamma^\nu]/2$. A curvature times gluino spinor with matrix $\sigma^{\mu\nu}$ transforms by $+\mathrm i\gamma_5$. The two supercurrent matrices $\sigma^{\rho\sigma}\gamma_\mu$ and $\gamma^\nu$ in Suzuki's equations (4.11) and (4.16) transform their gluino spinors by $-\mathrm i\gamma_5$, since they anticommute with $\gamma_5$. Differentiating the currents preserves this character. Thus the scalar mass descendant in his (4.20) and the supercurrent divergence have different axial characters. [Suzuki, §§4.1–4.2 and Appendix A](https://arxiv.org/abs/1202.2598)

## 2. Three gluinos under the actual lattice rotation group of the four-corner action

The unique invariant trilinear color tensor for three $SU(2)$ adjoints is alternating. Indeed the adjoint is spin one and its tensor square contains spin one once, in the alternating square. Grassmann exchange then makes the three spin slots totally symmetric. Write $S$ for the four-component complex Dirac spin representation. A local three-gluino spinor of dimension $9/2$ would require a map $\operatorname{Sym}^3 S\to S$ intertwining the rotations. Under $\operatorname{Spin}(4)$, using the two chiral spin-$1/2$ representations, the symmetric cube contains only
$$
(3/2,0),\quad (1,1/2),\quad(1/2,1),\quad(0,3/2).
$$
These are pairs of the left and right spins. Under the finite rotation group, one must check the multiplicity again.

For a proper signed permutation $R$ of the four axes, its four vector eigenvalues have angles $\pm\theta_1,\pm\theta_2$. Set $x=2\cos\theta_1$ and $y=2\cos\theta_2$. For one lift of $R$ to spinors its character $\chi$ is $4\cos(\theta_1/2)\cos(\theta_2/2)$. In the character inner product below the two choices of spin lift agree. The symmetric-cube character is $(\chi^3+3\chi\,\chi(R^2)+2\chi(R^3))/6$, with powers of the **same** lift. Here $\chi^2=\det(1+R)$, $\chi(R^2)=xy$, and $\chi(R^3)=\chi(x-1)(y-1)$. Hence the summand for the spinor multiplicity is
$$
\frac{\det(1+R)}6\bigl[\det(1+R)+5xy-2\operatorname{tr}R+2\bigr],
\qquad
xy=\frac{(\operatorname{tr}R)^2-\operatorname{tr}(R^2)}2-2 .
$$
The 192 proper signed permutations give the following integer counts. The [exact enumeration](supercurrent_channels.py) constructs the matrices directly.

| Summand | $80$ | $8$ | $4$ | $0$ | $-2$ | $-4$ |
|---|---:|---:|---:|---:|---:|---:|
| Count | 1 | 12 | 12 | 87 | 48 | 32 |

Thus the multiplicity is $(80+96+48-96-128)/192=0$. This recovers Suzuki's vanishing of $\operatorname{tr}(\psi\bar\psi\psi)$ for $SU(2)$ and excludes every proper-hypercubic spinor contraction of three identical local adjoint gluinos. The calculation concerns a coincident local polynomial. Point-split products have additional spacetime data.

## 3. Curvature and one gluino

The gluino has engineering dimension $3/2$, the curvature two and a covariant derivative one. The trace of a single adjoint or any of its covariant derivatives vanishes. Up to dimension $9/2$ the other gauge-invariant spinors contain one curvature $F$, one gluino $\lambda$, and at most one derivative. We work with physical fields after elimination of the algebraic auxiliary field.

At dimension $7/2$, inversion of all four coordinates is a **proper** rotation acting trivially on $F$ and by $\gamma_5$ up to sign on $S$. Any equivariant coefficient in $F\lambda$ therefore commutes with $\gamma_5$. It has the axial character $+\mathrm i\gamma_5$, which excludes it from a divergence of character $-\mathrm i\gamma_5$. This rules out the whole lower-dimensional spinor mixing space for symmetry-preserving subtractions.

At dimension $9/2$ move the derivative from the gluino onto the curvature modulo a divergence, using the product rule in the invariant color trace. For a spinor formed from $\nabla F$ and $\lambda$, the spin matrix anticommutes with $\gamma_5$ by inversion. Its Clifford decomposition therefore consists of a vector matrix and a three-vector matrix, the latter equivalent under proper rotations to a vector times $\gamma_5$. A map from a derivative times a two-form to a vector has only two independent proper-hypercubic contractions. To see this, fix its four coordinate labels in an orthonormal lattice frame. Invariance under each pair of sign reversals forces their four occurrence counts to be all even or all odd. In the even case the antisymmetric curvature slots must be paired separately with the derivative and output slots, giving the Euclidean divergence. In the odd case the labels are all distinct. A permutation of odd sign must be accompanied by a sign reversal to be proper, yielding the alternating volume tensor. This gives the divergence of the Hodge dual $*F$. The character count for these maps is $384/192=2$. [Replay](supercurrent_channels.py)

The covariant divergence of $*F$ vanishes by the Bianchi identity. The other possibility is generated by $\gamma^\nu\operatorname{tr}(\lambda\,\nabla^\mu F_{\mu\nu})$ and its $\gamma_5$ multiple. Replacing $\nabla^\mu F_{\mu\nu}$ by the classical gauge Euler derivative leaves its adjoint quadratic gluino current with the action's coefficient. The contraction of that current with the third gluino is a gauge-invariant cubic spinor and vanishes identically by §2, independently of the coefficient. This exhausts the physical polynomial quotient by divergences and the classical equations.

For renormalized separated gauge-invariant tests, using this quotient requires proving that the cutoff Ward defect has such a local expansion and that the renormalized equations of motion give only their prescribed contact terms. The current normalization at contact and the supersymmetry algebra must also be established. Suzuki's generalized BRS argument proves a restoration theorem to all orders of perturbation theory under his renormalization hypotheses. The finite-dimensional multiplicities and the exact axial transformation above impose constraints without making the corresponding nonperturbative expansion assumption. [Suzuki, Eqs. (4.18)–(4.23)](https://arxiv.org/abs/1202.2598)

## 4. A separated current identity on the original gauge integral

There is a current test on the original compact measure whose numerator and denominator both have charge zero. On the smooth reconstructed connection $\nabla^0$ let $F$ be its curvature and take the bare current in the matrix convention of §1,
$$
 S_\mu(x)=-\sigma^{\rho\sigma}\gamma_\mu
           \operatorname{tr}\bigl(\lambda(x)F_{\rho\sigma}(x)\bigr).
$$
Here $\mu,\rho,\sigma$ are orthonormal spacetime components, raised with the flat metric, and the trace is the fundamental color trace. Smear the current against a smooth scalar test $f$. As spectator take the spinor row $\mathcal O(h)=\int h(y)\operatorname{tr}((\lambda^T C)(y)F_{12}(y))\,\mathrm d^4y$, with $h$ a smooth test supported a positive distance from the support of $f$, and $C$ the project charge-conjugation matrix. Coordinates and the two integrals are in the same gauge-lattice units. At each fixed cutoff the massless functional satisfies
$$
\boxed{\displaystyle
-\int \partial^\mu f(x)\,
       \langle S_\mu(x)\mathcal O(h)\rangle_{g,0}\,\mathrm d^4x
=2\int f(x)\gamma^\nu
 \left\langle\operatorname{tr}\bigl(\lambda(x)\nabla^{0\mu}F_{\mu\nu}(x)\bigr)
                       \mathcal O(h)\right\rangle_{g,0}\,\mathrm d^4x .}
$$
This identity keeps the gauge field fluctuating throughout.

For the proof first give the gluino a positive mass $m$. The covariance between the column $\lambda$ and the row $\lambda^T C$ is $(\not D+m)^{-1}$ at a fixed field. One can use arbitrary smooth continuum sources here. Put $G=(\not D+m+2B^\dagger B)^{-1}$, with $B$ the project site average. The finite-rank inverse identity and the [Majorana determinant factorization](fermion_refinement.md) give
$$
 (\not D+m)^{-1}=G+4G B^\dagger D_m^{-1} B G,\qquad
 D_m=2\mathbf1-4B G B^\dagger .
$$
Multiplying by the weight replaces $D_m^{-1}$ in the second term by the entries of $\operatorname{Pf}(CD_m)D_m^{-1}$ times the bounded gapped factor and the common normalization. Each such entry is a polynomial Pfaffian minor times a fixed entry contraction with $C$. The uniform gapped inverse and the fixed finite site dimension therefore bound the **unnormalized** smeared covariance by a finite constant at fixed $N$, uniformly in $0<m\le1$ and in the links. The test fields built from $F$ and its fixed derivatives have bounded norms at this cutoff. Haar dominated convergence gives their massless limits. Every noninvertible Dirac field has at least four complex zero modes. In charge zero this follows from $n_+=n_-$ and quaternionic pairing in each chirality. In nonzero charge it follows from the index. Two gluino insertions cannot saturate four modes, so only invertible charge-zero fields contribute.

Multiplying the covariance by $\not D$ produces the identity kernel minus $m(\not D+m)^{-1}$. The first term has disjoint test supports and the last term tends to zero after integration by the preceding bound. Thus the term with $\not D\lambda$ in the divergence has zero pairing with the given spectator. The Clifford identity
$$
 \sigma^{\rho\sigma}\gamma^\mu
 =\gamma^{[\rho}\gamma^\sigma\gamma^{\mu]}
       +g^{\sigma\mu}\gamma^\rho-g^{\rho\mu}\gamma^\sigma
$$
uses unit-weight antisymmetrization and the Euclidean metric $g^{\mu\nu}$. Its alternating term against $\nabla^0_\mu F_{\rho\sigma}$ vanishes by Bianchi. Differentiating the color trace and using $F_{\mu\nu}=-F_{\nu\mu}$ gives the displayed coefficient $+2$. This leaves the dynamical correlator involving $\nabla^{0\mu}F_{\mu\nu}$ in the original measure. It has no separate charge-one normalization. Establishing conservation of the renormalized current requires the gauge change-of-variables identity and its contact terms at the physical limit.

## 5. Differentiating the physical Haar integral

For an original link $e$ let $X_e$ differentiate $U_e\mapsto\exp(tT_i)U_e$ at $t=0$ for one fixed Pauli generator $T_i$. Put $s_p=2-\operatorname{tr}_{\mathbf2}U(p)=\|1-U(p)\|^2$ and let $\delta=(\varepsilon/2)^2$ be the fundamental cutoff. Choose a smooth function $\zeta$ between zero and one, equal to one for $s\le\delta/2$ and zero for $s\ge3\delta/4$. Use $\zeta_e=\prod_{p\ni e}\zeta(s_p)$ over the six incident plaquettes. For any smooth bounded function $A$ of the links, differentiating the Haar integral along this one link gives
$$
\frac1{Z_0(g)}\int e^{-S_g/g^2}\zeta_e A\,X_e\mathcal W(\not D)\,\mathrm dH
=\left\langle\frac{\zeta_e A}{g^2} X_e S_g-\zeta_e X_e A-A X_e\zeta_e
 \right\rangle_{g,0}.
$$
One can also take matrix components of a smooth link-dependent test before contracting its color with the link variation. The product vanishes in a collar of every admissibility boundary that the change of $e$ can reach. Keeping the other links fixed, extend it by zero across that collar and apply left invariance of Haar measure. The gapped heat factor is differentiable under such variations of the smooth reconstructed connection. At fixed volume this follows by differentiating its subtracted local heat parametrix at short times and using its gap at long times. The finite site Pfaffian is differentiable also at its zeros. The identity uses its derivative before division by any gluino density. [Fermion factorization](fermion_refinement.md) · [Link variations](gluino_gauge_response.md)

For the source-free massless probability at $g^2=K/\log N$, the fixed-plaquette bound and Markov's inequality give
$$
 \mathbb P_{g,0}(\zeta_e\ne1)\le \frac{C_{K,\delta}}{\log N},
 \qquad
 |\langle A X_e\zeta_e\rangle_{g,0}|
       \le \frac{C_{K,\delta}\|A\|_\infty}{\log N}.
$$
The derivative has fixed supremum and is supported where at least one incident plaquette has $s_p\ge\delta/2$. The estimate is for a specified link and a bounded gauge test in lattice units. Replacing $A$ by a fermionic covariance in §4 or multiplying the gauge force by $g^{-2}$ requires further estimates. [Plaquette expectation](sector_normalization.md)

For a specified positive plaquette $p$ through $e$, take $A=X_e s_p$ for each of the three generators and contract with the Pauli metric. Write $\nabla_e$ for these three left derivatives in that metric. The fundamental Casimir gives $\nabla_e\cdot\nabla_e s_p=3\operatorname{tr}_{\mathbf2}U(p)/4$, and $\|\nabla_e s_p\|^2=s_p(1-s_p/4)\le1$. For a plaquette of eigenangles $\pm\theta$, the three traces of $T_i U(p)$ have squared norm $\sin^2\theta$, giving the latter identity. A change of base of the loop rotates all three derivatives by an orthogonal color matrix. The resulting physical gauge and gluino force integral obeys
$$
\left|
\frac1{g^2}\langle \zeta_e\,\nabla_e s_p\cdot\nabla_e S_g\rangle_{g,0}
-\frac1{Z_0(g)}\int e^{-S_g/g^2}\zeta_e\,
                \nabla_e s_p\cdot\nabla_e\mathcal W(\not D)\,\mathrm dH
-\frac32\right|\le\frac{C_{K,\delta}}{\log N}.
$$
Indeed the difference of the first two terms equals
$3\langle\zeta_e(2-s_p)\rangle_{g,0}/4
+\langle\nabla_e s_p\cdot\nabla_e\zeta_e\rangle_{g,0}$. The source-free mean of $s_p$ and the two cutoff errors have the preceding bounds. This fixes a gauge contact normalization in lattice units.

The boundary can be seen directly already in a one-link Haar integral. For a class angle $\theta$ with $\operatorname{tr}U=2\cos\theta$ the radial Haar density is $2\sin^2\theta/\pi$. For the derivatives $X_i$ in the three Pauli directions the fundamental Casimir gives $\sum_{\substack{i=1,2,3\\\text{Pauli directions}}}X_i^2\operatorname{tr}U=-3\operatorname{tr}U/4$. Its integral over $\theta<\theta_0$ is $-\sin^3\theta_0/\pi$ for $0<\theta_0<\pi$. Dropping the boundary in the unrestricted derivative would give zero.

## 6. Two relevant spinors on the original action and their consistency test

The original based-plaquette action preserves precisely the ordinary permutations among signed axis permutations. In particular inversion of all four axes fails on three constant Pauli links. The group of coordinate permutations is $S_4$, of order $24$, including permutations of odd sign. Its action on spin endomorphisms is by conjugation with a Clifford lift implementing the orthogonal permutation. Either scalar choice of lift gives the same conjugation. For example a reflecting hyperplane has unit normal $u$ and lift $\mathrm i\gamma_5\gamma(u)$, with $\gamma(u)=u_\mu\gamma^\mu$; it preserves $C$ and conjugates the Clifford vector by the reflection. The periodic Dirac square and positive Majorana modulus are invariant. [Coordinate group and inversion witness](plaquette_rotations.md)

Let $n=(1,1,1,1)$ in the orthonormal lattice frame. The four-dimensional vector representation is its invariant line plus the irreducible three-dimensional plane $W=n^\perp$. For the two-form representation, exterior powers give $\Lambda^2(\mathbb R^4)=W\oplus(W\otimes\mathrm{sgn})$, where $\mathrm{sgn}$ is the permutation sign. Indeed $\Lambda^2W=W\otimes\det W$ by the supplied Euclidean metric and $\det W=\mathrm{sgn}$. The representations $W$ and $W\otimes\mathrm{sgn}$ are inequivalent: their characters at a transposition are $1$ and $-1$. The spin matrices with the required axial character anticommute with $\gamma_5$; under the Clifford action they consist of the one- and three-forms. Their representation is $\mathbb R^4\oplus\Lambda^3(\mathbb R^4)=\mathbf1\oplus W\oplus(W\otimes\mathrm{sgn})\oplus\mathrm{sgn}$. Thus the multiplicity of maps from a two-form is two. The unique invariant color pairing of two adjoints is the trace. Gauge invariance kills a traced derivative of a single gluino.

For a two-form $F$, let its Clifford matrix be $\gamma(F)=[\gamma^\mu,\gamma^\nu]F_{\mu\nu}/4$ as in [the continuum transformation](mixed_ward.md). The two spinors are $\operatorname{tr}(\gamma(\iota_n F)\lambda)$ and $\operatorname{tr}(\gamma(n^\flat\wedge F)\lambda)$, where $\iota_n$ contracts the first curvature slot with $n$, and $n^\flat$ is its metric-dual one-form. Clifford multiplication splits $\gamma(n)\gamma(F)$ into the sum of these two matrices. Both spinors have the divergence character under the exact axial generator. With engineering dimension $7/2$ they could enter a divergence of dimension $9/2$ with a coefficient of inverse length.

**Conditional Ward statement.** Suppose a leading breaking admits a local insertion expansion in the physical fields after eliminating the auxiliary field. Suppose its integrated dimension-$7/2$ term satisfies the continuum supersymmetry consistency condition as an identity of local functionals of smooth fields, with exact gauge and translation Ward identities, modulo classical equations and integrals of globally defined divergences. Then the coefficients of both spinors vanish, already for this reduced coordinate group.

For the proof contract the spinor breaking on the left by $\xi^T C$ for a constant commuting supersymmetry ghost $\xi$. The consistency condition requires its variation under the same $\xi$ to integrate to zero on a classical solution with the ghosts and antifields of the gauge sector set to zero. The square of supersymmetry on such integrated gauge invariants is a translation; its Ward contribution is zero by hypothesis. On a covariantly constant Cartan curvature, at gluino and auxiliary field zero, $\delta_\xi\lambda=-\gamma(F)\xi$ and $\delta_\xi F=0$. The classical gauge and gluino equations hold. Antifield-equation terms vanish on these fields, and total derivatives integrate to zero. A term linear in the auxiliary field and the gluino also gives zero here.

Use the constant torus vectors $w=(1,-1,0,0)$ and $z=(0,0,1,-1)$. They are mutually orthogonal and orthogonal to $n$. Take in turn $F=(4\pi/\ell^2)T_3\,n^\flat\wedge w^\flat$ and $F=(4\pi/\ell^2)T_3\,w^\flat\wedge z^\flat$. Here $T_3=-\mathrm i\sigma_3/2$ and $\ell$ is the physical period. Both are globally realized by a line bundle plus its inverse: the flux on each coordinate two-torus of the fundamental line is an integer multiple of $2\pi\mathrm i$. The square of either two-form vanishes under exterior product, giving charge zero. After extracting the common nonzero color, volume and flux factor, the two variations are given by the following Clifford products, with columns in the order of the two spinors:
$$
\begin{pmatrix}
-4\gamma(w)\gamma(n)\gamma(w)&0\\
0&-\gamma(n)\gamma(w)\gamma(z)\gamma(w)\gamma(z)
\end{pmatrix}
=\begin{pmatrix}8\gamma(n)&0\\0&4\gamma(n)\end{pmatrix}.
$$
The symmetric matrix $C\gamma(n)$ is invertible, so the polynomial $\xi^T C\gamma(n)\xi$ is nonzero. The two tests force the coefficients to vanish separately. This uses both chiralities of the untwisted supersymmetry parameter. Each flux background has a neutral constant gluino zero mode. Both evaluations use the local-functional hypothesis since the source-free density vanishes there. Establishing that hypothesis for an insertion on the fluctuating continuum measure remains open. [Suzuki, §§5–6, consistency for a perturbative insertion](https://arxiv.org/abs/1202.2598) · [Clifford and character replay](supercurrent_channels.py)

## 7. The squared continuum variation on bosonic probes of the original measure

Let $Q_\xi$ act as the odd continuum supersymmetry derivation on field expressions, with commuting parameter $\xi$ and $Q_\xi A_\mu=+\lambda^TC\gamma_\mu\xi$, $Q_\xi\lambda=-\gamma(F)\xi$ in each Pauli color component. The relative sign follows by moving the physical odd parameter to the left; the [regulated physical source identity, Section 2](research/milestone25_20261124/regulated_ward_functional.md) gives the parity conversion and checks cancellation of the continuum action variation. On the gauge potential its square is
$$
Q_\xi^2 A_\mu=+\xi^T C\gamma(F)\gamma_\mu\xi
=-v^\nu F_{\mu\nu}
=-\nabla_\mu(v^\nu A_\nu)+v^\nu\partial_\nu A_\mu,
\qquad v^\nu=\xi^T C\gamma^\nu\xi.
$$
Indeed $\gamma(F)^T C=-C\gamma(F)$. The three-form Clifford part of $C\gamma(F)\gamma_\mu$ is antisymmetric in the two commuting ghost slots. The vector part is $-C\gamma^\nu F_{\mu\nu}$. Locally the first term of the last expression is an infinitesimal gauge transformation. On a gauge-invariant bosonic local polynomial $Q_\xi^2$ is therefore the translation by $v$ at the level of its differential operator. This can equivalently be checked on the curvature and its covariant jets, so it applies on every bundle. The square of an odd derivation is an even derivation.

For example form $\mathcal O(y)$ as a product of gauge-invariant curvature polynomials at $y$ plus fixed displacements, evaluated on $\nabla^0[U]$. Take its physical Fourier component $\mathcal O_p=\int_{T^4}e^{-\mathrm i p\cdot y}\mathcal O(y)\,\mathrm d^4 y$ with $p=(2\pi/\ell)j$ and $j\in\mathbb Z^4$. First take the algebraic square on the field expression, then evaluate its resulting bosonic polynomial. Integration by parts gives $Q_\xi^2\mathcal O_p=+\mathrm i(v\cdot p)\mathcal O_p$. By invariance of the original Haar, action and Majorana density under one-site translations,
$$
(1-e^{\mathrm i a p_\mu})\langle\mathcal O_p\rangle_{g,0}=0
\quad\text{for each axis }\mu,\qquad
\langle Q_\xi^2\mathcal O_p\rangle_{g,0}=0
\quad\text{if }j=0\text{ or }j\notin N\mathbb Z^4 .
$$
This holds at fixed cutoff and any positive bare coupling. In particular every fixed physical Fourier label obeys it for all sufficiently large $N$. Polarization gives the corresponding anticommutator for every pair of supersymmetry parameters. This calculation concerns the algebraic square on bosonic insertions. A single variation of an odd insertion under the same measure still contains the dynamical gauge-force pairing in §4. For disjoint fixed physical test supports, [a finite filtered gluino sum](separated_gluino_spectrum.md) reduces that pairing to physical energies through a constant times $\log N$ with an error bounded by any prescribed inverse power of $N$.

## 8. The contact term of the same current at zero total momentum

Allow $f,h$ of §4 to have overlapping supports in physical units. Write $F_{\rho\sigma}=F^i_{\rho\sigma}T_i$ in the Pauli basis, lowering the color with its metric. At every fixed cutoff the contact term to be **added to the right side** of the boxed equation of §4 is
$$
-\tfrac14 \int f(x)h(x)\,\sigma^{\rho\sigma}
              \langle F^i_{\rho\sigma}(x)F_{i,12}(x)\rangle_{g,0}\,\mathrm d^4x .
$$
In fact the differentiated-gluino term is $-\sigma^{\rho\sigma}\operatorname{tr}((\not D\lambda)F_{\rho\sigma})$. Acting on the column-to-row covariance produces the identity kernel on spin and color. Each fundamental trace supplies $-\delta_{ij}/2$ and their product gives the factor $1/4$. All products of curvatures are smooth at fixed links and cutoff. At the gluino zeros the smeared mass limit is justified by the same minors as in §4.

Choose the row spectator $\mathcal O_\sigma(h)=\int h\,\operatorname{tr}((\lambda^T C)F_{\alpha\beta})\sigma^{\alpha\beta}\,\mathrm d^4y$, with both ordered frame indices contracted, and choose $f=1$. The derivative on the current test vanishes. The exact gauge-force integral then equals the remaining Clifford contraction:
$$
2\int\gamma^\nu
 \left\langle\operatorname{tr}(\lambda\nabla^{0\mu}F_{\mu\nu})(x)\,
                    \mathcal O_\sigma(h)\right\rangle_{g,0}\,\mathrm d^4x
=\int h\,\langle\gamma(F^i)\gamma(F_i)\rangle_{g,0}\,\mathrm d^4y .
$$
Here $\gamma(F^i)=\sigma^{\alpha\beta}F^i_{\alpha\beta}/2$. Its square after color contraction decomposes into $-|F|^2\mathbf1$ and the four-form $F^i\wedge F_i$ acting by the Clifford volume element. In particular the spin trace divided by four on the right is exactly $-\int h\langle |F|^2\rangle\,\mathrm d^4y$. At $h=1$ the four-form integrates to zero on every invertible background by charge zero and Chern–Weil. Thus the full right-hand matrix in this case is $-\langle\|F_{\nabla^0}\|_2^2\rangle_{g,0}\,\mathbf1$. At $g^2=K/\log N$ its absolute scalar lies between $c_K N^4g^2$ and $C_K N^4g^2$ by the [independent-link estimate for reconstructed curvature, §3](plaquette_distribution.md). The physical renormalization of this local product and the separated low-energy spectral matrix elements enter the continuum current problem. [Kernel saturation and charge](chiral_pair.md) · [Pauli and Clifford normalization checks](supercurrent_channels.py)

In the vacuum Ward equation for this Clifford-contracted spectator, the entire contact distribution on smooth fixed tests is determined up to errors of every inverse power by the constant-test coefficient. Explicitly for each $P>0$ and smooth physical test $h$,
$$
\left\|-\int h\,\langle\gamma(F^i)\gamma(F_i)\rangle_{g,0}\,\mathrm d^4x
-\frac{\langle\|F_{\nabla^0}\|_2^2\rangle_{g,0}}{\ell^4}\,
                  \mathbf1\int h\,\mathrm d^4x\right\|
\le C_{P,h,K,\ell}N^{-P} .
$$
For a joint smooth test at the current and spectator, use its restriction $h$ to the diagonal. To prove the estimate, translate the test by all lattice sites and average. Exact covariance of the reconstruction and translation invariance of the massless probability preserve the integral. The averaged test retains only physical Fourier labels in $N\mathbb Z^4$. For every integer $j>4$ its sup distance from the constant torus mean is bounded by $C_{j,h}N^{-j}$: sum the absolute nonzero surviving coefficients using the $j$-derivative Fourier bound. The integrated norm of the matrix density is bounded by $C\langle\|F_{\nabla^0}\|_2^2\rangle\le C_K N^4 g^2$. Its integrated matrix equals $\langle\|F_{\nabla^0}\|_2^2\rangle\mathbf1$ with the contact sign already included. Taking $j>P+4$ proves the display. Subtracting the exact spatial mean therefore removes this vacuum contact on smooth tests. Additional insertions and the separated gauge-force sum still require their own renormalization estimates.
