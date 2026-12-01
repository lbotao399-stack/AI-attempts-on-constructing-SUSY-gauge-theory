# Two distinct Wilson shifts of the adjoint instanton zero modes

Use the adjoint Wilson–Majorana regulator in four dimensions, with periodic
fundamental gauge links, periodic spatial fermions and antiperiodic time.
There is a fixed smooth charge-one connection on a sufficiently large
continuum torus, with lattice discretizations at spacing \(h\downarrow0\),
for which the oriented full Pfaffian is strictly negative at
\(m=-\tau h^2\) throughout a fixed closed positive interval of \(\tau\).
The interval lies between distinct shifts of the two chiral zero-mode
doublets. Every fundamental plaquette has curvature \(O(h^2)\).
The field can be chosen with continuum Yang–Mills action arbitrarily
close to the one-instanton action. This is a fixed continuum-volume
limit and does not estimate the original ensemble probability.

## The two kinetic shifts on \(\mathbb R^4\)

Use \(T_a=-i\sigma_a/2\) and the self-dual 't Hooft symbols with
\(\eta^a_{i4}=\delta_{ai}\), \(\eta^a_{ij}=\epsilon_{aij}\).
The regular-gauge BPST connection of size \(\rho>0\) is
\[
 A_\mu^a=\frac{2\eta^a_{\mu\nu}x_\nu}{u},
 \qquad u=|x|^2+\rho^2,\qquad f=\frac{\rho^2}{u^2}.
\]
Write \(\tau_i=i\sigma_i,\ \tau_4=I\),
\(\bar\tau_\mu=\tau_\mu^\dagger\), and \(X=\sum_\mu x_\mu\tau_\mu\).
For any constant two-spinors \(\xi,\eta\), take
\[
 \lambda_{\rm s}^a=f\sigma_a\xi,\qquad
 \lambda_{\rm c}^a=f\sigma_a X\eta .
\]
These are the supersymmetric and superconformal gluino mode profiles.
Their conventions can also be checked directly. With
\(D_\mu=\partial_\mu+\operatorname{ad} A_\mu\), the product of the Pauli and
't Hooft symbols gives
\[
 \sum_\mu [D_\mu(f\sigma_a)]\tau_\mu=0.
\]
In detail, the coefficient of \(x_\nu f/u\) is
\(-4\sigma_a\tau_\nu+
 2\sum_{\mu,b,c}\epsilon_{abc}\eta^b_{\mu\nu}\sigma_c\tau_\mu\).
For \(\nu=4\) the second term is \(4\sigma_a\). For \(\nu=i\) it is
\(2i[-\sigma_i\sigma_a+3\delta_{ai}I]-2\epsilon_{aic}\sigma_c
=4i\sigma_a\sigma_i\). Taking adjoints yields the Weyl equation for the
matrix-valued \(f\sigma_a\).
Also \(\sum_\mu\bar\tau_\mu\sigma_a\tau_\mu=0\), proving the equation
for \(f\sigma_a X\). This is the convention of the two classes in
[the instanton gluino-mode calculation](https://arxiv.org/abs/hep-th/9902018).

The Laplacian relation on these profiles is
\[
 -\sum_\mu D_\mu^2\lambda_{\rm s,c}=16 f\,\lambda_{\rm s,c}.
 \tag{1}
\]
For \(f\sigma_a\), one has \(\sum_\mu x_\mu A_\mu=0\),
\(\sum_\mu\partial_\mu A_\mu=0\), and
\(\sum_\mu (A_\mu^b A_\mu^{b'})=4|x|^2u^{-2}\delta_{bb'}\).
Hence the adjoint \(A_\mu^2\) contribution to \(-D^2\) is
\(8|x|^2u^{-2}\) times the identity, and
\(\Delta f=8\rho^2(|x|^2-2\rho^2)u^{-4}\). This gives (1) on
\(f\sigma_a\). In the conjugate profile, the extra cross derivative is
\(-2\sum_\mu D_\mu(f\sigma_a)\tau_\mu=0\) by the displayed identity.

The two mode spaces are mutually orthogonal by parity, and the
compression of \(-D^2\) also has zero cross term by (1).
Within each mode space the spin Gram form is a scalar, since
\(X^\dagger X=|x|^2 I\) and \(\sum_a\sigma_a^\dagger\sigma_a=3I\).
The ratio of the \(f^3\) and \(f^2\) radial integrals, with weights \(1\)
and \(r^2\) respectively, is
\[
 \frac{\int_0^\infty r^{3+2k}f(r)^3\,dr}
      {\int_0^\infty r^{3+2k}f(r)^2\,dr}
 =\rho^{-2}\frac{B(2+k,4-k)}{B(2+k,2-k)}
 =\begin{cases} 3/(10\rho^2),&k=0,\\1/(10\rho^2),&k=1.\end{cases}
\]
Thus the two eigenvalues of the compressed Wilson kinetic correction
\(-D^2/2\) are \(12/(5\rho^2)\) and \(4/(5\rho^2)\), each of complex
multiplicity two.

## A fixed large thermal torus with a split chiral kernel

Take a continuum torus of side \(R\). The standard singular-gauge BPST
potential is \(O_\rho(r^{-3})\), with first derivative \(O_\rho(r^{-4})\).
Use the winding-one regular-to-singular transition on an annulus,
then cut the singular-gauge potential to zero between radii \(R/8\)
and \(R/4\). This defines a smooth connection on the charge-one bundle,
exactly BPST up to gauge inside \(R/8\) and exactly flat in the exterior.
The topological charge is the degree of the transition on \(S^3\).
Its anti-self-dual curvature is supported on the cutoff annulus and has
\(L^2\) norm \(O_\rho(R^{-2})\). The total curvature action differs from
the BPST action by \(O_\rho(R^{-4})\), since both the cutoff curvature
and the original curvature tail are \(O_\rho(r^{-4})\) there.
Use the antiperiodic spin structure in the fourth direction.

There is a uniform covariant Poincaré bound
\(\|\psi\|_2\le C R\|\nabla_A\psi\|_2\) for this connection.
Indeed on the spatial slab \(x_1\in[R/3,R/2)\) all temporal lines are
in the exterior trivialization with zero connection. The ordinary
antiperiodic inequality bounds the \(L^2\) norm on that slab by
\(C R\) times the temporal derivative there. The scalar Kato inequality
and the periodic scalar Poincaré bound, using a subset of fixed positive
volume fraction to control the constant part of \(|\psi|\), extend this
to the whole torus. The same Kato inequality and the scaled scalar
Sobolev bound give \(\|\psi\|_4\le C\|\nabla_A\psi\|_2\).
Both arguments apply to the full adjoint spinor bundle, since the
fiber norm is single-valued and the spin twist has modulus one.

By the chiral Weitzenböck formula, the opposite-chirality Dirac square
has quadratic form at least
\(\|\nabla_A\psi\|_2^2-C\|F^-\|_2\|\psi\|_4^2\).
Take \(R\) sufficiently large to absorb the second term.
Thus the opposite chirality has no zero mode and its Dirac singular
values are at least \(c/R\). The spin Dirac index on this flat torus is
the adjoint Chern character, of magnitude four for charge one.
The flat spin twist does not modify it. Hence the original chirality
has exactly four complex zero modes, and its nonzero singular
spectrum has the same \(c/R\) lower bound by adjointness.

Cut the four BPST profiles off smoothly strictly inside \(R/8\)
and view them in the glued bundle. The \(L^2\) Weyl residual is
\(O_\rho(R^{-2})\), since the slower profile is \(O_\rho(r^{-3})\)
and the cutoff derivative is \(O(R^{-1})\) on annulus volume \(O(R^4)\).
The projections onto the exact kernel differ in \(L^2\) by
\(O_\rho(R^{-1})\) by the singular gap. They differ in covariant
first derivative norm by \(O_\rho(R^{-1})\) as well, using the
full chiral Weitzenböck estimate with bounded \(\|F\|_\infty\) and
their stated Weyl residual. The BPST tail and its derivative have
\(L^2\) norms going to zero. Hence the kernel Gram matrices and their
covariant Laplacian matrix converge, as \(R\to\infty\), to the two
BPST values. In real adjoint color, the quaternionic spin
antiunitary \(i\sigma_2\) followed by complex conjugation commutes
with the zero-mode projection and with the covariant Laplacian.
Each compressed eigenvalue has even multiplicity. The separated
small and large clusters are therefore two distinct doublets on
each sufficiently large fixed torus. Fix such a torus and a closed
positive interval strictly between the two shifts of \(-D^2/2\).

## Wilson spectral convergence and the exact sign at fixed \(R\)

At each lattice vertex pick a fundamental fiber frame and use continuum
parallel transports along edges for the links. These are ordinary
periodic link variables on the vertex torus. The antiperiodic temporal
sign is carried by the spin shifts. At fixed \(R\) use \(h=R/N\).
All plaquettes have chord distance \(O_R(h^2)\) by their local holonomy
expansion, including those across bundle chart overlaps.

Let \(T_\mu\) be the adjoint covariant shifts including the spin seam,
\(B_\mu=I-T_\mu\), \(W_\mu=B_\mu^\dagger B_\mu/2\),
\(W=\sum_\mu W_\mu\), and
\(A=\sum_\mu\gamma_\mu(T_\mu-T_\mu^\dagger)/2\).
The Wilson matrix is \(D_h=W+A-\tau h^2\).
Every commutator of distinct directional unitary shifts or their
inverses has norm \(O_R(h^2)\) by the plaquette bound.
Writing \(A_\mu=(T_\mu-T_\mu^\dagger)/2\), the identity
\(W_\mu^2-A_\mu^2=2W_\mu\) is exact. Anticommutation of the
gamma matrices shows that \(A^\dagger A+\sum_\mu A_\mu^2\)
is \(O_R(h^2)\), and the commutator in the cross term of
\(D_h^\dagger D_h\) has the same bound. For \(\mu\ne\nu\),
commuting \(B_\mu\) through the \(\nu\) terms shows
\(W_\mu W_\nu=(B_\nu B_\mu)^\dagger (B_\nu B_\mu)/4+O_R(h^2)\).
For \(\tau\) in any fixed bounded interval these identities give
\[
 \|D_h\psi\|_2^2+C_R h^2\|\psi\|_2^2
       \ \ge\ 2\langle\psi,W\psi\rangle .
 \tag{2}
\]
The lattice norm here uses \(h^4\) per vertex.

For a smooth continuum test section, covariant Taylor expansion along
each edge gives in that norm
\[
 h^{-1}D_h\psi_h
   =(\slashed D_A\psi)_h
          +h\left[\left(-\tfrac12 D^2-\tau\right)\psi\right]_h
          +O_R(h^2),
 \tag{3}
\]
where the subscript denotes the sample in the lattice frames.
Let \(\widetilde H_h=\Gamma D_h/h\) and
\(H_{\rm c}=\Gamma\slashed D_A\) for the Hermitian chiral matrices.

For completeness, (2) excludes extra Wilson low modes at this fixed
continuum volume. A normalized lattice eigenvector of
\(\widetilde H_h\) of bounded eigenvalue has uniformly bounded
discrete covariant first derivatives by (2).
In each smooth frame, the ordinary neighbor differences divided by \(h\)
are bounded after multiplication by a fixed local partition-of-unity
cutoff. The smooth link coefficients differ from identity by \(O_R(h)\).
Piecewise affine interpolation in these fixed charts then has bounded
ordinary \(H^1\) norm and differs in \(L^2\) from the sampled step
interpolant by \(O_R(h)\). Compactness in \(L^2\) follows on the
finitely many charts, with compatible limits on overlaps since the
transition functions are smooth. Inner products and norms pass to
the limit. Test the eigenvalue equation against sampled smooth
sections using Hermiticity and (3). Any convergent sequence of the
bounded eigenvalues and corresponding normalized vectors limits to
a normalized continuum eigenvector of \(H_{\rm c}\).

Choose \(\epsilon>0\) below the fixed nonzero continuum spectral gap
of \(H_{\rm c}\). The four sampled smooth zero modes give a
four-dimensional lattice subspace on which
\(\|\widetilde H_h\psi\|_2\le C_R h\|\psi\|_2\), by (3) and convergence
of their Gram matrix. The squared Hermitian matrix therefore has at
least four eigenvalues of magnitude below \(\epsilon\) for small \(h\).
If there were more, the preceding compactness argument would give
five orthonormal continuum eigenvectors with eigenvalues in
\([-\epsilon,\epsilon]\), contrary to the four-dimensional kernel.
This count is uniform in \(\tau\) in a compact interval, by the same
argument for any sequence \(\tau_h\) in that interval.

Write \(P_h\) for the orthogonal projection onto the sampled
zero-mode subspace and \(Q_h\) for the actual spectral projection
\(|\widetilde H_h|<\epsilon\).
The estimate on \(\widetilde H_h P_h\) implies
\(\|(I-Q_h)P_h\|\le C_Rh/\epsilon\). Since the ranks agree,
the distance of these orthogonal projections is \(O_R(h)\).
On \(P_h^\perp\), the norm of \(\widetilde H_h\) acting on any vector
is at least \(\epsilon\) times the norm of its \(Q_h^\perp\) part.
Its \(P_h\) output is only \(O_R(h)\) by selfadjointness and (3).
Thus \(P_h^\perp\widetilde H_h P_h^\perp\) is invertible with
bounded inverse. The off-diagonal blocks of \(\widetilde H_h\)
for \(P_h\oplus P_h^\perp\) have norm \(O_R(h)\).
By (3), the Schur matrix on the orthonormalized samples is
\[
 h\,\Gamma|_{\ker\slashed D_A}
       \left[P_{\ker}(-D^2/2)P_{\ker}-\tau I\right]+o_R(h),
 \tag{4}
\]
since the Schur correction is \(O_R(h^2)\)
and the relevant sampled inner products converge.
The high-block inertia is constant in \(\tau\) on the fixed interval.
For \(\tau=0\) the leading low matrix has four eigenvalues with
the same chirality sign. Between the two distinct shifts of
\(-D^2/2\) exactly two of those eigenvalues reverse sign.

Use the [quaternionic inertia relation][inertia] for the original
Wilson–Majorana orientation. The real adjoint Hermitian Wilson
matrix has paired eigenvalues under its antiunitary with square
\(-I\). Changing the negative inertia by two flips the Pfaffian
sign. At \(\tau=0\) the Wilson matrix is nonsingular by (4) and
the high-block bound. Accretivity for every positive mass fixes
its Pfaffian orientation positive there by continuity. Hence the
Pfaffian at the intermediate negative mass is negative and
nonsingular on the entire chosen closed \(\tau\) interval.

The fundamental Wilson action converges to
\(\frac18\int\sum_{\mu<\nu}|F_{\mu\nu}|^2\,dx\).
For the BPST field the integrand before the factor \(1/8\)
is \(96 f^2\), with integral \(16\pi^2\).
For the glued connection this yields \(S_W=2\pi^2+O_\rho(R^{-4})+o_R(1)\).
Thus the Boltzmann action in the convention \(4S_W/g^2\) has
the one-instanton coefficient up to an arbitrarily small
fixed-volume error and the lattice approximation error.

[inertia]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/198
