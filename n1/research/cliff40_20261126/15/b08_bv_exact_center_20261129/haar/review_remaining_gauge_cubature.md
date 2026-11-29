# Independent review: complete remaining-Haar error and signed error Gram

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/signed_haar_38`.
Author reviewed: `/root`. Human operator: Li Botao.
This is a separate internal AI analytic review and independent replay.
It is not human refereeing or a formal proof build.

Reviewed proof:
[remaining_gauge_cubature.md](../gauge_error/remaining_gauge_cubature.md).
SHA-256: `d2b4c7879b9bd0832cf6ad4d165e51d57e5a597959319bb5709f4f678d65b494`.
The checker and frozen certificate hashes are recorded in
[remaining_gauge_cubature_independent_replay.json](remaining_gauge_cubature_independent_replay.json).

## 1. Analytic checks of the actual original degrees

The per-edge rank argument is valid. The two directed Wilson hops on
one unoriented edge supply one skew Majorana endpoint bilinear. Its
forward spin matrix has rank two, and its complete adjoint color matrix
has rank three. Consequently its coefficient has rank six and its
seventh Grassmann power vanishes. Every complementary Pfaffian
therefore has a representative of degree at most twelve in the four
quaternion coordinates of that link. This bound does not depend on
the number of lattice sites and requires no inverse of a physical or
retained matrix.

The original separated probe and sink curvature supports are disjoint
at `t=N/3`, `N>=36`, including the sink's centered difference. One
clover occurrence adds at most one to the degree on each of its four
links. Thus thirteen is a valid per-link degree for all six complete
readouts. A mass insertion adds no gauge coordinates.

The degree-sixteen claim for the complete `B_0` family also passes.
In the product remainder, the product of the two transported color
factors contracts with `Ad(U)^T Ad(U)=1`. Each remaining term contains
at most one adjoint transport and one fundamental clover factor on an
edge. The endpoint-transported gauge force obeys the same degree-three
bound. The cubic term has the differentiated adjoint hop and at most
one additional adjoint endpoint transport, hence degree at most four.
The separated probe cannot add a further factor on these remote
links. Together with the complementary Pfaffian degree twelve this
gives sixteen. This argument uses the recombined full source
polynomial, not its separate rational fine-factor representation.

## 2. Gauge truncation, exact cubature, and original normalization

The positive gauge polynomial in equation (3) is a lower bound for
the original scalar gauge weight, including the exact prefactor
`N^(-48 N^4)`. It says nothing about the sign of the Pfaffian or of a
source coefficient. The product remainder in equation (5) follows
from the positive exponential tail and the union bound for
`1-product(1-r_p)`.

The Hopf-coordinate Haar rule is exact at the claimed degree. Its
angular rule has strictly more nodes than the largest retained
frequency. A surviving angular monomial is a polynomial in the
radial variable of degree at most half its quaternion degree. The
stated Gauss rule integrates that degree. The proof keeps all four
real coordinates on each original SU(2) link and takes the full
product over the `4N^4` links.

I checked the factor in the two-product error independently. If
each complete source error is bounded by the right side of equation
(11), each product difference has two source errors. Each of `P`
and `widehat delta` has two products. This gives exactly

\[
24N^4\left(\frac Mh\right)^2
\frac{(2\beta_N)^{L+1}}{(L+1)!}
\]

after division by the same original `(Z_N c_2)^2`. The exponent
arithmetic in equation (13) is correct:

\[
\log\!\left[24N^4(M/h)^2\right]
=N^4(4400+12\log10+128\log\beta_N)
 +14\log N+\log(24\cdot576^2).
\]

The factorial bound and the displayed ceiling therefore give the
stated strict `N^(-p)` error along `beta_N=4 log N`, uniformly on
the original mass interval. The original complete-current lower
bound is an inherited input; this review does not replace it by a
different local current norm.

The independently replayed exact log intervals give, at `N=36` and
`p=2`,

\[
L+1=744999842,\qquad L=744999841,
\qquad\text{normalized error}<\frac1{1296}.
\]

This is certified degree arithmetic. The physical quadrature with
that degree has not been executed.

## 3. Finite-weight reality and the full complex Gram

The author's clarification of finite-weight reality is sufficient.
In the original full Clifford frame, let `J=gamma_1 gamma_3` in this
paragraph only. Direct four-by-four multiplication verifies

\[
J\gamma_\mu^*J^{-1}=\gamma_\mu,\qquad
J^TCJ=C,\qquad [J,\gamma_0]=0,\qquad\det J=1.
\]

All original adjoint transport matrices and clover color coefficients
are real. The full Berezin change of coordinates therefore preserves
the action, oriented measure, and both original readout matrices
`C` and `C gamma_0`. Replacing the original scalar gauge weight by
another real scalar weight preserves this reality proof. No
pointwise positive source or Pfaffian assumption is required.
The independent replay reconstructs this full spinor frame and
checks these identities directly.

The joint Gram in equation (12b) retains the full complex polynomial
and its conjugate before taking the real Hermitian form. This is a
positive semidefinite matrix for real coefficient vectors. Its
off-diagonal is the signed integral that appears in the full
two-output norm; replacing it by an absolute value would be a
different bound.

The difference between the original two-history gauge weight and the
product of the finite weights is nonnegative. Its pointwise value
and its total mass are bounded by twice the one-history relative
tail in equation (5). Cauchy–Schwarz against this positive scalar
weight, followed by its pointwise bound, gives precisely equation
(12c), with the square of that factor and the original fourth power
`(Z_N c_2)^4` in the denominator. The source polynomials remain
signed inside this argument.

I expanded all entries in equation (12d). The two diagonal entries
and the four signed terms in the off-diagonal have the stated
conjugation and history order. After reuse, six real diagonal
bilinears and seven potentially complex off-diagonal bilinears
suffice. Their per-link degree is at most twenty-six, so the
seven-by-twenty-seven-by-twenty-seven one-link rule is exact:

\[
7\cdot27^2=5103.
\]

Those bilinears have two complete fermion copies inside the auxiliary
norm integral. They do not identify the two independent histories
of the physical numerator or determinant. None of the thirteen
physical bilinears was evaluated by the author or by this review.

## 4. Contacts and replay

The derivative boundary term in equation (15) is necessary and has
the correct negative sign. Differentiating a degree-`L` positive
Taylor polynomial removes its highest retained term from the
exponential force relation. The product rule produces exactly the
sum over the differentiated plaquettes displayed there. The bound
in equation (16) follows from six plaquettes per link and
`|X x_p|<=1/2`. Its mass-independent weight does not remove any
explicit cubic-source derivative, Pfaffian derivative, or
normalization contact.

The review replay runs the five author groups without calling the
author's main. Its reconstructed output is exactly
equal to the frozen certificate. A separate full-spinor calculation
adds 133 exact matrix-entry, determinant, and rank checks for the
finite-weight reality argument and the rank-two spin factors. No
review operation writes into the author's `gauge_error/` directory.

I also reviewed the author's final checker-only change: the default
execution now compares the frozen receipt, and only an explicit
`--write-certificate` request regenerates it. The scientific
computations, proof, and certificate values did not change. The
reviewer receipt was refreshed to pin this final verifier.

The replay program is
[review_remaining_gauge_cubature.py](review_remaining_gauge_cubature.py).
It can be run read-only after the reviewer receipt is frozen.

## 5. Decision and precise remaining gap

The complete Haar remainder, exact cubature, source-degree argument,
finite-weight reality, signed two-history Gram, and contact formula
pass this review in their stated finite-method scope. They give a
rigorous evaluation procedure and a trajectory-valid error budget.

They do not evaluate a physical signed `P` center, provide a
determinant margin at the same admissible mass, or construct a
tuned family. The uncomputed physical centers and the uncomputed
signed auxiliary Gram are the remaining inputs to the proposed
certificate. No physical `N=36` integral was performed. No practical
speedup over direct Ward was established. The unchanged acceptance
criterion therefore gives zero new completion credit from this
result. The reviewed starting score remains `40.44`.
