# The vacuum angle on the complete compact Wilson–Majorana lattice

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/theta_lattice`.  
Task: Issue 149, original Wilson B08 and the user's explicit theta requirement.  
Input: PR 166 at `441e3e58991506885146b25f1708432528c0c093`.

## 1. The existing action and the additional physical parameter

The pinned [model](sources/scope_and_packets.md) integrates every
fundamental SU(2) link with probability Haar measure, uses one complete
adjoint Wilson Majorana field, and has periodic gauge fields and
antiperiodic temporal gluinos. The pinned
[current and action](sources/current_and_ward.md), equations (1)–(4), fix
the normalization. In these conventions the theta-dependent weight is

\[
 \exp\left[-\beta\sum_p
       \left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
       -\tfrac12\lambda^T C D_W(m)\lambda
       +i\theta Q(U)\right],
 \qquad \beta=4/g^2.                                      \tag{1}
\]

Here Q is an integer gauge observable defined below. The sign in (1)
means that the Euclidean action contains \(-i\theta Q\). No change is
made to the Majorana measure \(d_C\lambda=d\lambda/\operatorname{Pf}C\),
the mass normalization, or any original source. At theta zero (1) is
exactly the previously assessed action. The previous positive-transfer
proofs concern that theta-zero action; this note does not import their
positivity conclusions at nonzero theta.

The definition below gives one explicit finite-lattice extension. The
choice of topological charge on rough links is additional regulator
data. Its continuum universality under the interacting measure is not
asserted by defining it.

## 2. An integer charge with every compact link retained

Use the original four Euclidean gamma matrices. The chirality sign and
orientation are fixed by the convention in Adams's equation (2): the
continuum charge is \(-\int\operatorname{tr}_{\mathbf2}(F\wedge F)/(8\pi^2)\).
The auxiliary probes below use four full spin rows and the fundamental
two-dimensional color representation. They are matrix-valued functions
of the existing links, not added dynamical fields. All 16 independent
choices of periodic or antiperiodic boundary sign are used. These probe
signs do not change the physical gluino's antiperiodic temporal condition.
Using all 16 makes the declared charge invariant under the original
flat center symmetry, including on rough links.

For a four-tuple \(\sigma\in\{+1,-1\}^4\), the transport
\(T_{\mu,\sigma}^{\mathbf2}\) uses the fundamental link and multiplies
a crossing of the closing edge in direction mu by \(\sigma_\mu\).
Define the dimensionless mass-zero fundamental Wilson matrix and its
Hermitian negative-mass kernel by

\[
\begin{aligned}
 D_{W,\sigma}^{\mathbf2}(0)
 &=4-\frac12\sum_{\mu=0}^3
       [(1-\gamma_\mu)T_{\mu,\sigma}^{\mathbf2}
          +(1+\gamma_\mu)(T_{\mu,\sigma}^{\mathbf2})^\dagger],\\
 H_\sigma(U)&=\gamma_5[D_{W,\sigma}^{\mathbf2}(0)-1].
\end{aligned}                                                \tag{2}
\]

The probe parameter is fixed at negative Wilson mass minus one; it is
independent of the physical bare mass m. The matrix has exactly
\(8N^4\) complex rows for every sigma. Gamma-five Hermiticity gives
\(H_\sigma^\dagger=H_\sigma\). When it is invertible its sign is the
full matrix \(H_\sigma(H_\sigma^2)^{-1/2}\). Define its integer diagnostic
by

\[
 q_\sigma(U)=
 \begin{cases}
  -\tfrac12\operatorname{Tr}[H_\sigma(U)(H_\sigma(U)^2)^{-1/2}],
        &\det H_\sigma(U)\ne0,\\
  0,&\det H_\sigma(U)=0.
 \end{cases}                                                \tag{3}
\]

Every eigenvalue of the sign is plus or minus one. Because their total
number is the even integer \(8N^4\), their difference is even. Hence

\[
             q_\sigma(U)\in\mathbb Z,
             \qquad |q_\sigma(U)|\le4N^4.                   \tag{4}
\]

These statements hold on the entire configuration space, including the
stated singular-set definition. No spectral subspace of either physical
or diagnostic fermions has been removed. Each expression (3) is the full
fundamental overlap index with the conventional minus sign, away from
its exceptional set; the physical adjoint Wilson action remains (1).

Sort the 16 integers into nondecreasing order, and write
\(q_{(8)}\) and \(q_{(9)}\) for the two middle values. The declared
charge in (1) is the following fixed integer choice:

\[
 \boxed{Q(U)=
 \begin{cases}
 q_{(8)}(U),&q_{(8)}(U)>0,\\
 q_{(9)}(U),&q_{(9)}(U)<0,\\
 0,&q_{(8)}(U)\le0\le q_{(9)}(U).
 \end{cases}
 \qquad Q(U)\in\mathbb Z,\quad |Q(U)|\le4N^4.}             \tag{4a}
\]

This rule is invariant under any permutation of the 16 diagnostics.
Negating all diagnostics reverses their order and sends (4a) to its
negative. If all 16 diagnostics are the same integer, (4a) equals that
integer. These three exact properties give center invariance, parity,
and classical matching respectively. Rule (4a), including its behavior
when the probe indices disagree on rough links, is explicit additional
regulator data. It is not a universality theorem.

Gauge transformations conjugate each \(D_{W,\sigma}^{\mathbf2}\),
\(H_\sigma\), and its sign by the same unitary site matrix. Thus every
diagnostic and Q are gauge invariant, including their singular-set
prescriptions. The spectral sign is continuous on the invertible
Hermitian matrices, and its integer trace is locally constant. Q is
therefore a bounded measurable function, locally constant wherever all
16 kernels are invertible.

### The exceptional set has Haar measure zero

Every entry of each kernel is real analytic in the coordinates of the compact
connected manifold \(\mathrm{SU}(2)^{4N^4}\), so its determinant is a real
analytic function. It is not identically zero. At identity links the
boundary-shifted Fourier momenta p give the exact identity

\[
 H_\sigma(\mathbf1;p)^2=
 \left[\sum_\mu\sin^2p_\mu+
       \left(\sum_\mu(1-\cos p_\mu)-1\right)^2\right]\mathbf1
 =\left[1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\right]\mathbf1
 \ge\mathbf1.                                               \tag{5}
\]

The momenta p use the boundary shifts specified by sigma; (5) holds
for all real p and hence for every probe. For completeness, the zero
set of a nonzero real analytic function on
a connected analytic manifold has zero smooth volume. At each zero
some finite derivative is nonzero; otherwise its Taylor series and
analytic continuation would make the function identically zero. Split
the zeros according to a first nonzero derivative. Each piece lies in a
regular zero hypersurface of a derivative of one lower order. A countable
coordinate cover and the implicit function theorem give zero volume for
the union. Haar measure is a smooth volume here. This proves

\[
              \int_{\bigcup_\sigma\{\det H_\sigma=0\}}dU=0.
                                                               \tag{6}
\]

The set in (6) is retained, with each singular diagnostic assigned zero
as in (3) and the total charge still given by (4a); it is not an
admissibility cut. Assigning any other bounded integer total charge on
that null union would give the same coefficientwise ordinary integrals
below. This statement does not make
the distributional derivative of the phase zero at sector interfaces.
That derivative depends on the traces from the adjacent open strata,
not on the chosen value on their common null set.

### Exact flat-center invariance

Multiply every link by a sign \(z_e\in\{+1,-1\}\) such that the product
around every elementary plaquette is one. Such a closed sign assignment
is a vertex sign transformation times four closing-sheet signs. Choose
vertex signs by path transport on a fundamental cut box; the plaquette
condition makes them independent of contractible path moves. The four
residual signs are the noncontractible cycle holonomies. The vertex
part conjugates the probe matrix, and the four closing-sheet signs
permute its 16 boundary-sign choices. Hence

\[
 \{q_\sigma(zU):\sigma\in\{\pm1\}^4\}
 =\{q_\sigma(U):\sigma\in\{\pm1\}^4\},
 \qquad Q(zU)=Q(U).                                      \tag{6a}
\]

The equality is of multisets and also holds when some kernels are
singular. The plaquette action is unchanged, and the complete physical
adjoint operator and every adjoint source are unchanged link by link.
Thus (1) preserves the original flat center symmetry at every theta.
A nontrivial external center two-form background is a different
extension problem; (6a) supplies no anomalous background transformation
law for it.

## 3. The complete source functional is a finite Fourier polynomial

Let \(\eta\) denote the original full independent Grassmann source at
every site, spin row and adjoint color, with the original ordering. Its
unnormalized functional for (1) is

\[
 Z_N(m,\beta,\theta;\eta)=
 \int dU\,e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)}
 e^{i\theta Q(U)}
 \int d_C\lambda\,
 e^{-\lambda^T C D_W(m)\lambda/2+\eta^T\lambda}.              \tag{7}
\]

All source coefficients, including fully saturated coefficients at
physical zero modes, are included before any division by a vacuum
coefficient. The physical matrix \(C D_W(m)\) in (7) is distinct from
the fundamental diagnostic kernels. Their singularity is not a
condition that removes or restricts a physical zero-mode stratum.

For an integer q between \(-4N^4\) and \(4N^4\), let
\(Z_{N,q}(m,\beta;\eta)\) be the full integral in (7), without its phase,
over the measurable set Q(U)=q. This is a decomposition of one complete
integral, with no selected charge sector. Exact finite additivity gives

\[
\boxed{
 Z_N(m,\beta,\theta;\eta)=
 \sum_{q=-4N^4}^{4N^4}e^{iq\theta}Z_{N,q}(m,\beta;\eta),
 \qquad
 Z_N(m,\beta,\theta+2\pi;\eta)=Z_N(m,\beta,\theta;\eta).}
                                                               \tag{8}
\]

At theta zero the sum is exactly the original source functional.
There are at most \(8N^4+1\) Fourier terms; some may vanish. No claim
is made that every value in this bound is realized at every finite N.
Every coefficient in the finite Grassmann polynomial is entire in
theta. In the fixed physical normalization of (7), it is also entire
in beta and polynomial in m. Indeed each Pfaffian minor is a polynomial
in the matrix entries, the plaquette sum lies in \([0,12N^4]\), the
charge is bounded by (4), and the link space is compact. These facts
justify differentiation on every compact complex parameter set.

For every nonnegative integer k, differentiation gives the complete
charge insertion with no extra contact convention:

\[
 \partial_\theta^k Z_N(m,\beta,\theta;\eta)
 =\sum_q(iq)^k e^{iq\theta}Z_{N,q}(m,\beta;\eta)
 =\int dU\,d_C\lambda\,(iQ(U))^k
 e^{-\beta\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)
       -\lambda^T C D_W(m)\lambda/2+i\theta Q(U)+\eta^T\lambda}.
                                                               \tag{9}
\]

The vacuum denominator can vanish at nonzero complex or real theta;
(8) alone supplies no global zero-free assertion. Where it is nonzero,
the complete normalized source functional is its usual quotient.
Products of physical amplitudes still use their separate integrations;
the sector decomposition does not identify their histories.

## 4. Exact spatial parity, including the Majorana orientation

Let P reverse the three spatial coordinates and preserve time. On
links, a reversed spatial oriented edge becomes the inverse link at
its reversed base point, while the temporal edge keeps its orientation.
This is an involution preserving every Haar factor and the Wilson
plaquette sum. It preserves the original thermal spin structure.

On each auxiliary fundamental spinor space let \(R_\sigma\) be site
parity followed by \(\gamma_0\). Evaluate site parity on the
quasiperiodic extension with boundary signs sigma; this includes its
seam signs. Its complete conjugation gives

\[
 D_{W,\sigma}^{\mathbf2}(U^P)
 =R_\sigma D_{W,\sigma}^{\mathbf2}(U)R_\sigma^{-1},
 \qquad \gamma_5R_\sigma=-R_\sigma\gamma_5,
 \qquad H_\sigma(U^P)=-R_\sigma H_\sigma(U)R_\sigma^{-1}.
                                                               \tag{10}
\]

Functional calculus in (3) gives
\(q_\sigma(U^P)=-q_\sigma(U)\), including its invariant singular set.
Negation reverses the complete list of 16 values, so the odd rule
(4a) gives

\[
                         Q(U^P)=-Q(U).                       \tag{11}
\]

For the physical adjoint Majorana variables the appropriate lift is
site parity followed by \(i\gamma_0\); call this full invertible map
\(R_M\). The phase i is required by the original C pairing:

\[
 (i\gamma_0)^T C(i\gamma_0)=C,
 \qquad \det(i\gamma_0)=1,
 \qquad R_M^T C R_M=C.                                    \tag{12}
\]

The first equality uses \(\gamma_0^T C=-C\gamma_0\). The four spin
eigenvalues of \(\gamma_0\) are two plus and two minus one, so its
determinant and the determinant of \(i\gamma_0\) are one. A permutation
of sites permutes blocks of 12 physical rows and also has determinant
one. Therefore \(\det R_M=1\), including the complete Berezin measure.
The same hopping covariance as in (10) holds in the adjoint, with its
unchanged temporal seam sign. Thus

\[
 R_M^T C D_W(U^P;m)R_M=C D_W(U;m),
 \qquad
 \operatorname{Pf}[C D_W(U^P;m)]
 =\operatorname{Pf}[C D_W(U;m)].                             \tag{13}
\]

The Pfaffian identity is polynomial and holds also when either matrix
has zero modes. Changing variables in the complete integral yields

\[
 Z_N(m,\beta,\theta;\eta)
 =Z_N(m,\beta,-\theta;R_M^T\eta),
 \qquad Z_{N,q}(m,\beta;0)=Z_{N,-q}(m,\beta;0).             \tag{14}
\]

Here the notation for the source transformation includes the same site
relabeling as R_M; all source rows transform together. For the vacuum,
(8) becomes the exact cosine expression

\[
 Z_N(m,\beta,\theta;0)=Z_{N,0}(m,\beta;0)
       +2\sum_{q=1}^{4N^4}\cos(q\theta)Z_{N,q}(m,\beta;0).
                                                               \tag{15}
\]

For real m and beta the oriented adjoint Wilson Pfaffian is real, so
the sector vacuum integrals are real. They are not assumed positive.
Parity evenness of the vacuum does not say that every original
spinor-source coefficient is even; its exact relation is (14).

## 5. Continuum matching and the unavoidable discontinuity

Adams's theorem, equations (16)–(18), applies to the fundamental Wilson
kernel at fixed negative mass parameter one. Each probe boundary sign
can be absorbed into the SU(2) bundle transition function as a flat
central factor. Its local curvature and Pontryagin charge are unchanged.
For each fixed smooth SU(2) connection on the four-torus, the theorem
therefore applies to all 16 probe twists along its admitted nested
refinement sequence, including the original three-to-one refinements.
Take the minimum of their 16 positive, background-dependent spacing
thresholds. Below that threshold along this sequence, every diagnostic
(3), and hence the selection (4a), equals

\[
                   -\frac1{8\pi^2}
                    \int\operatorname{tr}_{\mathbf2}(F\wedge F)
                                                               \tag{16}
\]

exactly. Choose frames independently at the finitely many vertices
and absorb bundle transition matrices into the seam links. This
represents the same diagnostic by periodic SU(2) link arrays and its
declared probe boundary signs; it is not an SO(3) theory or a twist of the
physical thermal gluino. The gamma convention in Adams is
anti-Hermitian, whereas (2) uses Hermitian gamma matrices; multiplying
his four gamma matrices by i gives (2) with the same oriented chirality.
This imported theorem is only smooth-background matching. No bound
uniform over the interacting rough-link ensemble follows.

There is a simple obstruction to requesting an everywhere continuous,
nontrivial, integer charge on the original link space. That space is
connected, so the continuous image of it in the discrete space
\(\mathbb Z\) is one point. Thus every continuous integer charge on
all original Wilson links is constant. A charge agreeing both with
the flat background and with a smooth nonzero-charge transcript at
sufficiently fine spacing cannot be everywhere continuous.

In particular the ordinary clover expression

\[
 -\frac1{32\pi^2}\sum_x
       \epsilon_{\mu\nu\rho\sigma}
       \operatorname{tr}_{\mathbf2}
       [F_{\mu\nu}^{\mathrm{clover}}(x)
        F_{\rho\sigma}^{\mathrm{clover}}(x)]                  \tag{17}
\]

is a continuous function of all original links. If (17) were integer
on all of them, it would be identically zero since it is zero at
identity links. Thus a nontrivial continuous clover charge cannot
produce a fieldwise exactly \(2\pi\)-periodic weight at finite cutoff.
The integer choice (4a) achieves (8) by having discontinuities among
the probe spectral-crossing interfaces. It imposes no plaquette admissibility
restriction. Its full rough-field locality and its control under
successive physical integrations remain to be established.

The finite verifier also supplies an explicit full compact configuration
on the \(2^4\) lattice for which the original four-leaf clover formula
has the value

\[
                 -\frac9{128\pi^2},
                 \qquad 0<\frac9{128\pi^2}<\frac1{128}<1.
                                                               \tag{18}
\]

All 64 fundamental links are specified exactly by rational unit
quaternions in the frozen program. The inequality uses \(\pi>3\).
Thus its clover value is not integer, without a rounding convention or
a numerical topological assignment. This is a finite convention
counterexample, not a statement about the typical interacting measure.

## 6. Scope of the continuation

Equations (1)–(15) define and prove an exact full-field finite-cutoff
theta family extending the original theta-zero law. They retain all
compact links, every original Majorana/source row, and all physical
kernel strata. Equation (16) supplies the stated classical comparison.
They do not prove a physical anomaly identity relating the adjoint
Wilson operator to four times (4a) on arbitrary rough links. A chiral
rotation of the physical Wilson field has its complete Wilson-breaking
insertion; the index of a separate probe cannot replace that insertion.

The old Ward integration by parts must also retain the derivative of
the phase across charge interfaces. Its derivative being zero inside
each open stratum does not discard the interfaces. The full distributional
formula is supplied separately in this continuation. The old positive
thermal-transfer positivity cannot be asserted unchanged at nonzero
theta. The companion current-parity calculation extends reality of
the particular six original readouts without assuming positive transfer.
No absolute Ward
determinant lower bound, actual critical mass, or new milestone credit
is claimed in this note.

## Primary references and verification boundary

- David H. Adams, [On the continuum limit of fermionic topological charge
  in lattice gauge theory](https://arxiv.org/html/hep-lat/0009026v2),
  equations (2), (14)–(18), Journal of Mathematical Physics 42 (2001),
  5522–5533, DOI [10.1063/1.1415087](https://doi.org/10.1063/1.1415087).
- Herbert Neuberger, [Exactly massless quarks on the
  lattice](https://arxiv.org/pdf/hep-lat/9707022), equation (8),
  Physics Letters B417 (1998), 141–144. This supplies the historical
  spectral-sign construction; it is not invoked to change the physical
  Wilson–Majorana fermion action.

The analytic proof supplies the arbitrary finite-volume statements.
The companion finite verifier checks only its declared finite Clifford,
gauge, parity, source, and charge conventions. It is not a proof of
continuum convergence, rough-field locality, or any unresolved B08 gate.
