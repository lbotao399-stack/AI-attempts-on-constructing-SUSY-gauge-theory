# Summed Ward identities and the bulk Chern--Simons channel

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This note uses the complete scalar output and the actual cover limit
proved in
[cover_templates_and_bulk_jets.md](cover_templates_and_bulk_jets.md).
It does not impose gauge invariance on a frozen-base chart atom.
It proves a statement about the bulk engineering jet. Finite-volume
jet differences and every nonlinear or winding contribution remain
in the exact finite-cutoff remainder.

## 1. The precise covariance statement used here

Let the scalar output be the real logarithm of the actual positive
compact integral at zero retained and original fermion sources.
The lifted fine Pfaffian has the proved positive branch on the stated
mass interval. For every periodic finite gauge transformation its
scalar logarithm is therefore exactly invariant, without an additive
integer phase.

The cover-template theorem gives one volume-independent translation
rule for its bulk coefficients, with complete rooted bound `K(g)` at
exponent `4b>0` and coarse radius `rho>0`. All fixed spatial moments
and finite Taylor degrees are absolutely summable. Thus the local
engineering jet of the **summed** functional obeys the ordinary full
gauge Ward identity modulo integrated derivatives. This conclusion
uses equality of the small cover templates, not only a uniform norm
at unrelated finite volumes.

At this point the absence of Lorentz invariance matters. A constant
one-form times a Chern--Simons three-form is a possible infinitesimally
invariant integrated term in four dimensions. The issue is explicitly
discussed in Barnich, Brandt and Henneaux,
[*Local BRST cohomology in gauge theories*, Sections 4.6 and 12.2,
especially pp.118--119](https://arxiv.org/pdf/hep-th/0002245).
Their discussion is used to identify the caveat; the low-degree
calculation and global exclusion below are given directly.

## 2. Direct low-degree scalar calculation

Assign engineering degree one to the connection and to an ordinary
derivative. All coefficients are constant tensors in the coordinate
directions; no rotational symmetry is imposed. The full adjoint SU(2)
color invariants at two and three factors are the complete matrix
traces of two and three Lie-algebra elements.

A degree-one scalar has a single color trace and is zero. Modulo
integrated derivatives, a degree-two scalar is a constant symmetric
tensor multiplying `tr A_mu A_nu`. Under the linear gauge change
`delta A_mu=partial_mu omega`, its variation has coefficient
`-2 tr omega K_(mu,nu) partial_mu A_nu`. Independence of the local
jets forces that tensor to vanish. Linear differentiated traces also
vanish because the connection is traceless.

At degree three the only remaining scalar structures are
`tr A_mu partial_nu A_rho` and `tr A_mu A_nu A_rho`.
Integration by parts makes the first coefficient antisymmetric in
its first and third positions. Its linear gauge variation then
forces antisymmetry in its first two positions, hence complete
antisymmetry in all three. The SU(2) trace of three connection
matrices is itself completely antisymmetric in the corresponding
color factors, so its effective coordinate tensor is also completely
antisymmetric. The quadratic part of the non-Abelian Ward identity
fixes its relative coefficient to `2/3`. Equivalently, substituting
`delta A=d omega+[A,omega]` gives exactly

\[
 \delta\operatorname{tr}\left(A\wedge dA+\frac23A\wedge A\wedge A\right)
           =d\operatorname{tr}(\omega\,dA).                  \tag{1}
\]

Changing the cubic coefficient leaves a nonzero term proportional to
`tr omega (dA wedge A-A wedge dA)` for freely variable connection
jets. Thus the possible degree-three integrated scalar is precisely

\[
 \sum_{\nu=0}^3 c_\nu\int dx^\nu\wedge
      \operatorname{tr}_{\mathbf2}
           \left(A\wedge dA+\frac23A\wedge A\wedge A\right),
                                                                  \tag{2}
\]

up to an integrated derivative. There are four possible coefficients
at this stage; none has been set to zero by an unproved coordinate
symmetry of the forest.

For completeness, the degree-four scalar classification can be checked
using the variational derivative of the summed local polynomial. Gauge
invariance makes that derivative a covariant adjoint vector of degree
three. A local gauge change removes the connection and the symmetrized
connection jets at a chosen point; its only remaining covariant
degree-three arguments are the full `D_nu F_(rho,sigma)`. This is a
pointwise statement about a covariant variational derivative, not about
an individual contour atom.

The quadratic kernel of a degree-four local functional is a homogeneous
degree-two symmetric matrix polynomial `K_(mu,nu)(p)` with
`p_mu K_(mu,nu)(p)=0`. Here `p` is real Fourier momentum and an
ordinary derivative has symbol `i p`; the integrated quadratic is
written with its two momenta opposite. Its curvature tensor can be reconstructed by
the exact formula

\[
 \begin{split}
 R_{\mu\alpha\nu\beta}=\frac16\big(&
   \partial_{p_\alpha}\partial_{p_\beta}K_{\mu\nu}
  -\partial_{p_\mu}\partial_{p_\beta}K_{\alpha\nu}\\
  &-\partial_{p_\alpha}\partial_{p_\nu}K_{\mu\beta}
  +\partial_{p_\mu}\partial_{p_\nu}K_{\alpha\beta}\big).
 \end{split}                                                    \tag{3}
\]

It is antisymmetric in each displayed pair and symmetric under
pair exchange. Euler's homogeneous identity and transversality give
`R_(mu,alpha,nu,beta) p_alpha p_beta=K_(mu,nu)` exactly: the four
terms before the factor `1/6` contribute `2K,K,K,2K`.
Thus `tr R F F/8` has exactly the original quadratic functional
`tr A K A/2`.

Subtract its full non-Abelian curvature expression. The variational
derivative of the difference is still a covariant linear combination
of `D F`, and its linearized part is zero. The only linear identities
among these jets are the antisymmetric Bianchi identities; their full
covariant versions are exact as well. The difference therefore has
zero variational derivative and is an integrated derivative, by the
exact identity obtained by varying along `tA` and integrating `t`
from zero to one. A completely antisymmetric four-index curvature
tensor has zero quadratic kernel and supplies the independent local
orientation-odd density. It is retained, including on backgrounds
where a local derivative need not have a globally single-valued
primitive. The complete local scalar tensor list is consequently the
vacuum, (2), and all twenty-one symmetric curvature pairs.

The complete fermion list through dimension four is the six mass and
forty covariant first-derivative terms in
[full_output_finite_cutoff_extraction.md](full_output_finite_cutoff_extraction.md).
The full Clifford transpose identity fixes their six and ten spinor
matrices. Two fermions with curvature have dimension five; four
fermions have dimension six. Source-free odd fermion degree is excluded
by the exact fermion parity. These statements classify tensor types;
all the corresponding higher terms still remain in the physical output.

## 3. An explicit smooth degree-one gauge transformation

Work on a unit three-torus and choose a coordinate ball of radius
`r_0=1/4`. For its radial coordinate define

\[
 b_0(r)=
 \begin{cases}
  \exp[-r^2/(r_0^2-r^2)],&0\le r<r_0,\\
  0,&r\ge r_0,
 \end{cases}
 \qquad
 f(r)=\pi\left(1-
     \frac{\int_0^r b_0(s)\,ds}{\int_0^{r_0}b_0(s)\,ds}\right)
       \quad(0\le r\le r_0).                                \tag{4}
\]

Set `f=0` outside the ball and, with `n` the outward radial unit
vector, set

\[
             h=\cos f\,I-i\,n\cdot\sigma\,\sin f.           \tag{5}
\]

Because `b_0` is smooth and even at zero with value one,
`pi-f(r)` is an odd smooth function vanishing linearly there.
Thus `sin(f(r))/r` and `cos(f(r))` are smooth functions of `r^2`,
and (5) extends smoothly at the center. At the boundary all derivatives of `f`
vanish. Thus (5), equal to identity outside the ball, is a smooth
periodic SU(2) transformation. The full Maurer--Cartan trace is

\[
 \int_{T^3}\operatorname{tr}_{\mathbf2}(h^{-1}dh)^3
   =-48\pi\int_0^{r_0} f'(r)\sin^2f(r)\,dr
   =-48\pi\int_\pi^0\sin^2u\,du
   =24\pi^2.                                                 \tag{6}
\]

Since `d(h^(-1)dh)=-(h^(-1)dh)^2`, its Chern--Simons integral is
therefore exactly `-8 pi^2`.

For any chosen direction `nu`, put this transformation on the other
three coordinates of a unit four-torus and make it independent of
`nu`. The integral in (2) is then `-8 pi^2` for that direction and
zero for the other three, with the orientation fixed by (6).

## 4. Bounded remainder for the large-volume test

Use the actual pure-gauge links on the coarse torus of period `N`:

\[
 U_{x,\mu}^{(N)}=h(x/N)^{-1}h((x+\hat\mu)/N).              \tag{7}
\]

All plaquettes and holonomies are exactly identity. The transformation
is periodic and preserves the antiperiodic temporal spin prescription.
The complete physical scalar output on (7) equals its value at identity
links for every finite `N`.

Here is an explicit sufficient remainder constant. Let
`P_h=1+||h||_(C^8)` on the unit torus, with full matrix operator
norms of all coordinate derivatives through order eight, and put

\[
 \rho_1=\min\{\rho,1\},\qquad b_1=\min\{b,1\},\qquad
 B_h=2^{64}P_h^{16},\qquad
 K_h=\frac{2^{128}(8!)^2K(g)B_h^8}{b_1^8\rho_1^8}.         \tag{8}
\]

All these are finite and independent of `N`. For
`N>=max(9,4B_h/rho_1)`, the principal Pauli link coordinates of
(7) lie inside radius `rho/4`. Their first four mesh derivatives,
at an integer displacement in a support `Y`, have divided derivative
bound `B_h(1+|Y|)^k` for order `k<=4`. To verify this, differentiate
`h(x+t r)^(-1)h(x+t(r+hat mu))`; the product rule bounds its order
`k` derivatives by `2^k P_h^2(1+|r|)^k`. The derivatives of the
matrix logarithm at norm distance at most one half from identity
are bounded by `(k-1)!2^k`. Through order eight the chain rule has
at most 4140 set partitions. Its logarithm factor is at most
`7!*2^8`, its product factors cost at most `2^8 P_h^16`, and the
complete Pauli conversion costs at most six. Their product is less
than `2^45 P_h^16`, bounded by the deliberately larger `B_h` in (8).

For an analytic atom, the auxiliary Cauchy radius
`rho_1/[16B_h(1+|Y|)]` bounds each required chain-rule coefficient.
This use of Cauchy's formula concerns the analytic field atom and its
finite formal mesh jet. It does not analytically continue the smooth
bump transformation `h` in the mesh parameter. The actual mesh
remainder is the real Taylor remainder, using only its stated
`C^8` derivatives.
The fourth-order mesh remainder therefore costs a constant times
`N^(-4)(1+|Y|)^4` times its original complete coefficient norm.
The support moment bound
`|Y|^k exp(-b|Y|)<=k! b^(-k)` sums it absolutely. Periodic
Riemann-sum errors for the first three local densities are bounded
by their fourth spatial derivatives, using the one-dimensional
periodic integration formula in each direction. The same chain rule
and the eighth support moment pay all these derivatives. Multiplying
by the `N^4` sites leaves the sufficient constant `K_h` in (8).
The powers of two there also cover the finite product, Pauli and
coordinate multiplicities; no volume-dependent derivative is an input.

The actual cover comparison supplies the remaining winding error.
Using its reserve in (2), the full scalar identity takes the form

\[
 0=-8\pi^2N c_\nu+R_N,\qquad
 |R_N|\le K_h+4K(g)N^4e^{-bN/8}.                           \tag{9}
\]

For the second term one may evaluate the full coefficient comparison
(1) of the cover-template theorem directly on the links (7), which
lie inside its radius. Summing the sites and subtracting the identity
value costs `4K(g)N^4 exp(-bN/4)`, bounded by the displayed term.
No derivative comparison is needed for this part. The lower degrees
have already been excluded in Section 2.
Degree four and all higher orders are part of the bounded remainder;
their vanishing is not assumed.

Dividing by `8 pi^2 N` and taking the exact limit gives

\[
                         c_0=c_1=c_2=c_3=0.                 \tag{10}
\]

This excludes the four **bulk** Chern--Simons channels. Positivity
fixed the real scalar logarithm, so a quantized imaginary phase
cannot cancel the finite gauge identity used in (9).

The cover theorem only bounds finite-volume differences of these jets
by its exponentially small tail; it does not make every finite-volume
moment zero. Those differences, the entire orientation-odd
dimension-four channel, and every topological or winding contribution
remain in the exact finite-cutoff normal form and remainder. The pure
gauge configurations in (7) are coefficient tests, not a restriction
of the integrated compact field space.
