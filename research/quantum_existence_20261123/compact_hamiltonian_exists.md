# A normalized supersymmetric compact-link Hamiltonian: exact existence and its limits

This is a separate, explicitly defined Hamiltonian lattice model. It is a
useful existence benchmark for the normalization problem. It is **not** a
construction of four-dimensional relativistic N=1 or N=4 Yang–Mills.
The supersymmetry below is the standard supersymmetry of a de Rham complex,
with a plaquette-dependent Witten deformation. Its established mathematical
sources are credited at the end.

## 1. Finite spatial lattice

Take a three-dimensional cubic periodic lattice, with each side at least
four sites. Let E be its set of positively oriented edges and P its set of
unoriented elementary plaquettes, one orientation chosen for each plaquette.
Write U_p for the ordered product of the four links around p, with inverse
links when the orientation is reversed. The configuration manifold and its
Riemannian metric are

$$
M=SU(2)^E,
\qquad \langle X,Y\rangle=-2\operatorname{Tr}(XY)
\quad (X,Y\in\mathfrak{su}(2)).
$$

Use normalized Haar measure on every group factor. The metric volume is a
constant multiple of this measure, so the adjoints and differential operators
are unchanged by this normalization. For a real parameter kappa >= 0, set

$$
W(U)=\frac\kappa2\sum_{p\in P}
 \left(1-\frac12\operatorname{Tr}U_p\right),
\qquad
Z=\int_M e^{-2W(U)}\,\mathrm dU.
$$

The SU(2) trace is real. Its two eigenvalues are complex conjugates of unit
modulus, and therefore

$$
0\le 1-\frac12\operatorname{Tr}U_p\le2,
\qquad
0\le2W\le2\kappa|P|,
\qquad
\boxed{e^{-2\kappa|P|}\le Z\le1.}
$$

In particular normalization never vanishes.

The Hilbert space consists of square-integrable complex differential forms on
M, graded by form degree. Let d denote exterior differentiation, d^* its
Haar adjoint, and exterior multiplication by the one-form dW be denoted
explicitly by dW wedge. On smooth forms define

$$
Q=e^{-W}d\,e^W=d+dW\wedge,
\qquad
Q^*=e^W d^*e^{-W}=d^*+\iota_{\nabla W},
$$

where contraction by the gradient is the adjoint of exterior multiplication.
Define the Hamiltonian and the two real supercharges by

$$
H=\frac12(QQ^*+Q^*Q),
\qquad
Q_1=\frac{Q+Q^*}{\sqrt2},
\qquad
Q_2=\frac{\mathrm i(Q-Q^*)}{\sqrt2}.
$$

On smooth forms, direct conjugation gives

$$
Q^2=e^{-W}d^2e^W=0,
\qquad (Q^*)^2=0,
\qquad
\{Q_r,Q_s\}=2\delta_{rs}H.
$$

These are operator identities after taking the natural closed extensions.
The Hodge–Dirac operator on a compact manifold is essentially self-adjoint;
adding the smooth bounded zero-order term from W preserves this property.
Its square has compact resolvent and a trace-class heat semigroup for every
positive time. This assertion is restricted to finite volume. An independent
closed-form construction is used in infinite volume below.

The normalized degree-zero wavefunction is explicit:

$$
\Psi_0=Z^{-1/2}e^{-W},
\qquad
Q\Psi_0=Z^{-1/2}e^{-W}d1=0,
\qquad Q^*\Psi_0=0,
\qquad H\Psi_0=0,
\qquad \|\Psi_0\|=1.
$$

The second equality follows from form degree: Q^* maps degree zero to the
zero space. Thus this is a nonzero normalized supersymmetric state, not a
ratio of vanishing Berezin integrals.

## 2. Gauge symmetry and locality

A site gauge transformation acts on an edge from x to y by

$$
U_{xy}\longmapsto g_xU_{xy}g_y^{-1}.
$$

Its action on forms is the geometric pullback. The product metric and Haar
measure are invariant under left and right multiplication. Plaquette products
change by conjugation, so W is invariant as well. Consequently Q, Q^*, H,
Q_1 and Q_2 commute with the unitary gauge action. The closed subspace of
gauge-invariant forms is a reducing subspace for the self-adjoint supercharges
and H. Their restrictions define the physical Hamiltonian and supercharges.
The state Psi_0 belongs to this subspace. This imposes the full Gauss law for
the link bosons and their tangent-form fermions.

The exterior derivative must include the group geometry. If X_a are the
orthonormal left-invariant derivatives in one SU(2) factor, then

$$
[X_a,X_b]=\epsilon_{abc}X_c,
\qquad
d=\sum_{\ell,a}\theta_\ell^a X_{\ell a}
 -\frac12\sum_{\ell,a,b,c}\epsilon_{abc}
       \theta_\ell^a\theta_\ell^b\iota_{\ell c}.
$$

Here theta is exterior multiplication by the corresponding Maurer–Cartan
one-form, and iota is contraction by its dual vector. The second term is
essential: omitting it fails to cancel the noncommuting derivatives in d^2.
These three indices are tangent Lie-algebra indices, not gluino spinor
components.

Every derivative of W at an edge involves only its four incident spatial
plaquettes. The Hodge Laplacian is a sum of one-edge operators; the additional
terms in H are the squared gradient of W and its Hessian acting on forms.
Their support is contained in pairs of plaquettes sharing an edge. Therefore
the Hamiltonian has finite-range interactions. This locality is exact.

## 3. All ground states and the zero supertrace

Multiplication by e^W intertwines Q with d, so the Q-cohomology is the de Rham
cohomology of SU(2)^E. The compact Hodge theorem identifies every cohomology
class with one H-harmonic form. Since SU(2) is a three-sphere,

$$
\sum_{r\ge0}\dim\ker(H|_{\Omega^r})\,t^r=(1+t^3)^{|E|},
\qquad
\boxed{\dim\ker H=2^{|E|}}.
$$

Every site gauge transformation is connected to the identity and acts
trivially on de Rham cohomology. It also commutes with H. Uniqueness of the
harmonic representative therefore makes every harmonic form gauge invariant.
The same count holds in the physical Hilbert space.

For at least one edge,

$$
\operatorname{Tr}_{\rm physical}((-1)^F e^{-tH})
 =\sum_r(-1)^r\dim\ker(H|_{\Omega^r})
 =(1-1)^{|E|}=0,
$$

where F is form degree. Positive-energy even and odd states cancel in the
supertrace. Nevertheless

$$
0<2^{|E|}\le\operatorname{Tr}_{\rm physical}(e^{-tH})<\infty,
\qquad t>0,
$$

and the normalized supersymmetric vector Psi_0 already exists. A vanishing
periodic supertrace alone does not prove the absence of supersymmetric states.
This observation does not construct such a Hilbert space for the repository's
twisted U(N) regulator; the present model is independently defined.

## 4. Infinite spatial volume at fixed lattice spacing

Let E now denote all positively oriented nearest-neighbor edges of Z^3. The
configuration space SU(2)^E is compact in the product topology. For a finite
set of edges, its conditional probability is proportional to

$$
\exp\left[-\kappa\sum_{p:\,p\cap\Lambda\ne\varnothing}
 \left(1-\frac12\operatorname{Tr}U_p\right)\right]
 \prod_{\ell\in\Lambda}\mathrm dU_\ell,
$$

with exterior links held fixed. The conditional density is smooth and
strictly positive. The interactions have finite range and are continuous.
Compactness gives weak limits of increasing periodic finite-volume measures;
the finite-range conditional identities pass to the limit on continuous
cylinder functions. The resulting probability measure mu satisfies the
Dobrushin–Lanford–Ruelle conditional equations. The limit can be taken
translation invariant and invariant under all site gauge transformations.
Existence here holds for every finite nonnegative kappa; uniqueness is proved
below only in an explicit small-coupling region.

Left-invariant frames identify square-integrable forms with

$$
\mathcal H_\mu
 =L^2(\mu)\mathbin{\widehat\otimes}
   \bigoplus_{r=0}^\infty
       \Lambda^r\big(\ell^2(E)\otimes\mathfrak{su}(2)^*_{\mathbb C}\big).
$$

The initial domain consists of finite sums of smooth cylinder coefficients
times forms involving finitely many edges. This domain is dense. Define d
there by the finite-dimensional exterior derivative; its result is again a
smooth cylinder form and d^2=0.

Although the infinite sum W need not exist, its gradient at any fixed edge
does exist: only four incident plaquettes contribute. Conditional integration
by parts gives the formal adjoint on cylinder forms,

$$
\delta_\mu\omega
 =d^*_{\rm Haar}\omega
   +\iota_{\nabla(2W)}\omega.
$$

Only the finitely many edges present as form indices can be contracted. Their
gradients depend on a finite neighborhood, are smooth and bounded, and hence
delta_mu maps cylinder forms to cylinder forms. For cylinder forms omega and
eta,

$$
\langle d\omega,\eta\rangle_\mu
 =\langle\omega,\delta_\mu\eta\rangle_\mu.
$$

This proves closability of d: if omega_n tends to zero and d omega_n tends to
v, its pairing with every cylinder eta is zero, hence v=0. Let the closure
again be denoted d. It remains nilpotent as a closed operator. Indeed, if
omega_n tends to omega and d omega_n tends to d omega, the sequence
d omega_n lies in the initial domain and its derivative is zero. The closed
graph therefore gives d omega in the domain of d and d(d omega)=0.

Use the actual Hilbert-space adjoint d^*. On the dense domain
Dom(d) intersect Dom(d^*), the quadratic form

$$
\mathfrak h(\omega,\omega)
 =\frac12\big(\|d\omega\|_\mu^2+\|d^*\omega\|_\mu^2\big)
$$

is closed and nonnegative. Its associated operator H is a nonnegative
self-adjoint Hamiltonian. The closed-Hilbert-complex construction gives
self-adjoint operators (d+d^*)/sqrt(2) and i(d-d^*)/sqrt(2), whose squares
are H and whose anticommutator vanishes. This uses the chosen closure of d;
it does not assert essential self-adjointness of an infinite formal sum.
The Hamiltonian is constructed directly from the limiting Gibbs measure;
strong-resolvent convergence of finite-volume Hamiltonians in a common
Hilbert space is not asserted.

The probability-normalized degree-zero vector 1 satisfies

$$
\|1\|_\mu=1,\qquad d1=0,\qquad d^*1=0,\qquad H1=0.
$$

Gauge transformations act unitarily, preserve the cylinder domain and commute
with d and its formal adjoint. They therefore commute with their closed
extensions and with H. Restriction to invariant forms gives the infinite
spatial-volume physical Hamiltonian and a normalized supersymmetric vacuum.
Every bounded local multiplication observable has a finite normalized vacuum
expectation. Local graded Ward identities follow by pairing with this vacuum
whenever the local observable preserves the displayed form domains.

Self-adjointness also supplies the real-time unitaries exp(-itH). For bounded
local operators A_j, their Heisenberg evolutions A_j(t)=exp(itH)A_j exp(-itH)
therefore have normalized vacuum correlations with the exact bound

$$
\left|\langle1,A_1(t_1)\cdots A_n(t_n)1\rangle_\mu\right|
\le\prod_{j=1}^n\|A_j\|.
$$

The Euclidean operators exp(-tH), t>=0, are contractions. Temporal reflection
positivity holds for bounded bosonic words: for a word F_j at ordered positive
times, form the vector v_j by placing its operators between the corresponding
Euclidean semigroups and applying them to the vacuum. Reflection reverses
the order and takes adjoints, so its reflected correlation is the Hilbert
inner product of the two such vectors. Writing S for these semigroup-defined
Euclidean vacuum correlations and vartheta for time reflection with adjoint
and order reversal, one has

$$
\sum_{i,j}\overline{c_i}c_j\,
   S(\vartheta F_i\,F_j)
 =\left\|\sum_j c_jv_j\right\|_\mu^2\ge0.
$$

This is temporal reflection positivity of this Hamiltonian model. Full relativistic
Osterwalder–Schrader axioms, Euclidean rotational symmetry and microcausality
are not asserted.

## 5. Explicit uniqueness and boundary control

Two edges are neighbors in this paragraph when they belong to one plaquette.
Each edge belongs to four plaquettes and has at most twelve distinct
neighbors. Changing one neighboring edge changes the logarithm of a
single-edge conditional density by a function of oscillation at most 4kappa
per shared plaquette.

If two probability densities differ by a logarithmic weight h with
oscillation at most A, their total variation distance is at most tanh(A/4).
To see the constant, shift h so its exponential takes values in [1,R],
where R=exp(A). Convexity reduces the extremum of the normalized total
variation to endpoint weights. Optimizing the endpoint probability gives
(sqrt(R)-1)/(sqrt(R)+1)=tanh(A/4).

Thus the single-edge influence coefficients have row sum at most

$$
\alpha=12\tanh\kappa.
$$

When alpha<1, the standard Dobrushin comparison iteration is a contraction.
There is one infinite-volume Gibbs measure. Explicitly,

$$
0\le\kappa<\frac12\log\frac{13}{11}
\quad\Longrightarrow\quad\alpha<1.
$$

If a bounded observable depends on a set S of edges whose plaquette-graph
distance from the changed boundary is at least R, summing all influence
paths gives the safe bound

$$
|\langle f\rangle_{\Lambda,\eta}
 -\langle f\rangle_{\Lambda,\xi}|
\le |S|\,\operatorname{osc}(f)\,
 \frac{\alpha^R}{1-\alpha}.
$$

One concrete parameter choice is

$$
\kappa=\frac1{16},\qquad
12\tanh\frac1{16}<\frac34,
\qquad
|\langle f\rangle_{\Lambda,\eta}
 -\langle f\rangle_{\Lambda,\xi}|
\le4|S|\operatorname{osc}(f)\left(\frac34\right)^R.
$$

The strict inequality uses tanh(x)<x for positive x. These estimates concern
the displayed normalized vacuum measure. They do not claim a relativistic
mass gap for the original Yang–Mills target.

## 6. A uniform scalar-sector spectral gap

The metric fixed in section 1 makes SU(2) a three-sphere of radius two, with
sectional curvature 1/4 and Ricci curvature 1/2. Let v assign a tangent vector
v_ell to every edge. For one plaquette, follow the product geodesic with these
velocities. A Lie algebra element of norm |v_ell| has matrix operator norm
|v_ell|/2. Differentiating the four-factor plaquette product twice and bounding
the two-by-two trace gives

$$
\left|\operatorname{Hess}
 \left(1-\frac12\operatorname{Tr}U_p\right)(v,v)\right|
\le\frac14\left(\sum_{\ell\in p}|v_\ell|\right)^2
\le\sum_{\ell\in p}|v_\ell|^2.
$$

Every edge occurs in four spatial plaquettes. Consequently the weighted
Ricci tensor for the density e^{-2W} obeys, uniformly in volume and fixed
boundary conditions,

$$
\operatorname{Ric}+\operatorname{Hess}(2W)
\ge\left(\frac12-4\kappa\right)\mathbf1.
$$

Here the fixed-boundary space is the product over interior edge variables;
no geometric boundary is introduced in an SU(2) factor. Integrating the
weighted Bochner identity for a smooth scalar f yields

$$
\|d^*d f\|_\mu^2
 =\|\operatorname{Hess}f\|_\mu^2
  +\int\big(\operatorname{Ric}+\operatorname{Hess}(2W)\big)
                (\nabla f,\nabla f)\,\mathrm d\mu
\ge\left(\frac12-4\kappa\right)\|df\|_\mu^2.
$$

Apply this to every positive scalar eigenfunction of d^*d on the compact
finite-volume manifold. Its eigenvalue is at least 1/2-4kappa. Expanding a
mean-zero scalar in the eigenbasis gives

$$
\operatorname{Var}_\mu(f)
\le\frac{1}{1/2-4\kappa}\int|df|^2\,\mathrm d\mu,
\qquad 0\le\kappa<\frac18.
$$

The inequality passes to a chosen infinite-volume limit for every smooth
cylinder scalar, since its two integrands depend on finitely many edges.
Closure extends it to the scalar form domain. Because H=d^*d/2 in degree
zero, its gap above the constant scalar vacuum is at least

$$
\boxed{\frac14-2\kappa}.
$$

At kappa=1/16 this is 1/8. This is a bound in the degree-zero sector (and its
gauge-invariant part), not a bound above all harmonic forms of the full
supersymmetric complex.

## 7. Why this does not finish the requested Yang–Mills construction

There is a concrete obstruction to immediate Gaussian matching. Write links near the identity as
U_ell=exp(theta_ell^a T_a), with T_a=-i sigma_a/2 and with the metric above.
For the homogeneous quadratic Taylor coefficient, let curl denote the usual
linear oriented plaquette difference. Direct expansion of the two-by-two
trace gives

$$
W_{[2]}=\frac\kappa{16}\|\operatorname{curl}\theta\|^2,
\qquad
\operatorname{Hess}W_{[2]}
 =\frac\kappa8\operatorname{curl}^*\operatorname{curl}.
$$

Now define the tangent-space Gaussian comparison model by replacing the
product group metric by its value at the identity and replacing W by its
homogeneous quadratic coefficient before forming the supercharges. For a
mode satisfying the linear lattice divergence equation, its exact oscillator
frequency is

$$
\omega(k)=\frac\kappa8\sum_{j=1}^3|e^{\mathrm ik_j}-1|^2
 =\frac\kappa2\sum_{j=1}^3\sin^2(k_j/2).
$$

Thus this Gaussian comparison has leading homogeneous momentum degree two,
whereas relativistic Yang–Mills requires a frequency of homogeneous degree
one. This does not assert the exact excitation dispersion of the full
compact quantum Hamiltonian: its Laplace–Beltrami geometry and ordering terms
are retained in the actual construction. It shows that the displayed
existence proof does not supply the needed relativistic matching argument.
The fermions here are tangent forms on the link configuration manifold; no
identification with a four-dimensional adjoint Weyl spinor has been
established. The extensive 2^{|E|} ground-state count is another concrete
distinction. No continuum scaling theorem removes these differences, and no
claim about all possible continuum phases is made.

Replacing W by a real multiple of a Chern–Simons functional would make its
gradient the magnetic field and change the linearized derivative count. It
does not provide the missing proof. Normalize the Chern–Simons functional so
it changes by an integer n under a large gauge transformation. Then

$$
\exp[-c\,\operatorname{CS}(A^g)]
 =e^{-cn}\exp[-c\,\operatorname{CS}(A)],
\qquad c\in\mathbb R.
$$

A physical gauge character has modulus one. For every integer n the factor
e^{-cn} has modulus one only when c=0. Furthermore the quadratic
Chern–Simons Hessian is curl and has opposite signs on its two helicities.
For a nonzero spatial momentum, an illustrative real two-mode restriction is

$$
W_{[2]}=\frac{c|k|}{2}(x_+^2-x_-^2),
\qquad
\int_{\mathbb R^2}e^{-2W_{[2]}}\,\mathrm dx_+\mathrm dx_-=\infty
\quad(c\ne0).
$$

These are the large-gauge and normalization failures of the familiar formal
Chern–Simons Yang–Mills wavefunction, explicitly analyzed by Witten in 2003.
A global smooth gauge-invariant real function on all compact link
configurations cannot itself be a single-valued Chern–Simons functional
with the stated large-gauge shifts. A locally matching lattice expression
would still require a new global construction and a continuum proof.

## Attribution and primary sources

- E. Witten, *Supersymmetry and Morse theory*, Journal of Differential Geometry
  17 (1982), 661–692. The deformed de Rham supersymmetry is established work:
  <https://people.maths.ox.ac.uk/beem/papers/morse_theory_witten.pdf>.
- J. Brüning and M. Lesch, *Hilbert complexes*, Journal of Functional Analysis
  108 (1992), 88–132: <https://doi.org/10.1016/0022-1236(92)90147-B>.
- S. Albeverio, A. Daletskii and Y. Kondratiev, *Stochastic analysis on product
  manifolds: Dirichlet operators on differential forms*, Journal of Functional
  Analysis (2000): <https://www.sciencedirect.com/science/article/pii/S0022123600936292>.
  Infinite-product Gibbs-weighted de Rham complexes are established work.
- R. L. Dobrushin, *The description of a random field by means of conditional
  probabilities and conditions of its regularity*, Theory of Probability and
  its Applications 13 (1968), 197–224:
  <https://doi.org/10.1137/1113026>.
- E. Witten, *A Note On The Chern-Simons And Kodama Wavefunctions* (2003),
  especially equations (1)–(4), the footnote on page 1, and the supersymmetric
  extension on pages 7–8: <https://arxiv.org/abs/gr-qc/0306083>.

The benchmark assembles these established constructions for the stated
plaquette model, with explicit normalization, boundary-influence and
scalar-gap constants. It is not a priority claim for supersymmetric quantum
mechanics, Gibbs existence, or infinite-dimensional de Rham theory.
