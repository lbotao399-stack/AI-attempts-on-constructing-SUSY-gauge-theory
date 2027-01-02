# Operators and energy bounds for the full group

## Identifying the space of the mixed operators

For the two closed spaces of [the thin interval
calculation](margins.md) write $\mathcal H_{\rm ss}$
for the simple-product space and $\mathcal H_{\mathfrak z}$
for the central space in the parallel frame. An empty factor
gives the one-dimensional vacuum. First consider strictly
time-ordered points within one family. Its vacuum density
is the insertion of the forms $\Phi_{V_i}$ of (3) there
with the gap multipliers
$$
       e^{-(x_{i+1,4}-x_{i4})H-i(\mathbf x_{i+1}-\mathbf x_i)
                                            \cdot\mathbf P}
$$
and vacuum at both ends. For positive point vectors put
the initial multiplier from zero on the left and keep
the vacuum only on the right. Indeed this follows by
successive [slab compositions](slabs.md), using a
strictly positive margin on each side of every point.
The densities are real analytic there: split each
gap into two end heats and a middle part, using (3)
on the ends and the cone on the middle to vary
the arguments in operator norm. A vacuum end permits
arbitrary heat. For distinct Euclidean points choose
a proper rotation separating all their times. This
proves smooth vacuum densities on each such
neighbourhood by [the covariant law](covariance.md).
The rotation preserves each of these pure families:
on the reference there is no mixed field in a
one-position action on a pure summand by [the
product calculation](inversion.md). On overlaps
the densities agree by equality of the distributions
with the prescribed permutation signs.

In particular the positive point vectors at all
distinct points exist by simultaneous norm
mollification, using the reflected densities with
the two sets in opposite open halves. They depend
continuously on the points. Finite sums of
time-ordered positive point vectors are dense in
each separate space by approximating separated
smooth products by point sums and perturbing
the times by arbitrarily small amounts.

For the full open frame space there is an isometry
onto the graded Hilbert tensor product
$$
                   \mathcal H_{\rm ss}\ \widehat\otimes\
                                      \mathcal H_{\mathfrak z}.     \tag{1}
$$
To prove it, work first with separated products.
Write a single mixed label at its physical reference
in the finite product coordinates of [the factor
calculation](factors.md). The entries are simple
fields applied to a profile times a central Wick
monomial, plus pure central terms and numbers.
Move any remaining derivatives by the product rule
and integration by parts. This operation is on a
separated position only. Equivalently a derivative
of the product is the sum of the two constituent
derivatives. The derivative spaces used here are
the actual finite ones in [the quotient](physical_jets.md).
At each such position use the tensor product of the
two corresponding single insertions at that same
point in their **different** spaces. In moving all
central letters last include every odd crossing.
For a separated positive word the resulting tensor
vectors are continuous functions on its support by
the preceding construction. Integrate them against
the actual joint test.

The squared norm and all pairings agree with
those in the original space by the separated
product formula of the factor calculation, applied
to the entire reflected list. In particular the
central law is the same for every surviving
simple return. A nonzero pairing has equal
parities in the two copies of each family, so
the additional sign $(-1)^{|B|(|A|+|A'|)}$ for the
ordering of $(\vartheta(AB))A'B'$ is one after
ordering each half in simple, central order.
There is no factorization assumption **between**
permuted simple copies. By [local density](density.md)
this isometry extends to the entire frame space.
Its range is dense since any two finite pure point
vectors can be put at distinct times in their union
by arbitrarily small perturbations and realized by
separated pure tests. This proves (1).

Translations intertwine by moving the joint tests.
The time generator is the sum of the two energies.
Parity and the simultaneous finite component action
intertwine as well. Thus the physical space uses the
invariants of that simultaneous action on (1),
including tensors pairing two nonsinglet constituents.

## Sharp insertion of a mixed field

In (1) put $\Gamma_{\rm ss}$ for simple fermion parity.
For a product label $A B$ in simple, central order
use the form
$$
             (\Phi_A\Gamma_{\rm ss}^{\,|B|})\otimes\Phi_B .
$$
The right parity implements the crossing of $B$
past the incoming simple vector. A general label
$V$ uses the finite linear combination above.
For some finite $N$ at every prescribed top one
has
$$
 \|e^{-uH}\Phi_V e^{-vH}\|
        \le C|V|\min(1,u,v)^{-N},\qquad u,v>0.                    \tag{2}
$$
One can take the sum of the exponents of (3) of
the margin proof at that top. Indeed every term
uses one factor in each space through that top
and the two end heats factor. Derivatives already
belong to the indicated finite spaces. Between
separated compact vectors the gap integral of
this form agrees with the original single slab
insertion by the very same product identity,
now with that additional point. Both gap
operators are bounded by the slab proof and
(2), so agreement holds on the whole space.
A null singleton gives zero in this operator
test. The omitted incidences of that singleton
on coincident Euclidean products must still use
[the reduction](reduction.md).

## Real time and the smooth domain

Write $R=1+H$ and choose an integer $p>N$.
On both sides of (2) use
$$
 R^{-p}=\frac1{\Gamma(p)}\int_0^\infty
                           u^{p-1}e^{-u}e^{-uH}\,du .
$$
The majorant $(uv)^{p-1}e^{-u-v}\min(1,u,v)^{-N}$
is integrable. Thus $\Phi_V$ extends continuously
as a form on $D(R^p)\times D(R^p)$, by agreement
first on positive heat ranges. Its form adjoint
is $\Phi_{\vartheta V}$ with the reflected label.
For a Schwartz test $h$ let
$$
 \phi_V(h)=\int h(t,y)e^{i(tH-y\cdot\mathbf P)}
                   \Phi_V e^{-i(tH-y\cdot\mathbf P)}\,dt\,d^3y .
$$
Use this first as a form. On the smooth vectors
$\mathcal D_\infty$ of [the cone proof](full_cone.md)
it gives a vector with
$$
 \|R^k\phi_V(h)v\|\le
      C_k |V|\left(\sum_{\substack{0\le l\le k+p\\
                               \mathrm{time\ derivatives}}}
                    \|\partial_t^l h\|_1\right)
                    \|R^{k+2p}v\| .                              \tag{3}
$$
In fact integration by parts gives
$[H,\phi_V(h)]=i\phi_V(\partial_t h)$. Move $k+p$
left powers of $R$ through the form, testing on
$R^{-p}v'$ on the left. The binomial expansion
and the form bound give (3) times $\|v'\|$.
At $k=0$ use Riesz representation, then bounded
spectral cuts on the left at every higher order
and exhaustion. This proves the stated domains.
Each field preserves $\mathcal D_\infty$ and is
closable by the adjoint inclusion on that domain.
Products are continuous in tensor tests by iteration
and in joint Schwartz tests by absolute Fourier
summation on translated boxes, with arbitrarily
many additional powers of decay. The bounds apply
to the finite group projection since it commutes
with $H$. In the physical algebra use invariant
fields and invariant products with the open
indices contracted in the full operator product.
These estimates include electric curvature slots.
No unbounded generator of translations of a link
variable is inferred from compactness of a
holonomy or used as an additional local field.
