# Continuation and spacelike exchange

## Ordered points and boundary values

For labels through any fixed top take the finite
single-position quotient, using covariant coordinates
of [the rotation law](covariance.md) and adjoining
the unit. Use $U(z)=\exp(i(z^0 H-\mathbf z\cdot\mathbf P))$
for a complex displacement with forward timelike
imaginary part. For $z_{i+1}-z_i$ in that tube set
$$
 W(V,z)=\langle\Omega,\Phi_{V_1} U(z_2-z_1)\Phi_{V_2}
                 \cdots U(z_n-z_{n-1})\Phi_{V_n}\Omega\rangle .    \tag{1}
$$
For vectors omit the left vacuum and put $U(z_1)$
at the beginning, with $\Im z_1$ also future
timelike. The heat split of [the operator proof](operators.md)
gives holomorphy, and $z^0=i x_4,\mathbf z=\mathbf x$
gives the ordered Euclidean densities by (2) there.
Its rotation argument gives real analytic densities
on all pairwise distinct Euclidean configurations
for mixed labels too. Strictly time-ordered positive
point vectors are dense by [the local approximation](density.md)
and approximation of separated products by point
sums. They are cores for each $H^k$ by heat
invariance and approximation before a fixed heat
operation.

Here are details of the boundary identification.
Fourier transformation in **increments** puts each
increment on the joint spectrum with the convention
in (1). Indeed integration of a Schwartz test in
one increment gives a multiplier from the dual of
$D((1+H)^p)$ to that space with norm at most the
supremum of $(1+E)^{2p}$ times the Fourier modulus
on the cone. Each intervening form maps the positive
space to its dual by (2) of [the operator proof](operators.md).
A vacuum end can be used directly. This gives the
distribution on tensor tests in increments, hence
on joint Schwartz tests by the absolutely summable
Fourier expansion on translated boxes. The overall
translation variable in a vacuum test integrates
out. Forward exponential damping tends to one in
the stated multiplier estimate after multiplication
by a fixed Schwartz transform, by cutting the
tail first. The same proof holds with any fixed
additional energy weights on the vector output.

To compare with position products, truncate all
energies temporarily to $\le L$. The multipliers
then give the bounded-operator formula on both
kinds of test. Remove the truncations by the
preceding estimate on increments and by (3) of
the operator proof on individual position tests.
For the latter the projections commute with all
powers and translations, so the bounds persist.
Convergence in every fixed graph norm on smooth
vectors follows by using one higher power for a
tail. This identifies the tempered boundaries of
(1) with the actual real-time products. Conversely
the boundary determines the interior: multiply on
compact spectral tests by the forward exponentials,
then exhaust the cone using the strict margins.
In particular a vanishing boundary pairing implies
zero at every interior point.

It follows that the span of compact real-time
polynomials on $\Omega$ is dense. An orthogonal
vector annihilates every vector boundary, thus
all ordered Euclidean point vectors. This span
is also a core for each $H^k$. If a vector is
orthogonal to its image by $(1+H)^k$, take real
time translates in that same span. Fourier
uniqueness gives vanishing of the corresponding
spectral pairings weighted by $(1+E)^k$. Divide
out the weight on bounded intervals and exhaust.
Use density again. Averaging the entire span
over the components gives the same assertions
on the invariant space.

## Covariance of the distributions

Continue the finite intrinsic matrices on labels
to spatial rotations and imaginary time-space angles,
using the Lie algebra of [the spin action](inversion.md)
and path integration on the simply connected group.
Denote these label matrices by $D(g)$. The antilinear
$\vartheta$ commutes with this real Lorentz form,
since it conjugates the real time-space rotations
to their inverse. The simultaneous infinitesimal
covariance identity of (1) holds at ordered
Euclidean points by differentiating there with
$x_4=-i z^0$. Holomorphic uniqueness on that
totally real open set gives it throughout the
tube. The connected real group preserves that
tube. Thus (1) and its tempered boundary are
covariant.

By the adjoint identity and this invariance,
moving the position tests and labels in real-time
polynomials on the vacuum gives an isometry, with
inverse from the opposite motion. It is strongly
continuous on that dense span by (3) of the operator
proof. It is the representation of [the boost
calculation](boosts.md). Indeed the transformed
vector boundaries determine the transformed
holomorphic vectors by the first section. For
a boost their values at ordered Euclidean points
are holomorphic in rapidity in a strip containing
the real line, since small imaginary rapidity
preserves the strict imaginary increments and a
subsequent real boost preserves the cone. At small
imaginary rapidity $it$ the value is the rotated
Euclidean vector. By mollification inside a common
cone and closedness of $e^{-tK_b}$, equation (3)
of the boost calculation gives exactly that action.
Uniqueness in the strip proves agreement on real
boosts. Spatial rotations agree directly. Thus
by the energy bound, the cores and invariance of
the energy domains,
$$
 U(g)\phi_V(h)U(g)^{-1}
                 =\phi_{D(g)V}(h\circ g^{-1})
                 \quad\text{on }\mathcal D_\infty .                \tag{2}
$$

## A single exchanged gap

We give the [local continuation proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/locality.md).
Let $W'$ denote (1) with neighbouring labels and
points $i,i+1$ interchanged and multiplied by
$(-1)^{|V_i||V_{i+1}|}$. Write $\zeta_j=z_{j+1}-z_j$.
Consider the connected set with $\zeta_i$ real
spacelike and all other increments having future
timelike imaginary parts. Spacelike vectors form
a connected set in four dimensions. In a fixed
real frame at any of its points take
$\zeta_i=(0,\mathbf s)$, $\mathbf s\ne0$.
A boost of imaginary rapidity $i\alpha$ in the
chosen direction takes its time to
$i|\mathbf s|\sin\alpha$. At a fixed sufficiently
small $\alpha>0$ the simultaneously transformed
expression in that frame is a holomorphic function
on a ball about the point. All the other increments
retain their strict margins. For $W'$ take
$\alpha<0$. Its neighbouring increments differ
by the added real spacelike gap at zero angle
and have the same strict margins there.

These functions extend their respective tube
values. For nearby points of the original tube
the derivative along the angular path of the
imaginary time of the distinguished gap is close
to $|\mathbf s|$, and the imaginary spatial
derivative is small. Decrease ball and angle so
that the velocity of the imaginary part lies
strictly in the forward cone. Thus the path
starting in the tube stays there. Integrate the
complexified infinitesimal identity along it.
The reverse path works on the reversed tube.
Different local choices agree near a common
point of the set by agreement on an open piece
of the same tube.

Take Euclidean points with ordered times except
for this pair at equal time with different space
positions. On a neighbourhood in the Euclidean
real form a small rotation realizes each order.
Both continued functions give the same analytic
density by the original graded symmetry at
distinct points, including the exchange sign.
Thus their germs agree and propagate along the
connected set. In particular take exterior ordered
Euclidean times strictly negative before the pair
and positive after it, and real spacetime points
for the pair with spacelike difference. The
boundary statement with these fixed external
heats gives equality of the two matrix elements
between the ordered positive vectors. It follows
that
$$
         [\phi_V(f),\phi_W(h)\}=0
$$
on spacelike separated supports. Here the bracket
is the product minus its reversal times the odd
exchange sign. Use a finite cover on compact
tests, then compact cutoffs for Schwartz tests.
The energy estimates twice and the graph cores
give equality on $\mathcal D_\infty$.

## Differentiated insertions

A separated Euclidean field derivative continues
to $\partial_j$ or $i\partial_t$ by $z^0=i x_4$.
An identity of separated insertions holds in
a gap and therefore as a form on the dense heat
ranges, then as a distribution by (3) of the
operator proof. In particular the local current
and stress conservation equations hold there.
For the intermediate enclosing row $Q_\alpha$,
let $q_\alpha V$ denote its one-position action.
Then on the same domain
$$
 [Q_\alpha,\phi_V(h)\}=\phi_{q_\alpha V}(h),\qquad
 [\bar Q_{\dot\alpha},\phi_V(h)\}=\phi_{\bar q_{\dot\alpha}V}(h).
                                                                    \tag{3}
$$
In the slab commutator use the one-position part of
[the action](plateaux.md). Its numerical component
on centred inputs vanishes by [the exterior
identity](surface.md). Commute the charges past
the strictly positive external heats and spatial
translations. Take point densities between smooth
vectors retaining these heats. They can then be
removed in energy graph norms by (2) of the
[closed-row calculation](full_cone.md) and the
form bound. Translate in real time and smear.
The energy estimates identify the actions of the
closures in this calculation. The two equalities
also hold with the common physical factor on
the rows and the corresponding variations.
This is a statement on local operators. The
coincident Euclidean source products keep all
their assigned terms.
