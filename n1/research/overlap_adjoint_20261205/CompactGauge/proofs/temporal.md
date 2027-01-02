# Time smearing before reconstruction

## The finite norm including auxiliary histories

Fix an even box of $V$ sites, physical mesh $a$,
$d=\dim G$ and $n=4dV$. Use all four negative
spin returns and periodic links. A test prescription
includes its real sampling kernels, order of all
odd variables, lifts, numerical counterterms and
positions. For each permitted translation of the
time arguments, pull the **entire** prescription
back to the bare link and spin variables. Average
over its joint conditional gauge data, substitute
the auxiliary columns and perform every noise
integral including its cross terms. Expand on the
ordered bare coordinates,

$$
              \sum_{\substack{I\\\mathrm{spin\ sublists}}}
                                L_I(U)\lambda_I .
$$

This is a finite expansion. Bounded link functions
remain bounded and Borel. At fixed lattice every
spin projection, measured path, smooth stencil,
normalization coefficient and numerical diagonal
lift in [the physical class](normalized.md) is
bounded. For a force measurement use the combined
identity in [the separated test](separated.md)
before regarding it as a word. There is no claim
that a log derivative at a zero of a collar is a
bounded multiplier.

For $0<\mu\le1$ an admissible cost is

$$
 \max_{\rm shifts}
 \sum_{\substack{I\\\mathrm{spin\ sublists}}}
              \mu^{-|I|/2}\sup_U |L_I(U)|.
$$

The maximum ranges over time translations modulo
twice the full time period for every designated
argument, with any common translations tied as
prescribed. One can use the row projective cost
of [the bare norm](block.md) on each pulled
polynomial as well. The coordinate version bounds
it by decomposing into basis words. Within the
scope of a joint prescription take the product
cost by expanding the whole product, never by
multiplying expectations on shared variables.
For a finite list of words and its two-sided
pairings include these product costs individually.
All are finite at fixed data and box. The infimum
over sums of bare decompositions is a norm modulo
the zero polynomial by the coordinate bound on
each exterior coefficient. The same convention
on several indexed translates uses the supremum
over those translates. Null prescriptions are
identified on the specified family of readings.

On real $0\le m\le1$ a multiplier converting
this cost to an expectation bound is

$$
 \begin{cases}
     1,&\mu\le m\le1,\\
     2^{n/2}/z_*,&0\le m<\mu.
 \end{cases}
$$

Here $z_*$ is the explicit [link-ball bound](regulator.md)
including every coupling, side and component count.
Indeed use the conditional row Pfaffian at positive
mass. For the second estimate every complementary
minor has modulus at most one by $\|D_m\|\le1$,
so its full coefficient norm is at most $2^{n/2}$.
Also $Z_m\ge Z_0\ge z_* Z_1$ since
$D_m^*D_m=P+m^2(1-P)$ with $P=D^*D$.
Use the same proof with the minimum mass on the
blocks, or the second estimate if some are zero.
On the small real signed neighborhood of
[the tuning test](tuning.md) replace the second
multiplier by $2^{1+n/2}/z_*$ after further
restricting to $Z_m\ge Z_0/2$ at the given
couplings. This follows by continuity there.
For $d=0$ use one. These costs declare the possible
volume dependence even for nonaligned translates.
For the aligned compact physical tests at the
actual zero the stronger normalized estimates
of [the integrated theorem](normalized.md) apply.

## Time shifts and the adjoint

For $q$ freely smeared time arguments with weights
$h$ on sites use
$a^q\sum_{\substack{\boldsymbol j\\\mathrm{time\ tuples}}}
|h(\boldsymbol j)|$ as smearing norm, or the
counting one-norm when the measure is already
included in $h$. One may also use an absolutely
summable test on the whole cover with the same
norm. Triangle inequality gives the expectation
bound of the first section times this norm and
the prescription cost. For the form of two
smeared lists use the product of the two smearing
norms times the maximum pair cost and the same
expectation multiplier. This proves joint
continuity at fixed lattice without a Hilbert
space reconstruction.

Translate the link arguments, path origins,
templates and profile centers together with their
specified time labels. A translated history is the
pullback with the translated grid origin. It need
not equal a new measurement with the old lower
corner. Keep relative displacements and the
original joint-draw rule at a coincidence.
Translation of a fixed set of time labels is a
bijection of the translation list and preserves
the norm. On the cover each return supplies the
spin sign of precisely those winding rows. At a
whole time return the sign on a homogeneous
word is its parity sign. Links acquire no such
sign. Continuous time tests sampled at the sites
are bounded by the counting norm with the stated
measure, in particular by their supremum times
the volume of the sampled time support enlarged
by one mesh at each end.

Conjugate the reflected multipliers and reverse
the **ordered** factors, using $S r$ of
[the involution](block.md) on spin. In the chosen
frame this is a signed permutation. The site
reflection on the cover includes the chosen
returns. Thus $\Theta^2=1$ and
$\Theta\tau_j=\tau_{-j}\Theta$ for a full time
shift $\tau_j$. The centered adjoint is obtained
by conjugating with the complete contact map.
Each skew pair is negated before reversing, so
the centered product and involution have exactly
the pulled norms. At the two physical cuts the
actual pairings are Hermitian by change of
variables in the finite integral. The joint
reflection of the auxiliary history uses its
common signed instructions. For measured grids
it uses the reflected paths and the same shared
birth on each repeated use. These are the
prescriptions in [the reflected estimate](reflection.md),
which bounds the negative part uniformly on each
tested finite family after physical normalization.
Smearing a family with uniform degree, margin,
geometry and profile bounds multiplies that
estimate by the squared one-norm when the combined
lists meet the same grid hypotheses. Arbitrary
individual translates still have the finite norm
bounds above.

## Which temporal closure is used

Gauge Haar integration includes the whole holonomy.
For example solve for the last time link of each
spatial chain from its ordered product and the
previous links. Conditional on those links this
is Haar translation. Neither the holonomy nor its
component has been set to the identity. Moving a
spin seam conjugates the spin rows by site signs
and has determinant one on the $4d$ coordinates.
At a fermionic trace cut the minus return is the
ordinary trace prescription. On one exterior mode
the trace of the diagonal operator with entries
$1,z$ is $1+z$, while its parity trace is $1-z$.
Equivalently with return sign $\sigma$ the closing
determinant is $1-\sigma z$. Exterior products
give $\det(1-\sigma Z)$ for one-body matrix $Z$
by expansion in principal minors. For a general
operator check each occupation matrix unit in
the trace. Off-diagonal units have zero closing
trace and each occupied slot on a diagonal unit
acquires the factor $-\sigma$. The plus return
therefore inserts parity. This describes the sign
of the boundary condition. It uses no interacting
Hamiltonian at finite regulator. We never divide
by a periodic supertrace.
