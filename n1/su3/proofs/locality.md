# Local operators and exchange through one spacelike gap

OpenAI Codex, 2027-01-01. D09. Compare
[operators §§5–7](../../research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
Use [energy](energy.md), [density](density.md) and
[jointspace](jointspace.md). We give a local continuation
argument at the exchanged gap, requiring no global choice
of an extended tube.

## 1. Vacuum distributions

On the finite single-field quotient of each top, use the
rotation matrices $D$ of inversion and covariant, and write
$\theta$ for the antilinear reflection on labels. Center
the representatives, adjoining the scalar separately.
For ordered points $x_{14}<\cdots<x_{n4}$ insert the forms
$\Phi_{V_i}$ from energy at the origins of the successive
slabs, with
\[
           e^{-(x_{i+1,4}-x_{i4})H
                      -i(\mathbf x_{i+1}-\mathbf x_i)\cdot\mathbf P}
\]
between them, vacuum at both ends. This is the density of
the Euclidean product by energy §3 and successive uses of
jointspace (2). The analogous vector for strictly positive
times uses the additional initial
$e^{-x_{14}H-i\mathbf x_1\cdot\mathbf P}$ and vacuum on
the right only. Both are real analytic there. Indeed split
each gap to reserve positive heat next to both fields for
energy (4), using arbitrary heat on a vacuum end. The
middle part allows small complex variations in multiplier
norm by $H\ge|\mathbf P|$. For any pairwise different
Euclidean points a common proper rotation separates all
times. On a product neighborhood use this rotation and
the graded ordering. The resulting real analytic densities
agree on overlaps by equality of the Euclidean distributions
in covariant (4), since no diagonal substitution joins
the fields. The point vectors exist for all distinct positive
points by norm mollification, using these continuous
densities with the reflected points. They depend continuously
on their points. Density §3 and approximation of separated
tests by point sums now show that strictly time-ordered
point vectors together with the vacuum are dense. They
are cores for every $H^k$ since a positive heat translate
preserves their span and arbitrary inputs can be
approximated before applying heat.

Write $U(z)=e^{i(z^0H-\mathbf z\cdot\mathbf P)}$. For
$\operatorname{Im}(z_{i+1}-z_i)$ in the open forward cone,
the vacuum expression
\[
  W(V,z)=\langle\Omega,\Phi_{V_1}U(z_2-z_1)\Phi_{V_2}
                        \cdots U(z_n-z_{n-1})\Phi_{V_n}\Omega\rangle
                                                                    \tag{1}
\]
is holomorphic by the same split. For vectors put also
$U(z_1)$ at the beginning with $\operatorname{Im}z_1$
in that cone. Their Euclidean points use $z^0=i x_4$.
The boundary values are precisely the real-time
distributions of energy §4. Here is a verification of
existence and uniqueness adequate also for the vectors.
In real increment variables Fourier transformation
puts the gap variables on the joint forward spectra
with the convention $U(t,y)$. To verify this first
integrate a Schwartz function of one increment against
the translation group in a product of forms. Its spectral
multiplier maps every negative energy space into every
positive one, with norm at most the corresponding
weighted Fourier supremum by the cone. Here the spaces
are those of $R=1+H$ and their duals. Each field costs
a map $D(R^p)\to D(R^p)^*$ by energy §4, choosing $p$
common to the list. Independent gap tests therefore
give absolutely bounded products between the appropriate
spaces, including the initial gap for vectors. The last
field can act directly on the vacuum into the negative
space. An overall translation variable in a vacuum
expression integrates out.

The same bounds hold with extra forward exponentials,
which tend strongly to one between these smoothed
factors, even in weighted operator norm on a fixed
Schwartz multiplier by spectral truncation. Tensor tests
in increments extend to joint Schwartz tests by absolutely
summable Fourier expansion on translated unit boxes with
rapidly decreasing bounds. Equivalently truncate every
joint spectrum at $H\le L$. All integrals then have the
literal bounded-operator formulas. On removing the
truncations the increment estimates apply, and on
separate position tests energy (5) holds with unchanged
bounds for the truncated forms since the projections
commute with every power and translation. Those
truncations converge on smooth vectors in each fixed
graph norm, by the same estimate at one higher order
and strong convergence of the input. Thus the two
definitions agree. This proves temperedness and the
spectral support assertion. It also proves uniqueness
of the holomorphic values from the boundary: on each
increment spectrum multiply by its forward exponential.
One may first do so on compact spectral tests and then
exhaust the cone, the strictly positive imaginary
margins paying all powers. A zero boundary distribution
therefore has zero interior values.

It follows that the local polynomial algebra of compact
real-time tests acting on $\Omega$ is dense. Orthogonality
annihilates the vector boundaries, hence the vector values
at all ordered positive Euclidean points in §1. It is
also a core for every $H^k$. Indeed it is invariant under
real-time shifts and contained in $\mathcal D_\infty$.
Orthogonality to its image by $(1+H)^k$ implies vanishing
of the Fourier transforms of the spectral measures
weighted by $(1+E)^k$ against that set. Divide out the
weight on bounded intervals and use density.

## 2. Covariance

The finite generators $\Sigma_{ij},-i\Sigma_{4j}$ on
the quotient give the Lorentz Lie algebra by complexifying
the relations of covariant §2. Integrate on the simply
connected cover, writing $D(g)$ also for these matrices.
Equivalently continue local matrix exponentials and
multiply along paths as in lorentz §2. Antilinearity and
$\theta\Sigma_{4j}\theta^{-1}=-\Sigma_{4j}$ give
$\theta D(g)=D(g)\theta$ on this real form.
Equation (1) obeys the simultaneous infinitesimal
covariance laws on the tube: they hold at the ordered
Euclidean points by differentiating the real rotation
law of §1 with $x_4=-i z^0$, hence throughout by
holomorphic uniqueness on the totally real open set.
The real group preserves the tube and is connected.
Thus (1) and its boundary are covariant.

This gives an isometry $U'(g)$ on the dense local
algebra applied to the vacuum by moving every test by
$g$ and every label by $D(g)$. For scalar products use
the adjoint identity of energy §4 with the commuting
antilinear involution. Inverses and the group law are
immediate on this span and strong continuity follows by
(5) there. It agrees with the representation of jointspace.
Indeed on ordered Euclidean point vectors its action is
the corresponding transformation of the complex vector
expression by uniqueness from the boundary in §1.
For boosts the latter is holomorphic in rapidity on a
strip about the real line: a small imaginary rapidity
keeps every imaginary increment future timelike and a
subsequent real boost preserves this. At imaginary
rapidity $it$ with $t$ small the result is the rotated
Euclidean point vector. The closed exponential in
lorentz (3) has this same action by mollification in
a common cone and continuity at separated points.
Analytic continuation on the strip for these vectors
therefore identifies the real boosts, and the spatial
rotations already agree. By the energy-domain invariance
in lorentz §3, the core statement of §1 and energy (5),
\[
              U(g)\phi_V(h)U(g)^{-1}=\phi_{D(g)V}(h\circ g^{-1})
                         \quad\text{on }\mathcal D_\infty.         \tag{2}
\]

## 3. The exchange

Let $W'$ be (1) with neighbors $i,i+1$ interchanged,
including their point arguments, multiplied by
$(-1)^{|V_i||V_{i+1}|}$. Write $\zeta_j=z_{j+1}-z_j$.
Consider the connected set on which $\zeta_i$ is real
spacelike, all the other increments having imaginary parts
strictly future timelike. Connectedness follows in
increment coordinates since the spacelike region is
connected in four dimensions. We show equality of the
two analytic germs along this set.

At any such point use a fixed real frame with
$\zeta_i=(0,\mathbf s)$, $\mathbf s\ne0$. Use a complex
boost $g_\theta$ of small imaginary rapidity oriented so
that the time component becomes $i|\mathbf s|\sin\theta$.
For fixed sufficiently small positive $\theta$, the
formula $W(D(g_\theta)V,g_\theta z)$ in that frame
defines a holomorphic germ on a ball about the point.
Every other increment stays in its tube. For $W'$ take
negative $\theta$. Its neighboring increments add the
real spacelike vector to their old values, preserving
the strict imaginary margins at zero angle. These are
extensions from the corresponding original tubes. For
example at nearby forward-tube points the time derivative
of the imaginary part of the special increment along
the angular deformation is close to $|\mathbf s|$,
while its spatial derivative is small, by continuity.
Thus the path to the fixed angle stays in the tube
after shrinking the ball and angle. The other increments
are controlled by their original strict margins. Apply
the complexified infinitesimal identity of §2 along
that path. Use the same argument for the reversed
increment in the other ordering. Each choice gives the
same germ on any smaller ball about a common point of
the set by agreement on an open piece of the original
tube. This proves local consistency along the set without
assuming a global extended-tube theorem.

Take ordered Euclidean times with just this pair equal
and different spatial positions. At nearby Euclidean
points small opposite rotations put the two evaluations
in their two time orders. By §1 both germs give the
same density including the exchange sign. Equality
on this real form gives equality of germs, hence
everywhere on the connected set by continuation.
In particular keep the exterior ordered Euclidean times
strictly negative before the pair and strictly positive
after, taking the pair real spacelike separated. The
germs there give the two real-time product matrix elements
between ordered point vectors by the local boundary
argument of §1 with exterior heat fixed. Therefore
\[
        [\phi_V(f),\phi_W(g)\}=0
\]
between these vectors on spacelike separated supports.
Use a finite cover for compact tests, then spatial and
time cutoffs for Schwartz tests. Energy (5) applied twice
and the cores of §1 give the equality on
$\mathcal D_\infty$.

## 4. Derivatives and the single action

The Euclidean derivative on a separated field continues
as $\partial_j$ or $i\partial_t$ by $z^0=i x_4$ and
integration by parts. Equalities of such fields in the
separated quotient are operator identities: use §1 in
a gap and the dense heat ranges. In particular the
conserved combinations of supercurrent and tensor have
their local operator conservation equations. For an
enclosing row in the units of fullcone §1, the rule is
\[
           [Q_\alpha,\phi_V(h)\}=\phi_{q_\alpha V}(h),
          \qquad [\bar Q_a,\phi_V(h)\}=\phi_{\bar q_a V}(h).        \tag{3}
\]
Indeed first use the separated single insertion in the
slab identity of fullcone §3. Its one-field coefficient
is the variation on the physical quotient by nested
and exterior §3. A numerical component of an odd action
has zero expectation on centered inputs by the vacuum
identity. The charges commute with both heats and
translations by fullcone §2. Test between heat-smoothed
core vectors, take the continuous point densities
of energy §3, and remove the exterior heat factors in
energy graph norms using (2) of fullcone and the form
bound of energy §4. This gives the sharp-time form
identity on smooth vectors. Translate in real time
and smear, using energy (5) for the resulting vectors
and fullcone §2 to identify the actions of the closed
charges. This proves (3) and preserves the local algebra
on the vacuum. Multiplying the rows, the variations and
their currents by $\sqrt2$ gives the physical convention.
Equations (1)–(3) address local fields. General coincident
Euclidean products still require their assigned extensions
and measured incidences.
