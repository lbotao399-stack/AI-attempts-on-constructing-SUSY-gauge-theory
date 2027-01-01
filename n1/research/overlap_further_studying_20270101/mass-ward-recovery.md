# Recovering all four matrices from vacuum readings and two masses

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. The theory in this note is the common
massless four-AP adjoint overlap selection.

Here is a second inverse, with no annular data and **fixed probe
shapes**. It needs no increasing-length approximation, variation
of a conserved current, interacting cubic coefficient or high-field
generation theorem. We give its physical hypotheses explicitly.

* Use the separated limits and finite-dimensional filtered
  quotient with thin coordinates of
  [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
  Use only their convergence to the free on-shell comparison
  on fixed separated shapes, including the finite lists below.
  Keep the centered fields and adjoin the identity separately.
* Assume existence of the odd action on these spaces, of
  dimension increase at most $1/2$, the vacuum Ward identity
  at zero energy and the graded rule at distinct supports.
  For the minimal calibration use only the two mass variations.
  For a version with no supplied variation use the low spin,
  chirality, translation and reflection identifications of
  [Algebra (13)–(14)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
  We need no knowledge of the ranks of any higher maps.

These hypotheses concern the physical limit. At finite cutoff
there is no assertion of an exact supersymmetry of the action.
In particular, none of the measurements below is taken in an
individual instanton sector.

## 1. The inverse

Take the input cut $A\ge9/2$, enlarging smaller ones, and target
through $A+1/2$. Fix one component and put
$D=\gamma I_l^{-1} Q I_l$, $|\gamma|=M^{-1/2}$, as in
[Four charges §1](four-charges.md). Fix the two normalized thin
mass directions $B_\pm$ of the physical chiral bilinears, so
their free limits are the two same-chirality masses. Prescribe
$DB_+,DB_-$. All other entries are unknown. Include total
derivatives as fields. Take pure-parity bases adapted to the
dimension filtration with these two vectors as columns, using
the same bases for input and target on the overlap. At each
fixed level, all labels, profiles and fit coefficients in a
measurement are held fixed under variation.

On a word of separated tests $v_1,\ldots,v_s$ form the row
\[
  \mathcal W_l(D)=\sum_{j=1}^s(-1)^{\sum_{u<j}|v_u|}
        \omega(j_l v_1\cdots j_l(Dv_j)\cdots j_l v_s)=0 .             \tag{1}
\]
Here $j_l$ uses the own profile of the indicated place in
coordinates $Mx$. The product is taken in the displayed order.
The entries of the matrix of (1) are ordinary **unvaried**
correlations with the corresponding target basis field in
one place. Compute each by the prescribed cutoff and then
volume limit at fixed $l$, including the full original
denominator, all saturations and centering. These are local
field stencils, including their fitted counterterms.
The equation on the identity is $D1=0$. The one-point
equation precludes a constant output on a centered field.

**Theorem.** For each fixed cut there is a finite list of
real Euclidean shapes, independent of $l$, of length at most
\[
  \max\{16,\ 1+2k+\lfloor k/2\rfloor\},\qquad
  k=\lfloor 2(A+1/2)/3\rfloor,
\]
on which the linear system (1) for the other entries has
full column rank with smallest singular value bounded below
at all sufficiently late levels. The same list works for all
four charges. It is enough to include the following tests
with smooth independent profiles, taking finite sublists.

1. One or three curvature-gluino fields $H=F\cdot X$ beside
   at most four masses of the two chiralities.
2. One or two copies of **one** odd field $T$, with remaining
   entries among $H,B_\pm$. Its thin limit is
   $\epsilon_{abc}X_1^a X_1^b X_1^c$. Use the pair tests
   specified in §4.
3. A basis input with the exterior words of
   [Bounded probes §1](bounded-probes.md). They use $H,B_+$
   and at most one $T$.

Here and below $H$ ranges over the 24 components. Choose its
thin vectors and that of $T$ by the free complements, so that
these have the indicated comparison limits. A pure coordinate
of the free quotient can be taken by projecting its stencil
to the chosen complement. The cubic is nonzero there because
the field equations have no derivative-free three-gluino
relation. These choices use neither the variation of a cubic
nor any assignment of its interacting representative to a
product of bilinears. A vector at a place can be any indicated
linear combination of basis inputs.

We prove injectivity at the limiting **coefficient matrix**.
No solution of the free charge equations is needed. Let $\Delta$
be in its homogeneous kernel, so it kills $B_+,B_-$. We allow
all odd dimension-filtered changes, without imposing covariance,
nilpotence, a product at coincidence, or even derivative
commutation. This is useful since an omitted mixing coordinate
could give a spurious inverse.

## 2. What two mass profiles can detect

A vanishing free reading with arbitrary additional masses,
through length four in those masses, implies vanishing with
one color-contracted pair of elementary gluinos at independent
positions, with either choice of spins. To see this use the
following paths in the free rational functions. As in Bounded
probes §1 all unrelated squared distances are kept nonzero.
Only the proof of rank uses complex positions. The fields
attached to the ends and all intermediate vertices are the
same-chirality masses. Adjacent chiralities alternate.

For equal endpoint chirality use a path of two edges. For
opposite endpoint chirality use three. Extract the double
poles in the squared distances on every edge. No vertex in
the interior has a remaining slot. A doubled edge misses an
adjacent edge, since the interior vertices have valence two.
Thus just one gluino remains at each end. At each intermediate
mass the two orders produce the alternating spin determinant,
as in Bounded probes. At an endpoint the contraction of the
rank-one edge numerator with the alternating tensor leaves
the spin direction given by the corresponding spinor of that
edge, up to a fixed invertible map.

We check the freedom to prescribe the two surviving spins
**at fixed generic endpoints**. Write the invertible endpoint
difference as a spin matrix $D_0$. A nonzero null displacement
is a rank-one matrix. For two edges decompose
\[
                    D_0=a r^t+b s^t .
\]
Choose any independent column spinors $a,b$. The two rows are
then independent. This gives a nonzero intermediate determinant
and a spanning set of endpoint tensors. Transpose for minus
endpoints. For three edges the endpoint column $a$ and row
$b^t$ can be prescribed generically. By independent basis
changes put both at the first coordinate. Write
\[
 D_0=e_1 r^t+u v^t+s e_1^t,\qquad
 u_2=1,\quad v_2=(D_0)_{22}\ne0 .
\]
Take $v_1,u_1$ freely, set
$r_2=(D_0)_{12}-u_1 v_2$, $s_2=(D_0)_{21}-v_1$,
and split $(D_0)_{11}-u_1v_1$ between $r_1$ and $s_1$.
Generically $r,v$ and $u,s$ are independent pairs, by
varying this split. The two inner determinants are nonzero,
and sums of two successive edges have nonzero square as
well. The excluded endpoint choices are a proper algebraic
set. These operations yield all polarizations by span.
Other external points can be chosen generically, and the
result extends by rational identity. The two endpoints
may still contract with each other. This contributes just
a number times the reading without the two legs, already
zero in each application below.

## 3. Elimination on the 24 fields

$\Delta H$ is even of dimension at most four. In the free
quotient its only possible terms after centering are a
two-gluino polynomial through one derivative and an
undifferentiated curvature pair. A single color is forbidden.
In (1) with one $H$ the only varied factor is $H$.
By §2 the two-gluino part pairs to zero with the complete
bilocal test. Taking derivatives and coinciding its endpoints
after subtracting the empty reading proves this part zero
by free separation.

Write the remaining symmetric curvature tensor as $C_H$.
In (1) use $H(x),H'(y),H''(z)$ and the same mass test.
Place the two extracted gluinos near $y$ and $z$ at distances
$\lambda$ in fixed real nonzero directions, keeping $x,y,z$
distinct. Multiply by $\lambda^6$ and let $\lambda$ decrease
to zero. Only the variation of the first field survives. In
each other term one of $y,z$ has no gluino to contract with
its nearby endpoint. The two singular spin contractions
can be chosen nonzero, since the opposite gluino block is
invertible at real nonzero displacement. Their color pairing
identifies the colors at $y,z$. The two remaining curvatures
at $x$ must go one to each of the other sites. Their exchange
has positive sign. The resulting pairing is, up to nonzero
factors,
\[
                        C_H(C_F(x-y)p,C_F(x-z)q)
\]
for arbitrary plane vectors $p,q$ of $H',H''$. The curvature
matrix $C_F$ is an invertible multiple of an exterior square
of a reflection. Hence $C_H=0$. This separates the two terms
of the variation without measuring any $QH$.

## 4. Elimination on one triple

$\Delta T$ is even of dimension at most five. Its two-letter
part is detected by the pair construction of Bounded probes §1,
using at most five entries from $H,B_+$. Only $T$ is varied by
§3. Any remaining term has exactly one curvature and two
undifferentiated gluinos, contracted with the alternating
color tensor. Write it as
\[
        K=\epsilon_{abc} C_{pij} F_p^a X_i^b X_j^c,\qquad
                     C_{pij}=C_{pji}.
\]
Use two copies of the **same** $T$, at $x,y$. For even-color
tests $E$ made of $H,B_+$ the homogeneous equation is
\[
         \langle K(x)T(y)E\rangle_0-
                     \langle T(x)K(y)E\rangle_0=0 .                \tag{2}
\]
Here even color means an even number of elementary adjoint
factors. It need not mean even fermion parity.

Use as $E$ the three pair constructions of Bounded probes §1
with a total of six elementary endpoints. One is a curvature
and five are gluinos. There are eleven curvature-gluino
vertices and three centers, so (2) uses sixteen places.
The same pole extraction applies with both fixed interior
fields present. Arrange the endpoints in two sets of three,
one curvature and two gluinos for $x$, three gluinos for
$y$. Pair colors across the sets in the corresponding order.
We may Wick order all six external endpoints together.
Indeed each removed external contraction reduces the three
metric contractions to a pairing on fewer endpoints times
a scalar. This follows by following the metric lines, with
factor three on a closed line. Use (2) also for the resulting
smaller lists, including the empty list. Their branch costs
are within the same bound. The removal is in the free rank
argument only.

Now bring the first set to $x$ and the second to $y$, again
at distance proportional to $\lambda$ at distinct real points.
Multiply by $\lambda^{19}$, from one curvature and five
gluino contractions. In the second term the exterior curvature
cannot contract at $x$, so that term vanishes in the limit.
In the first term every endpoint must go to its designated
point. Use invertibility of the real nonzero propagators to
prescribe the three arguments at $x$ and the three plus
components at $y$. The three colors sum to
$\sum_{abc}\epsilon_{abc}^2=6$. The two orders of the
gluinos at $x$ agree by symmetry of $C$ and the six orders at
$y$ agree by antisymmetry in color. Thus the coefficient is
a nonzero multiple of $C$ evaluated on arbitrary arguments,
forcing $C=0$. The second $T$ in (2) is essential for this
odd-color test.

## 5. Every input and every physical level

For any basis vector $v$, (1) with the third list now says
that $\Delta v$ pairs to zero with every exterior word of
Bounded probes §1. Hence $\Delta v=0$. This completes the
injectivity proof. In particular we have not assumed absence
of any lower-dimensional terms of allowed parity.

Choose a finite independent row list by dimension descent
in the free coefficient space. All pole and approach arguments
above merely establish nonvanishing of minors on real open
sets. Profiles can be small, fixed, mutually disjoint real
bumps by continuity of the free kernels at distinct points.
One may choose such rows by exact algebra on rational points
in the comparison theory and then by approximating with
bumps. Dimensions, shape margins, and constants in what
follows can depend on the cut.

Let $W_l$ be the selected coefficient matrix after removal
of the two mass columns, $R_l$ those columns, and $\mu_l$
the stacked mass variations. Put $\sigma_0$ equal to the
smallest singular value of the free $W_0$ (subscript zero
here indicates the comparison, not the reference level).
For sufficiently late $l$,
\[
 D_{\rm rest}=-W_l^\dagger{}_{\rm left} R_l\mu_l,\qquad
 W_l^\dagger{}_{\rm left}=(W_l^*W_l)^{-1}W_l^*,\qquad
 \|W_l^\dagger{}_{\rm left}\|\le 2/\sigma_0 .                       \tag{3}
\]
Indeed each entry converges by the separated field comparison
and the measured mass directions converge by the low-field
identification. The physical action is a solution, so
injectivity gives (3). The formula uses vectorized entries.
It works simultaneously for all components. At any measured
level with certified full column rank the exact formula
already applies without using an onset estimate. In particular
one need not take a small-distance expansion to the order of
an instanton effect. Dropping the measured corrections to the
matrix on account of its free limit would invalidate (3).

For perturbed entries $\widetilde W,\widetilde b$ with
$b=-R_l\mu_l$, if $\|\widetilde W-W_l\|\le\sigma_0/4$
the least squares result obeys
\[
  \|\widetilde D_{\rm rest}-D_{\rm rest}\|
    \le(4/\sigma_0)(\|\widetilde b-b\|
                       +\|\widetilde W-W_l\|\|D_{\rm rest}\|).
\]
Apply the perturbed left inverse to the residual of the exact
solution. Thus this procedure introduces no additional
power of resolution in thin coordinates on a fixed cut.
The precision required to resolve a tiny entry itself is
still real, as in [Charge scales](charge-scales.md).

## 6. Recovering the normalization

This paragraph uses the additional low-field information in
§1. Undo the thin changes in the following algebra, including
the known factors $\gamma$. Use the physical notation
$\varphi,\bar\varphi$ for the two nonzero mass representatives.
By the spin multiplicity and chirality in Algebra (13), an
undotted charge kills $\bar\varphi$ and its action on $\varphi$
belongs to one copy of the spinor. The coefficient is common
to its two components in a covariant basis. The mirror has
the exchanged statement. The spinor is nonzero by the mixed
bracket on the mass. Thus choose an arbitrary nonzero covariant
doublet $\psi_\alpha$ in the indicated spinor copy. This uses
the low representation on fields, with no measured variation.
Set
\[
   Q'_\alpha\varphi=\psi_\alpha,\qquad Q'_\alpha\bar\varphi=0.
\]
Obtain the dotted trial mass data by reflection including the
fixed spin matrix and field-order convention. The primes
are proportional to the physical undotted charges by one
nonzero scalar $c$ and to the dotted ones by $\bar c$.
This assertion on the masses extends to every column by
(3), since the scaled physical solutions exist.

Write $P_{\alpha\dot\beta}$ for the translation in the desired
mixed bracket convention, including any overall numerical
factor. With any functional $\ell$ nonzero on
$P_{\alpha\dot\beta}\varphi$ form
\[
        h=\frac{\ell(\bar Q'_{\dot\beta}\psi_\alpha)}
                 {\ell(P_{\alpha\dot\beta}\varphi)} .
\]
A nonzero derivative exists by the mass comparison. Both
entries use only low coordinates after solving (3). By the
mixed bracket $h=|c|^2>0$. Divide both trial matrices by
$\sqrt h$. The remaining opposite phases are the choice of
phase of the undotted doublet. Fix it by one nonzero current
flux if a prescribed convention is required. This does not
determine the phase of a microscopic instanton amplitude
without fixing the operator and scale conventions as well.

For any two cuts, transport the measured solutions to the
same physical representatives and use the same calibration.
They restrict to one another by uniqueness, or directly by
comparison with the physical solution. The matrix on the
union of finite local-field cuts is thereby fixed by these
vacuum readings. The argument uses no contact prescription
for products of distinct fields brought to the same physical
point. It does require the common renormalization of each
**single** composite field, including those tested in the
target, and the physical quotient. It does not construct
the Hilbert-space closures of the charges or prove convergence
of the measurements. It gives an inverse for the physical
problem, without evaluating the required correlations. In
particular it does not establish the gate for all first
lowering coefficients or any instanton rank.
