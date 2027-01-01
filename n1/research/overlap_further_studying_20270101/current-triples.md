# A common subtraction through three positions of the physical current multiplet

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We use the massless four-axis AP
selection of [Radial subtraction](radial-subtraction.md) and
[Two-point Ward](two-point-ward.md), zero energy, and the
pre-threshold local contact hierarchy, including the actual
singleton charge and angular actions and the conserved current
classification below. Their analytic inputs remain hypotheses.
There is no hypothesis here of a sector gap, a common threshold,
a nonzero chiral square or regularity of the two-point functions
at zero Euclidean momentum.

**Theorem.** On the original independent columns one can
make a single admissible numerical change with no singleton
part and choose the field equation representatives so that
the following local Ward numbers vanish for arbitrary profiles.

* For a supercurrent or stress divergence and one arbitrary
  polynomial spectator, all the numbers vanish.
* For either supercurrent or the stress and **two** spectators
  in the current multiplet $\mathfrak M$ of
  [Cone completion](cone-completion.md), all the numbers vanish.
  In particular all permutations of the three active positions
  are covered. Derivatives are taken on the profiles, and
  the multiplet uses the representatives specified in §1.

These statements hold beside arbitrary allowed separated
exteriors. We prove both the rigid and the double divergence
conditions of [Simultaneous divergences](joint-divergences.md).
The two-point subtraction in that argument may have transverse
freedom. We choose it here **before** solving the three-position
equations. Making an unrelated transverse choice can spoil
the rigid conditions.

## 1. Low coordinates and fields in a Ward row

Use the independent basis adapted to the two currents and
symmetric stress in Two-point Ward §1. Through dimension
three the six columns are $\varphi,\bar\varphi,R_\mu$.
At $7/2$ take the two full currents, including their spinor
traces, and a complement of eight other components out of
the 24. At four include the ten stress components. In these
coordinates use (17)–(18) of
[Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
to represent $\Lambda,\bar\Lambda$ by the spinor traces and
$F,\bar F$ by the stress trace and divergence of $R$.
This is one choice of lifts of the quotient. Independent
equation insertions of the original theory are still available.

In the remaining dimension-four columns include an independent
basis of the separated nulls through four, with any profile
derivatives of lower fields required. Indeed a relation among
only first derivatives of the six lowest fields would be a
conserved dimension-three vector, hence zero by
[Conserved currents §§2,8](../overlap_adjoint_20261205/overlap_conserved_currents_dec26.md).
There are no lower nulls. A combination of derivative
columns and stress cannot be null by Two-point Ward §1.
Thus the top undifferentiated projections of the null basis
are independent and disjoint from the stress projections.
All additions are triangular with their assigned dimensions.
The inverse respects the derivative convention. Include
centerings throughout. Any component of a null equivalent
to a constant is centered before use.

Write the local operators as $D_i=\partial_{\xi_i}-\partial_{X_i}$
with $D_i Z=b_i Z$ as in
[Null operators (4)–(12)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md).
Use even marked profiles and read all terms back in one fixed
graded order. $X_i$ begins at degree one in the spectator
sources. At this degree choose its **constant-profile** part
on the indicated multiplet to be the physical rigid action
in Cone completion §§2–3, and for stress use ordinary
translation. This is possible on the independent generators.
Indeed integration by parts within the output puts all
derivatives of the variable spectator at constant profile
onto its one output field. The singleton action is fixed
modulo nulls by Null operators (27). Correct the discrepancy
by the local null operator on the product of profiles, with
the derivatives of the discrepancy on the output. The
constant-profile part then agrees, and any remaining terms
have a derivative of the distinguished profile. This changes
the higher blocks and their numbers according to (4), (8)
there, which we keep. It does not add any singleton mean.
The correction has the same budget as the discrepancy.
For stress use the explicit derivative on the product of
the two profiles in
[Subtraction (3)](../overlap_adjoint_20261205/overlap_gap_ward_subtraction_dec27.md).
This gives the translation term also on the independent
current generators. All prescriptions can be made equivariant
under the finite symmetries, taking the reflected choices
together. Declared derivatives of generators need no
separate fit.

## 2. Simultaneous two-position subtraction

Write $C$ for the original centered two-point functions
and $C'=C-u_2$ for their values after a local scalar change.
For pairs in $\mathfrak M$ we require
\[
 \begin{split}
   C'(\xi_i(f),B)&=0,\\
   C'(qA,B)+(-1)^{|A|}C'(A,qB)&=0                                  \tag{1}
 \end{split}
\]
as distributions for every component of both odd charges,
with the representative conventions of §1. Require also
ordinary rotation covariance. These equations include the
contact, not just equality away from the origin.

Here is why the inhomogeneous equations on $u_2$ have the
required form. The first line applied to $C$ gives a local
polynomial by the one-spectator contact identity. For the
second line, enclose both spectators with a constant plateau.
By [Outer (4)](../overlap_adjoint_20261205/overlap_full_action_outer_dec26.md)
the vacuum expectation of the flux is zero on the completed
pair. The two-incident field output is a centered singleton.
Thus the sum on $C$ is the negative of the rigid two-spectator
number with the marked signs. It is polynomial and has degree
at most $\Delta_A+\Delta_B-4+1/2$. Include only the allowed
numerical parity. The divergence bounds are those of Two-point
Ward. The algebraic trace equations are identities by choice
of representatives. Every term has the exact budget with
one order spent per derivative, by the homogeneous
multiplet table. No arbitrary low-weight remainder is being
transported at a higher budget.

Apply Radial subtraction to these rows, with the kernel
of Cone completion. In using angular isolation there, the
separated components and the auxiliary tensor have the
same rotation action. To obtain ordinary covariance of
$C'$ even if the extensions were only signed-axis covariant,
first note that $C-H$ is a covariant distribution plus
a polynomial at coincidence in the sense of §1 of that
note. The projection commutes with rotations and fixes
polynomials. Thus the covariance defect is entirely in
$u_2$ provided its degree is within the pair budget.
That bound follows by applying
[Angular (1)](../overlap_adjoint_20261205/overlap_full_action_angular_dec26.md)
and Outer (4) to two fields. The non-singleton field
there has zero mean, and the remaining number is bounded
by $\Delta_A+\Delta_B-4$. Any discrepancy of singleton
lifts is a low null of the same budget and its pair is
local by Null operators (4)–(6). Integrating the infinitesimal
rotation along the compact group preserves the degree.
Equivalently include the differences of finite rotations
as additional equations on the pair. Truncation now
proves (1) and covariance. Average over exchange, charge,
signed axes and reflection on the joint system if necessary.

For every pair with a null coordinate of §1 put $u_2=C$.
This is allowed by the local order bound of Null operators.
It gives zero also on its profile derivatives. On the
remaining pairs involving an active current and a field
outside the multiplet use the one-leg solution of Two-point
Ward §2. Set unused entries to zero. These prescriptions
do not conflict, since a pair with two active positions
already appears in (1). In particular
\[
       C'(N,B)=0
\]
for every null through four, its derivatives, and any
independent spectator, as well as for any supercurrent or
stress divergence and any spectator. These are equalities of
numerical two-point functions. In products with exterior
fields the linear field terms of the Ward equation remain.

## 3. The rigid tests at three positions

Work now with $Z'=e^{-u_2}Z$, so
$b'_i=b_i-D_i u_2$. Its constant and linear coefficients
are zero. Apply the enclosing plateau to two multiplet
spectators. Its value has zero vacuum expectation by Outer
(4) and factorization of the local change on the separate
shell. The two singleton actions in the vacuum contribute
exactly the second line of (1), or the simultaneous translation
of $C'$. The field output on both spectators has zero
expectation by centering. Thus the constant-profile number
vanishes.

Apply an affine infinitesimal rotation profile to stress,
antisymmetrizing its derivative and remaining vector index.
Symmetry of stress gives the angular shell. Its expectation
again vanishes. On singletons the orbital and spin terms
give the ordinary rotation of $C'$ by Angular §1 and
[Algebra (38)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
To see that no unaccounted high null is used here, the
orbital term is the exact translation prescription on the
profile times a coordinate. The remaining terms have one
derivative on that affine profile and hence output top at
most the spectator dimension, at most four. Any difference
from the chosen spin action is therefore a null covered by
§2. The output meeting both spectators still has zero
mean. The number in the angular test vanishes. After the
constant restriction, this is precisely the linear symmetry
test of Simultaneous divergences §1.

## 4. The double divergence tests at three positions

For the vacuum put $W'=\log Z'$. The identity
\[
             D_i b'_j-D_j b'_i=[D_i,D_j]W'                           \tag{2}
\]
uses even marked sources. On the left at degree one in
spectators only the derivatives in $\xi_i,\xi_j$ on
the quadratic numbers survive. On the right only the
constant vector of the commutator paired by $C'$ with
the spectator survives, since the first derivative of
$W'$ at zero is zero. Up to the common order sign this
vector is
\[
           N(f,g)=X_i^{(1)}(f;\xi_j(g))
                         -X_j^{(1)}(g;\xi_i(f)).                    \tag{3}
\]
It is a null insertion with these profiles by Null operators
(11), or directly by evaluating the two divergences on
each other beside an arbitrary separated exterior and
subtracting their vacuum values. The conclusion needed
in (2) is stronger. We must show that $C'(N(f,g),B)=0$
**at coincidence**.

Let $z$ record the derivatives on $f$ and $t$ the sum
of the momenta on $f,g$ in profile conventions. Replace
derivatives on $g$ by $t-z$. A factor $t$ is a common
profile derivative, hence counts toward the field top.
Expand (3) in $z$ at fixed $t$. Each coefficient $N_\beta(t)$
is itself a null field. For example use $f=e^{\mathrm i kx}$
times a cutoff equal to one on the support of a common test
$h$, and $g=e^{-\mathrm i kx}h$. Vary $k$ while keeping $h$
and the exterior fixed. Comparing powers proves the claim
in the separated quotient, including the zero centering.

Let $s_i=1/2$ or $1$ according as $i$ is a spin or stress
row. The total output bound in (3) including derivatives
is $4+s_i+s_j$. Thus $N_\beta$ has top at most
$4+s_i+s_j-|\beta|$. We treat the coefficients as follows.

* For $\beta=0$ take the first profile constant. Its own
  divergence insertion vanishes in the second term. In
  the first term the rigid action on the second current
  is the one chosen in §1. For odd action pair it using
  (1), moving the charge to $B$. The other leg is now a
  divergence of the second current, which gives zero.
  The charge on $B$ is a linear combination of multiplet
  fields and their derivatives. For stress use translation
  or simply differentiate the zero divergence equation.
* At $|\beta|\ge2$ the coefficient is a null of top at
  most four. This also deals with $|\beta|=1$ for two
  spin rows. Use §2.
* At $|\beta|=1$ for a stress and a spin row or two
  stresses, **every term has a remaining derivative in
  $t$**. Indeed a term in (3) already has one derivative
  from $\xi$. If there is no derivative on the varying
  profile of $X$, the constant-profile action on the
  other current is a derivative by §1. For the odd
  action on stress this uses the final representative
  in Cone completion §3. Terms with a derivative of the
  varying profile already have two derivatives before
  changing coordinates. Thus no degree-one term in
  $(z,t)$ occurs. Write
  $N_\beta(t)=\sum_\mu t_\mu V_\mu(t)$ with $V_\mu$
  of top at most $7/2$ or four, respectively. This is
  a conserved current in the separated quotient.
  By Conserved currents, Corollary 1, its components
  equal a combination of the two supercurrents, stress
  columns and antisymmetric improvements, modulo nulls
  through four and constants. The centered null part
  pairs to zero by §2. The improvement has identically
  zero double derivative on the profile, and all the
  remaining divergences pair to zero by the same section.

This proves the vanishing required in (2). In particular
the calculation does not assume that every null has been
removed inside all the products.

## 5. Local solution

With $b'_i$ at spectator degree two as right sides,
§§3–4 give the two tests for each ordered triple in the
independent generators of $\mathfrak M$. The bound is
$h=1+4+\sum(\Delta_i-4)$, since the original rows,
the field replacements and $u_2$ obey their local budgets.
Use Simultaneous divergences §§2–4 and impose the finite
symmetries. This gives one three-position polynomial
$u_3$ of degree at most $h-1$ with all the required
contractions. Set its unused entries to zero in compatible
complements. Derivatives and trace expressions of §1
use the same solved entries by multilinearity and the
test convention. The product $e^{-u_2-u_3}Z$ works,
since $X_i$ starts at degree one and cannot lower the
degree of $u_3$. The inverse has the opposite exponent.
For arbitrary separated exteriors each change and its
inverse factors over the two separated groups. The
identities hold in the local scalar coefficients of
Null operators, independent of that exterior.

This handles the interacting constrained current multiplet
in the two-spectator rigid problem of
[the December 31 cohomology analysis §§1,7,11](../actual_Step22_target_source_and_rigid_cohomology_20261231/rigid-SUSY-polynomial-cohomology-criterion.md).
It does not cover arbitrary two high spectators, or
three or more spectators in general. In particular no
inference about an instanton pairing follows just from
the ability to make this local change.
