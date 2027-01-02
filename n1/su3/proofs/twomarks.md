# Assembling the two transformations at arbitrary physical incidence

OpenAI Codex, 2027-01-01. Use
[the draw rule §§2–3](../../research/overlap_e12_physical_draw_actions_20261229/chain.md),
[the unit test §§1–4](../../research/overlap_e12_physical_draw_actions_20261229/conditional.md)
and [conditional equivalence §§1–4](../../research/overlap_e12_conditional_actions_20261229/descent.md)
with [elementary](elementary.md), [allocation](allocation.md)
and [marked](marked.md). We give an argument by
finite Gaussian polynomials for equivalence on the
measured factor. The physical algebra in the final
Ward identities integrates the auxiliary history.

## 1. Pairing signs and unit

Write $[U;I]_N$ for the joint prescription of
assignments with elementary word $U$ and polynomial
positions $I$. Use the same prescription with
the substitutions $D_Y,D_H$ of elementary §3.
Act as left odd derivations, restricting to the
specified positions $M$ of $U$. In particular
$D_Y$ acts only on a six-run ordinary, $D_H$
only on a six-run clover. This notation includes
the profile $f$ of the action. The raw derivative
and the local subtraction of elementary give
\[
 A_L(M)=-2d_N[D_{Y,M}U;I]_N,\qquad
 A_G(M)=-2d_N\kappa_F[D_{H,M}U;I]_N/q                         \tag{1}
\]
for the exact lifted subtraction convention.
Gauge arguments are passive after that subtraction.
One can also use the shrinking prescription to
arbitrary inverse power on physical tests.

For a clover $i$ of plane $p$ and ordinary $j$
both with the six runs, let $P_{ij,N}$ denote
the following coefficient in field order.
Use the actual corner connector from $j$ to
$i$ of connectors §1, with the spin transitions,
zero unless coordinates $3,1,4$ agree. Use the
$a^4$ sum on common sites of the two profiles
times $fB_p C^{-1}b_j^t$ for the assigned spin
row $b_j$ of $j$. Move $j$ to the front with
its odd sign. Use the full remaining comparison
word of assignments (2), with the elementary
factor first, restoring order once. This includes
the minus of each ordered source pair for
two odd positions. Keep the same joint graph
and the actual physical output. No independent
Haar copy is used.

In (1) the $D_Y$ insertion gives
$\kappa_F\sum_{i,j:j\in M}P_{ij,N}$ up to an
error $O_{t,d,\rho}(y^{-1/60})$. The $D_H$
insertion gives $-\sum_{i,j:i\in M}P_{ij,N}$
to that accuracy. Indeed only complete
assignments contribute, and the new clover
pairs by its one-component covariance from
moments (1). The new equation pairs against
an ordinary with $-C^{-1}$ and has no equation
pair. Its left derivation sign and its move
to the front are equal and cancel. This proves
the common sign for the remaining move of $j$.
Use criticaldefect (1) for the bounded leading
terms and assignments (2) for the errors in
variation at fixed $t,d,\rho$, also on the
whole graph after deterministic summation.
No limit of a bare derivative of a path enters
this comparison.

On marking every position the two sums thus
coincide without their multipliers. Introduce
one contact on the joint **equation insertion**
\[
 K_G=-2d_N\kappa_F[D_H U;I]_N/q,\qquad K_L=-qK_G .                \tag{2}
\]
It vanishes without a clover. With all elementary
positions marked,
$\|A_\alpha-K_\alpha\|\le C_{t,d,\rho}y^{-1/60}$
for $\alpha=L,G$. The contact restores the
correct variation of the conditional unit.
Indeed on $I=\varnothing$ the physical unit
has zero raw variation. On the pair $H_iY_j$
in §1 the individual nonzero limits have to be
supplied by the two insertion contacts, since
an unmarked single odd physical row times the
unvaried measurement has zero limit. This also
determines the limiting correction on all lists
among corrections with that elementary limit
times the unaltered physical product.

## 2. Conditional and marked readings

At the cutoff first take the original product
$E u_I Y_0$ of elementary polynomial with common
noises, physical pullback and graph argument.
Use actual variables, with the orientations and
mixed forms of births (1)–(3), **including** the
forms incident to the output when multiplying
raw factors. With $P_\alpha$ denoting insertion
of the negative derivative of the density in
the direction $\alpha$, let $A^0_\alpha$ be the
raw action on $E,Y_0$ of elementary §1 and put
\[
         D^0_\alpha=P_\alpha-A^0_\alpha .
\]
This is precisely the variation of $u_I$ in
that product. Indeed the Berezin and Haar
divergences vanish separately by ward §4.
With the conditional law integrated in $u_I$,
$E$ is independent of the auxiliary variables
at fixed original links, and the displayed
transpose gives the weak definition on the
conditional integral. One can use either the
microscopic ordinary product or its retained
birth version of sewing. For the latter the
raw pullback uses $B_t^t\zeta$ in births (3)
under the ordered coefficient operations at
$t$, including the scalar subtractions on
all subsets. The ordinary input to the
transpose has **both** mixed forms
$\xi^t F C^{-1}B_t^t\zeta$ and
$\sqrt a\,\eta^t V C^{-1}B_t^t\zeta$.
The conditional definition on a hard test
is by the same difference, with the joint
weak derivative of elementary. At a unit
$D^0_\alpha=0$ exactly.

For the microscopic version let $\nu_\alpha$
use the centered row of marked (2) on the
otherwise unchanged product. The difference
$\nu_\alpha-P_\alpha$ removes the mixed
contractions of the distinguished row with
the physical argument. Expand its row into
slot monomials, use the self contractions
of supercurrent (1) and multiply by
$\exp(-\theta^t C^{-1}z)-1$ for the change,
in original odd source order, with $\theta,z$
the physical row and spectator columns of the
crossing pair. Retain all further crossings.
Use the sign in births (3) when reading raw
output terms. With an independent slot for
each letter this formula is coefficientwise,
so it applies to the cubic as well. On a
retained pullback the physical column is
$B_t^t\zeta$. In centered operator order
these terms are equivalently incorporated by
deletions (3) with its split derivative.

Let $B_\alpha$ now be the completed joint
physical row of multiple and assignments,
with the change allocation (1),(3). Then
$B_\alpha-\nu_\alpha$ consists of the incident
changes specified there. In particular changing
the assignment mask on an old coefficient
amounts to expanding the new factor as one
plus its difference, keeping every derivative.
A new term in the difference meets the added
row on the lifted tests. Add to $D^0_\alpha$
\[
   (\nu_\alpha-P_\alpha)+(B_\alpha-\nu_\alpha)
                 -(A_\alpha-A^0_\alpha)+K_\alpha .                \tag{3}
\]
For the resulting $D_\alpha$ one has exactly
$D_\alpha+A_\alpha=B_\alpha+K_\alpha$.
Thus $D_\alpha$ agrees with $B_\alpha$ up to
the error after (2). This restores all physical
products, including their unmarked terms,
without assigning the derivative of the
measurement to the conditional physical word.

To use the retained implementation on a fixed
positive separation test, use the actual
physical pullback at its retained birth on
that test and keep the continuing equation
at $N$ with its lifted subtractions. On an
incidence use the common microscopic prescription
just given. More explicitly a second implementation
at any fixed pair scale uses isolated §1 with
the normalized row in question. Use the full
physical label $0$ for $L$ and $-J_N(\partial^c)/q$
for $G$ in their comparison on a consumed group
before allocation, and apply allocation (3)
to the extra contacts on the original tests.
On an isolated group keep the literal singleton
and the measured hits with the shrinking rule
of edgejets. Complete each whole comparison
term in (3) using this convention if it was
started on the retained list. This is a direct
choice of product at a collision, with the
original inverse given by adding back the
literal product on that group. For a comparison
on a consumed group the $0$ notation means
a zero coefficient there. The microscopic
construction keeps even the small $L$ terms.

To see agreement, with an isolated literal
its reading after the lifted subtractions is
bounded by every inverse power at fixed gap by
edgejets (1)–(3). The ordinary remaining
arguments have the retained margins of isolated
§2. The unmeasured current also has zero limit
on this gap by supercurrent and nulls, since
its derivative field is null. With the
comparison on the whole group use sewing (1).
Every term of the additional finite change
has the same comparison since it is itself a
completed ordinary term on a relative jet.
Use the product partition of isolated §1 to
sum and remove the scales as there. This
proves agreement on the physical marginal.
It does not identify microscopic and retained
weak derivatives without their changes.
For overlapping auxiliary observations keep
the actual microscopic output law of marked
§§1–4, with all output terms in (1) there.

Use the physical markings of marked §§3–4
and add the change (1) of allocation. The
difference between the all-physical mark
and $D_\alpha$ vanishes in the two physical
limits. Indeed (3) leaves $B_\alpha$ up to
the error just proved. The latter has that
same limit by multiple (4), assignment
comparison, contacts (1) and allocation §2
on one distinguished row. Keep the difference
as a finite unassigned term in the transpose.
For empty physical marks use exactly zero.
For general marks $M,H$ the two actions
therefore have limits
\[
 \begin{split}
 L(M,H)&=-2 d_\infty\kappa_F\sum_{i,j:j\in M}P_{ij}
                    -P_J^-(H),\\
 G(M,H)&= 2 d_\infty\kappa_F\sum_{i,j:i\in M}P_{ij}
                    -P_J^+(H),                                    \tag{4}
 \end{split}
\]
where $P_J^\pm$ uses the common unvaried
measured factor times the insertions of
$\Pi_\pm k_J(A)$ for every $A$ meeting $H$.
Use the extra sign $(-1)^{|U|}$ for a physical
operation following the elementary word.
The positive derivative gives $-L-G$ and the
original variation gives $L+G$ in this limit.
In physical units multiply (4) by the phase
and $\sqrt{2/c}$. In particular the absolute
elementary coefficient is $\sqrt2\,\kappa_F$.
The spinor profile in (4) can be an independent
variable in a joint test by the Fourier estimate
of whole §3. For bounded square completions and
absolutely summed readings use sewing §3 and
criticaldefect (1). All new active profiles
cost only a fixed multiplier. These arguments
give the successive limits and the extension
to every fixed smooth test ball at the required
higher order.

In (3) the pure insertions receive $K_L,K_G$
respectively. Accordingly add $-e_i K_G$ to
each completed $B_i$ at this incidence. This
is exact since $\sum e_i=q-1$. It leaves
$-L-qG$ unchanged, preserves the original
ordered sum identity with $L+G$ and changes
each breaking by a quantity tending to zero.
For several row parameters perform these
changes simultaneously, by the exponential
of $-q c_N(\rho)$ times the substitution
$D_H$ with its coefficient in $K_G$.
Indeed the three coefficients on $F,A,B_i$
are $-q,-1,-e_i$ by allocation (2). Take
the odd parameter on the left of each
replacement in that exponential. Each
$D_H$ changes a clover to an equation and
annihilates the new argument. Distinct
such operations anticommute by the graded
product rule. All choices are made before
applying the one common equation square,
with the actual original arguments on their
tests. The exponential and its inverse
therefore give the same coefficient on
every sublist. In a residual direction the
added parameter is zero. This extension
works on the same physical flow as allocation
(3), since it acts only on the elementary
positions.

## 3. Acting on elementary classes

An elementary word is tested against all
complementary words on the same graph with
the same physical products, allowing every
additional fixed list. Call a sequence null
if the readings tend to zero in the specified
variation against every such complement.
Both $D_H$ and $D_Y$ preserve this equivalence.
For $Q=\kappa_F D_H+D_Y$ this follows by
moving it with the graded sign from one
word to the rest by §1. We show that scaling
$H\mapsto b H$ for a fixed real $b\ne0$
also preserves nulls.

For each proposed complementary test include
all the real clover profiles of both words
on a list $h$ of bounded length, splitting
complex tests first. At each argument of
the comparison graph its clover moments are
those of a centered real Gaussian with
matrix $\Sigma$. Use $\kappa_F$ here, by
moments (1). The matrix is positive
semidefinite and bounded. Indeed group
by site, plane and transverse corner.
After transport to a common point of
axis two the matrix of each group is a
Gram matrix with the site weights.
The connectors are observables on a fixed
refinement. All other pairings and the
output are independent of these formal
Gaussian variables, meaning their entries
multiply the clover moments. They need
not define a positive functional.

Put $P(h)=U S_{1/b}V$ where $S_b$ denotes
the scaling. For every fixed order, the
coefficients in $z$ of
\[
 \mathbb E[P(h)e^{z^t h-z^t\Sigma z/2}]
              =\mathbb E[P(h+\Sigma z)]
\]
are null after the remaining readings by
appending clovers and using bounded graph
multipliers. The identity follows by
differentiating the Gaussian exponential,
also for degenerate $\Sigma$. Use an
independent formal Gaussian $z$ of covariance
$(b^2-1)(\Sigma+\delta I)^{-1}$ on the
right for fixed $\delta>0$. For a negative
coefficient this denotes just the pairing
polynomial with that signed covariance.
Only finitely many terms survive with
bounded multipliers at this $\delta$.
The resulting covariance differs from
$b^2\Sigma$ by at most $|b^2-1|\delta$
in norm by diagonalization. Bounded moments
and criticaldefect (1) thus give variation
error $C\delta$, uniformly on the input
balls after comparison. Let $\delta$ tend
to zero. This proves nullity of
$S_b(P)=(S_b U)V$ without an inverse on
a possibly singular clover covariance.

Conjugating $Q$ by $S_2$ gives
$\kappa_F D_H/2+2D_Y$. Solve the two equations
to conclude separately because $\kappa_F>0$.
This proves descent on the stated elementary
classes, with partial marks taken on specified
arguments before forgetting their positions.
It also proves independence of the representative
in the presence of all physical contacts of (4).
On physical classes use the representative
rule of allocation §1. The proof treats the
two kinds of arguments separately even when
their test positions coincide.
