# A conserved line by counting the actual equation quotient

## From the divergence to a local action

In a parallel frame take first one simple summand, with
the metric, clover and ordered spinor of [the current](ward.md)
and the field-order sign of [the separated rank test](rank.md).
Work on the centered quotient, meaning equality tested
against separated spectators after subtracting the reference
mean. It is enough to determine an identity on the
untwisted reference and use [the incidence identity](reduction.md)
on all returns. In particular the axial character in this
calculation is taken modulo $2h^\vee$, with sign $+1$
on plus letters and $-1$ on minus letters. The reference
has the simultaneous colour conjugation of [the lifts](marks.md).

Use the spin types $[i,j]=(i/2,j/2)$ of
[the low spaces](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/low.md), initially just
as representations of the lifted proper signed permutations.
Their multiplicities through each top on this quotient
equal the free ones. Indeed take the invertible maps of
[the separated comparison](physical_jets.md) onto the
enlarged spaces. They intertwine the finite symmetries.
On a finite-dimensional space a converging sequence
of invariant planes is eventually equivariantly
isomorphic to the limit by orthogonal projection.
Apply this to [the equation planes](equations.md).
Subtract nested lower weights for the exact weight.
This argument also applies on a fixed torus in small
coordinate balls. In that case the lower-level bound
in [the interior calculation](short.md) uses the
fixed-side bound instead of the uniform tile bound.
Indeed a nonempty subtracted cluster reaching level
zero costs $C_{D_0} P_q^C M_{0,q}^{-29/10}$ there,
and a join to an exterior at fixed positive distance
costs the additional traversal at its joining scale.
Every fixed collection of scaled detecting tests fits
in one such chart.

Write $V=[1,1]$ for vectors and $A_+=[2,0]$,
$A_-=[0,2]$ for the two curvature parts. For a plus
current of charge $-1$, the possible exact $7/2$ types
are $[2,1]+[0,3]+[0,1]$ from curvature times a minus
letter. They are distinct irreducibles on the finite
group. There are two maps to a vector times a plus
spinor, the $S,T$ of [the divergence test](rank.md).
There is **no** map to a single plus spinor there.
At $9/2$ the on-shell derivative of curvature has
types $[3,1]+[1,3]$, the derivative of a minus
letter $[1,2]$. Their contributions to the plus
spinor multiplicity are respectively
$$
 \langle [1,0],([3,1]+[1,3])[0,1]\rangle=0,\qquad
 \langle [1,0],(A_++A_-)[1,2]\rangle=1 .
$$
The bracket cubic has symmetric spin slots. In this
charge its types are $[1,2]$ and also $[3,0]$ when
$2h^\vee=4$, each with multiplicity zero against
$[1,0]$. The symmetric color cubic is odd under
reference conjugation. These counts include the
profile derivatives because the free relations
identify them with field derivatives. There is
no other simple odd field through $9/2$.

Here and below the brackets between characters mean
multiplicity. For direct evaluation take the two
fundamental spin traces $p,m$ on a lift of $g$.
Then $pm=\operatorname{tr}g$ and
$p^2+m^2=2+((\operatorname{tr}g)^2-\operatorname{tr}g^2)/2$
by the exterior square of $V$. The degree $i$
character on either factor obeys $h_{i+1}=p h_i-h_{i-1}$
with $h_0=1,h_1=p$ and likewise for $m$.
Average over the 192 matrices, killing odd total
degree by the other lift and averaging the interchange
of $p,m$ by reflection. For the remaining powers
$p^{2j}+m^{2j}$ the recurrence has coefficients
$p^2+m^2,-p^2m^2$, starting at $2,p^2+m^2$.
[The integer sums](../checks/shell_action.py)
also compute the counts below.

Thus on each summand the divergence sends a
two-dimensional multiplicity space into a
one-dimensional one. It is nonzero by the
$-4ld$ test in [the rank argument](rank.md).
More explicitly apply the inverse field change at
a sufficiently large interior $q$ to the tested
$T$ direction. The $7/2$ space has no lower odd
constituent or positive profile, and the charge and
finite type are preserved. So this test detects the
divergence of a vector in the actual two-dimensional
space. Hence the kernel has dimension one. The
calculation gives a prescription by taking the kernel
of the two divergence columns against any separating
family on this type. The matching reflected line
supplies the other chirality. Complex conjugation
with the Clifford intertwiner preserving the current
basis leaves the line fixed, by the real link
projection and the centered spin contractions.
Use the real unit vector with first nonzero component
positive in the ordered reference basis $(S,T)$ as in
[the current prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/normalization.md).
We call its current $J^0$.

This proof uses the measured dimension after the two
**full** raw equations. For example an opposite-charge
relevant plane on a quotient cannot be dropped by
a sign test on that quotient. The limiting null
plane obtained from the unprojected rows has the
dimension of the free kernel and lies in the reference
kernel. They are equal. Thus its divergence identity
passes with zero number to every sector, since the
odd reference mean is zero. This also works beside
internally completed spectators by (4) of
[the incidence calculation](reduction.md). It entails
no bound obtained by dividing by the massless
density. There is no simple singlet of weight
$5/2$ to improve $J^0$ by a curl.

For any conserved current $j_\mu$ of weight $h$
define its action by $j_\mu(\partial_\mu f)$,
contracting the Euclidean axes, with $f=1$ on
a neighborhood of the enclosed supports and zero
near the exterior. The divergence is a null
at top $h+1$, with zero mean by translation.
Use (4) of [the contact formula](reduction.md)
with the current position first. Within a struck
subset $A$ use the normal coordinates there, and
use current position minus the weighted common
point of $A$ as extra normal coordinate.
Only order zero in this extra variable survives.
Thus each enclosing action is a sum over nonempty
$A$ with output top plus normal order at most
$w_A+h-3$. On a single field of top $w$ it
maps the quotient to top $w+h-3$.
A change of plateau has zero effect by separated
conservation. A null input is killed on the quotient
by testing it against the separated shell. The
action commutes with spacetime differentiation by
keeping the same plateau on nearby supports.
On disjoint groups the sum of their plateaux gives
the graded derivation law.

For two such actions put the first plateau outside
and then inside the derivative support of the
second. Their difference encloses only the second
current. On reordering, this computes precisely
the graded bracket by the action on that current.
A numerical term on the latter integrates to
zero against the gradient. For a symmetric
conserved tensor $\Theta$ of top four denote
the constant actions by $p_\nu$ and use $m_{\rho\sigma}$
for the action with multiplier $y_\rho$ on column
$\sigma$ minus the exchange. The two extra terms
from differentiating the multipliers cancel by
symmetry. At normal orders zero and one the formula
on a single field is exactly
$$
 m_{\rho\sigma} O(g)=(p_\sigma O)(x_\rho g)
             -(p_\rho O)(x_\sigma g)+(\Sigma_{\rho\sigma}O)(g),
 \qquad \operatorname{top}\Sigma_{\rho\sigma}O\le w.                \tag{1}
$$
At this point these are local equations modulo
numbers. They require no surface estimate at infinity.

## The two opposite actions

Use $\epsilon,\dot\epsilon$ for the two blocks of
$C^{-1}$ and $t^\mu=(\gamma_\mu C^{-1})_{+\,-}$
as in [the spin calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
Write $\partial_{\alpha\dot\beta}$ for the matrix
of the derivative in this basis. The sum of the
products of two $t$ entries over Euclidean axes
is $-2\epsilon_{\alpha\beta}\dot\epsilon_{\dot\gamma\dot\delta}$
for entries $(\alpha,\dot\gamma),(\beta,\dot\delta)$.
For a free $S$ current the inward spherical actions
on one color in [the indicated units](rank.md) give
$$
 \begin{aligned}
 Q^S_\alpha\psi_j&=2(\gamma(F)C^{-1})_{\alpha j},\\
 Q^S_\alpha F_{\mu\nu}&=-2l
     (\gamma_\nu\partial_\mu\psi-\gamma_\mu\partial_\nu\psi)_\alpha,\\
 \{Q^S_\alpha,\bar Q^S_{\dot\beta}\}&=8l\,\partial_{\alpha\dot\beta}.
 \end{aligned}                                                     \tag{2}
$$
Here $j$ is a spin-frame entry. For the first equation
contract $-\slashed n C^{-1}/(\pi^2 r^3)$ with the
inward normal and area $2\pi^2 r^3$. For the second,
contract $2l\bigwedge^2(1-2nn^T)/(\pi^2 r^4)$.
The constant term in the spinor is odd, the
unreflected linear term vanishes by Dirac, and
$[\slashed n,\gamma_\nu]\slashed n=2n_\nu\slashed n-2\gamma_\nu$
gives the stated coefficient by the second moment
$\pi^2\delta_{\mu\nu}/2$ on the unit sphere.
The curvature bracket follows from the Clifford
commutator and Bianchi. On a plus spinor use
$$
 \sum_{\substack{i,j\\\mathrm{axes}}}
  (\gamma_i\gamma_j C^{-1})_{\alpha\beta}
             (\gamma_j\partial_i\psi)_{\dot\gamma}
            =-2\partial_{\alpha\dot\gamma}\psi_\beta .
$$
This follows from the $t$ identity and Dirac, also
[checked on every independent first jet](../checks/shell_action.py).
Exchange chiralities for the other equation. Double
contractions have strictly negative homogeneous degree
after the area and hence vanish by radius independence,
also with differentiated letters. This proves (2)
on every free Wick polynomial.

Let $Q^0,\bar Q^0$ be the two actions of $J^0$
and its reflection. On the charged scalar plane
of [the pair calculation](tangent.md) their bracket
is a constant two-by-two matrix times the derivative.
Indeed the only vector copies at charge $\pm2$ are
in $V+[3,1]$ and $V+[1,3]$ at exact weight four
respectively. The two vector derivatives span these
copies by the free rank. The lower scalars have
opposite inversion. For $2h^\vee>4$ the matrix
is diagonal in the two chiralities.

For completeness, write $\Phi_q(O)$ for the scaled
free representative of $O$ at weight $w$, using
$a_q^{w-4}$ times the inverse of the isomorphism
from the free complement to the physical quotient
of [the rank calculation](rank.md). In the simple
space this isomorphism sends $v$ to the class of
$a_r^{-4}\mathcal L_{q,r}^{-1} B_q E_q v$.
Use equivariant complements. For mixed fields use
[the tensor change](factors.md). On the current
$\Phi_q(J^0)=z_q(S+o(1))$, $z_q\ne0$, by the
divergence test, with complex conjugate on its
reflection. The charged scalar matrix in these
coordinates is conjugated by the two mass changes.
Their condition numbers stay bounded also for
$2h^\vee=4$, by the equal leading logs and summable
difference in [the tangent estimate](tangent.md).
In particular the extra matrix at the two endpoints
from Wick matching is a scalar times $1+o(1)$.
A derivative on a scaled profile supplies $1/a_q$.
Use finitely many scaled separated dual tests on
the two independent derivatives and two disjoint
nested shells. Each shell supplies $a_q^{-1}$ times
the integrated current factor $a_q^{1/2}$, so
the derivative powers cancel. By (2) and
[the separated matching](wick.md) the matrix in
these coordinates divided by $|z_q|^2$ tends to
$8l\,1_2$. Undo the bounded conjugation. The
original matrix is independent of $q$, hence
is $c\,1_2$ with $c>0$, $c/|z_q|^2\to8l$.
This argument addresses the two-dimensional
multiplicity as a whole.

Take $c$ by dividing the mixed bracket of a
nonzero charged scalar on any detecting separated
test by its derivative on that test. Use the
[existing two conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/normalization.md)
$$
 J=J^0/\sqrt c,\qquad \mathcal J=\sqrt{2}\,J .
                                                                    \tag{3}
$$
The intermediate shells $Q,\bar Q$ use $J$ and its
reflection. Physical charges use $\mathcal J$.
For the octet $8l=24$. This fixes exactly the same
coefficient for every spectator and every period
used to evaluate the final distribution. In taking
the limits keep the final coefficients at all
cutoffs. Replacing a converging coefficient vector
by its limit is allowed by the joint seminorms.
The normalization is unchanged by additions of
a null with its prescribed contacts or a curl
with commuting profile derivatives. On the central
fields $K$ and $H$ have coefficients $1/2$ and
$1$ in units of the denominators in [the free test](rank.md).
Thus the first two coefficients of (2) are $1,-1$,
the bracket coefficient is $2$, and the physical
central current is $S$ itself in canonical units.
Use the sum over the kinetic orthogonal factors.
No independent rotation of the measured test
family has yet been inferred.
