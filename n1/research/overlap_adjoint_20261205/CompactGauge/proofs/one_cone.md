# Cone for the fields in one current multiplet

## Positive space and point fields

Use a coordinate unit normal $a$ of either sign and
the antilinear reversal $\vartheta_a$ from
[the half theorem](positive_limit.md). Complete
the strict positive-side polynomial words with all
their internal contacts in the form
$\omega((\vartheta_a E)F)$ modulo nulls. Denote
the space by $\mathcal H_a$ and the vector by
$[F]_a$. The empty vector is $\Omega$. For
translation $T_x$ of supports put
$b(t)=\|[T_{ta}F]_a\|$. Shifting the plane gives
$b(t)^2\le b(0)b(2t)$. It is bounded on the
positive axis by the translated estimates of
[the joint limit](source_limit.md). Iteration
gives $b(t)\le b(0)$ also at a null. The symmetric
contractions are positive by halving $t$ and
strongly continuous by test continuity and density.
Thus they are $e^{-tH_a}$ for $H_a\ge0$, commuting
with the strongly continuous tangential unitaries
$e^{-iv\cdot\mathbf P_a}$. Derivatives of fields
act by $-H_a,-iP_j$ in this convention, directly
by differentiating the smooth test translates
in norm. Smooth word vectors belong to every
polynomial domain of these commuting generators.

For one orbit take the sum over its simple copies
of each of the following fields, in the same
physical expectation. Take the two scalar lines
$\varphi,\bar\varphi$ and the axial vector $R$,
together denoted $\mathcal B$. Include also
$\Lambda,\bar\Lambda,F,\bar F,J,\bar J,\Theta$
of [the tensor identities](multiplet.md). Call
this list $\mathcal M$, with the intermediate
charges acting on this orbit. Center the fields
by their actual means. The one-position table
acts on this list with derivatives by
[the zero means](selection.md) and
[the translation result](inversion.md). For
example $\bar Q\Lambda$ gives the derivative
of $\varphi$, $QF=0$, and $\bar Q F$ gives
twice the Dirac derivative of $\Lambda$ by
the trace equations and the nonzero coefficients
of [the trace test](trace.md). Add their mirror
equations. The other-orbit actions vanish here.
Reflections preserve the span. With $S=C\gamma_4$
on the two spin blocks, the ordered reflection
gives
$$
 Q_\alpha(\vartheta_4 E)
   =(-1)^{|E|}\vartheta_4\left(
       \sum_{\substack{\dot\beta\\\mathrm{opposite\ spin\ frame}}}
         S_{\alpha\dot\beta}\bar Q_{\dot\beta} E\right).           \tag{1}
$$
Here $|E|$ is parity. The two axis signs from
the current and gradient cancel, reversing the
odd shell past $E$ gives the parity sign and
$\bar S S=1$. The calculation uses the actual
[ordered reflection](halves.md). The two unique
curl subtractions give the tensor reflection.

At separated points let
$d_*=\min(1,\min_{i\ne j}|x_i-x_j|)$. For any
fixed finite list of these fields with weights $w_i$,
$$
 |\partial^\alpha\omega(\prod_i O_i(x_i))|
 \le C_{\epsilon,\alpha}
          d_*^{-|\alpha|-\epsilon-\sum_{\mathrm{positions}\ i}w_i}.
                                                                    \tag{2}
$$
Here is the extension of [the point estimate](balance.md).
The mass plane has bounded scaled size by both
tangent estimates, the vector by the axial one.
The spinor descendants are alternating components
of the currents divided by nonzero constants and
the scalar descendants are traces by the same
criterion. Thus (1) of the point estimate applies
including these entries. For a wide configuration
localize each point on scale $d_*/10$. On a
bounded cell the individual counts about their
respective centers and the gain at a join above
$q+K_0$ use only the support radii and the lower
distance, with $a_{q+1}<d_*\le a_q$ at small
distance. Below $q$ use total norms independent
of position. For different cells take offsets
avoiding all these balls by a fixed fraction of
the side, increasing the fixed side for the
finite list. Use the multiple-cell estimate of
[the translated calculation](tiled_jets.md),
giving the scaled powers at each occupied cell.
Equivalently apply the random cut estimate with
each assigned type carrying its own one-cell
bound. Its copy count is a martingale separately,
so the logarithmic bounds add with those counts.
Centering uses the same estimates on sublists.

On $p$ localized positions take $k$ integrations
by parts on the largest frequency $P$, replacing
derivatives of the field by nested stress shells
as in [the two-point calculation](balance.md).
All identities on the single field hold including
numbers by [the selection](selection.md), and
the annuli stay disjoint from every other position.
The cost after restoring the Jacobians is
$C_k d_*^{-\sum_{\mathrm{positions}\ i}w_i}
P_q^{C_k}(1+P)^{10p-k}$. Use
$k>14p+|\alpha|+1$. At fixed positive lower
distance use fixed radii. This proves (2).
In either strict half simultaneous mollification
defines vectors for separated point products
and derivatives, because the two-sided norm
pairings are smooth near these positions.

## Two fields on one plane

We use the [equal-coordinate argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/singlecone.md)
before any continuous rotation is available.
Take an odd word $W$ of two separated point
fields or derivatives on a common coordinate
plane. By signed symmetry set this plane to
time zero. We prove the vanishing of the enclosing
odd shell on this pair. Take a real spatial
bump $\phi$ equal to one on the ball of radius
three and zero beyond four. With $\phi_R=\phi(\cdot/R)$
use
$$
 A_R(t)=R^{-3}\sum_{\substack{\alpha\\\mathrm{spin\ frame}}}
       \|[J_{4\alpha}(t/2,\phi_R)]_4\|^2 .
$$
For $0<t\le1$, $R\ge1$, the [spatial balance](balance.md)
with $e=0$ gives
$$
 A_R(t)\le C_\epsilon\big(R^{-2/5+\epsilon}
                                +R^{-2}t^{-2-\epsilon}\big).       \tag{3}
$$
Indeed use a cylinder of spatial radius one
and inner height $t/2$ inside the slab of
height $t$ on either side. The two inner face
errors cost $C R^{-2}$ times the spatial integral
of $|\mathbf z|^2(t+|\mathbf z|)^{-7-\epsilon}$
on the ball. The side costs $C R^{-2}$.
Integrate the near part of the weighted derivative
only between $t/2$ and $t$, and the far part
from zero to $t$ using the split at $R^{-4/5}$
or the full shorter interval. The unweighted
flux vanishes. Exchange the two odd entries
and use $S^T=S$ for the reflected chirality.

Let $W_R$ be the average of spatial translates
with density $R^{-3}\psi(\cdot/R)$ for an even
smooth probability bump on the unit ball.
Use $B_R(t)=R^3\|[T_{te_4/2}W_R]_4\|^2$ and
$\widetilde B_R$ for the same expression on
$\vartheta_4 W$. For an integer $K\ge1$ fixed
by the point orders and any $k\ge1$,
$$
 B_R(t)+\widetilde B_R(t)
      \le C_{W,k}(t^{-K}+R^3t^k),\qquad 0<t\le1/(2k).              \tag{4}
$$
In fact put
$G(t,\mathbf z)=\omega((\vartheta_4 W)T_{(t,\mathbf z)}W)$.
By odd exchange the sum in (4) integrates
$G(t,\mathbf z)-G(-t,\mathbf z)$ against
$(\psi*\psi)(\mathbf z/R)$. Near every spatial
difference its cost in a fixed ball is $C t^{-K}$
by (2). On the smooth complement the difference
is odd in $t$ with each derivative bounded after
integration by $C_j R^3$.
Use the polynomial
$$
 p(x)=x\sum_{\substack{0\le l<k\\\mathrm{geometric\ terms}}}
                 ((1-x^2)/2)^l
       =\sum_{\substack{1\le j<2k\\\mathrm{positive\ powers}}}
                       c_j x^j .
$$
Then $p(x)/x\ge1$ on $0<x\le1$ and
$p(e^{-u})=(1-((1-e^{-2u})/2)^k)/\cosh u$.
Thus the coefficients sum to one and kill all
odd moments below $k$. Apply the quotient polynomial
at $e^{-tH_4}$ to the already time-shifted
vectors. The **sum** in (4) is bounded above by
the linear combination of these sums at $jt$.
Taylor's formula on the far part now proves (4).
No vector located on the reflection plane itself
is needed.

Use the plateau of the slab bounded by $\pm t$
times $\phi_R$, by smooth approximation away
from the point fields. On $W_R$ it encloses
every translate and gives the same number
$\omega(QW)$ for every $t>0$. The faces together
cost $C\sqrt{A_R(t)(B_R(t)+\widetilde B_R(t))}$
by the two midplanes. The spatial derivative
gives an odd function of $t$ with derivatives
bounded by $C_j R^2$ through $|t|\le1$ by (2)
and the spatial margin. Use the same coefficients
at times $j\tau$, $\tau=R^{-1/(5K)}$ and
$k\ge15K$. The side costs $C R^2\tau^k$, and
(3)–(4) bound the faces by $C_\epsilon
R^{-1/10+\epsilon}$. Both vanish. The proof
applies to both chiralities and all the indicated
derivatives.

## Spectral support before the full reconstruction

For normal four take the span of the vacuum
and the single fields and derivatives at positive
time with first coordinate zero. For two such
inputs $E,F$ apply the last result with normal
one to the odd case of $(\vartheta_4 E)F$.
In the even case parity suffices. The derivation
rule on disjoint supports and (1) give
$Q_\alpha^\dagger=-(S\bar Q)_\alpha$ as form
adjoint there. This implies descent, by testing
a variation of a null against itself. Now
$$
       \{Q_\alpha,Q_\beta^\dagger\}
       =(H_4+\mathbf P_4\cdot\boldsymbol\sigma)_{\alpha\beta},
       \qquad \sigma_j=i t^j S^T .                                 \tag{5}
$$
Use the plus-to-minus blocks and $t^4S^T=1$.
The three matrices are Hermitian with squares one
and pairwise zero anticommutators. In particular
the forms $H_4\pm n\cdot\mathbf P_4$ are positive
for unit spatial $n$.

Here are details that make this a support result.
For the joint measure of $E=H_4$ and $p=n\cdot\mathbf P_4$
on one such vector, test $E+p$ on
$(E-p)p^j h(E)$ times the vector and $E-p$ on
$(E+p)p^j h(E)$ times the vector. These are allowed
for finite linear combinations $h$ of heat functions.
Addition gives
$$
       \int E p^{2j+2}|h|^2\le\int E^3p^{2j}|h|^2 .
$$
Interval indicators follow by bounded continuous
approximation in $e^{-E}$ then polynomials with
all moments finite. On $0<c\le E\le c'$ iteration
gives $|p|\le c'$ by the large even moments.
Shrink rational intervals. At zero energy use
both signs on $(1\pm p)e^{-tE}$ and let $t$
increase to infinity. Both integrals of
$p(1\pm p)^2$ there must vanish, giving $p=0$
by subtraction. Use countably many directions.
Individual points can now be translated in the
first coordinate since the cone projection
commutes with this unitary. By signed symmetry
we have
$$
 H_a\ge|\mathbf P_a|\quad\text{on}\quad
 \mathcal K_a=\overline{\operatorname{span}}\{
     \Omega,[O(x)]_a:O\in\mathcal M,\ x\cdot a>0\}.                 \tag{6}
$$
This subspace reduces the translations by their
adjoints. For two points with different fourth
coordinates the Ward sum is analytic in the
first spatial difference in a strip by (6).
Every derivative vanishes at zero by the common
plane proof. Continuation and continuity extend
the identities to all separated points. Thus
(1) and (5) give the form identities on the
whole single-field span. This span is a form
core on $\mathcal K_a$, since a fixed positive
heat time turns norm approximation into convergence
in all energy graph norms. The sum of the two
squared norms in a unit spin direction is bounded
by twice the energy form. Extend the variations
by this bound, commuting with the joint spectral
projections by approximation with heat and
tangential translations in the form norm.
Hence on a bounded-energy slice the variations
and adjoints are bounded with their stated
algebra, and kill invariant vectors.

For a nonzero connected center take separately
the invariant quadratic free currents and stress.
Their two-point functions are exactly the
free ones in four-space by [the central law](central_graph.md)
and the one-position Wick prescription. Positive
time factorizes into the two positive massless
momentum kernels of [the free rank proof](rank.md).
The sum of two forward null momenta belongs to
the closed forward cone by the triangle inequality.
Thus (6) also holds on the subspace generated by
these fields and the vacuum, with the ordinary
two-point rotation law by the curl and spin kernels.
No division by a free trace is made.
