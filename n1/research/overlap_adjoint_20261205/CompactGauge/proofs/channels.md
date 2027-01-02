# Local spinor channels for the actual symmetry

## Color and the finite group

Use the contact-subtracted spinor $\psi$ of [the source law](index.md).
Here dimensions are $3/2$ for $\psi$, two for curvature $F$, one
for a covariant derivative $\nabla$ and one for a physical mass.
Take the current with spin factor $\gamma(F)\gamma_\mu$ where
$\gamma(F)$ sums $\gamma_r\gamma_s F_{rs}$ over increasing planes.
Its divergence is odd in the fermion and has output axial action
$\exp(-i\alpha\,\mathrm{chir})$. At fixed nonzero mass impose only
the unbroken action. Equivalently the two chiral mass coefficients
have spurion charges opposite to the respective bilinears. To see
the latter assertion add $m(\lambda+\chi)^TC(\lambda+\chi)/2$ in the
auxiliary $-C$ representation of [index](index.md). Completing the
$\chi$ square leaves the factor $(1-m)^{n/2}$ canceled by
$\lambda=\sqrt{1-m}\lambda'$. The tagged result is
$\exp(-\xi^TC^{-1}\xi/[2(1-m)])P_m(\xi/\sqrt{1-m})$ for $m<1$.
The raw contact convention is recovered by the inverse factor.

An axis reflection $j$ acts by $i\,\mathrm{chir}\,\gamma_j$, preserving
$C$ and negating just $\gamma_j$ under conjugation. Reflections in
diagonal planes exchange equal axes. These lifts have determinant one
and restore the spin cuts by signed changes of site frames. The sign
of chirality under reversal cancels that of the Hermitian kernel in
$D$. Together with translations these are symmetries of the physical
integral. Only permutations preserving the extents are used.
The current has the vector index as well as the spin index.

Here is the complete color list before imposing component invariance.
Let $\mathfrak z$ be the center of the Lie algebra. Dual tensors of
degree one, two, three invariant under the identity component are:

| Degree | Tensors |
|---|---|
| 1 | arbitrary covectors on $\mathfrak z$ |
| 2 | arbitrary tensors on $\mathfrak z$ and the metric on each simple ideal |
| 3 | arbitrary tensors on $\mathfrak z$, the three placements of a torus covector times a simple metric, the bracket with its metric on each simple ideal, and the symmetric cubic on $A_r$ for $r\ge2$ |

The table follows by invariance separately in each ideal. A single
simple slot vanishes. Two give just the metric by complex simplicity.
For three use the Weyl character formula as in
[Simple current §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/simple_current.md).
For highest weight $\lambda$ the coefficient of $\lambda+\rho$ in
the alternating numerator times the adjoint character gets rank
from the identity. Here $\rho$ is the half sum of positive roots.
Every other contribution must have
$\alpha=\lambda+\rho-w(\lambda+\rho)$ a positive root. Equality of
lengths forces $(\lambda+\rho,\alpha^\vee)=1$, so it is precisely a
simple reflection at a zero Dynkin label and costs one. Thus the
multiplicity is the number of nonzero Dynkin labels of $\lambda$.
For the highest root this is two for $A_{r\ge2}$ and one otherwise.
The bracket supplies one. Polarizing $i\operatorname{tr}_{\rm def}X^3$
gives the independent symmetric one, nonzero already on the traceless
diagonal with entries $i,i,-2i$. It is odd under $X\mapsto-X^T$.

For the given group act on these explicit spaces by the component
matrices of [index](index.md), taking the simultaneous fixed space
by the average over $F=G/G^0$ on the **complete tensor**. This also
handles mixed torus slots and factors exchanged by the component
action. For additional global color symmetries of the chosen law
intersect with their fixed spaces, or their intertwiner space for
a transforming current. For example on a single simply connected
simple group the Chevalley involution sends the character to its
complex conjugate, leaving the real action and the metric projection
unchanged. It removes the symmetric cubic in an even current.
Do not assume this freedom independently in each factor of a
quotient or a nonsplit extension. On the full field list the cubic
is retained. Independent sign changes of the fermions on invariant
real blocks commute with the shifts whenever they commute with the
represented group. Impose their parity on the chosen current component.
Continuous rotations of equal neutral fermions are imposed by the
same intertwiner condition.

## Generators and relations

The following is a finite basis construction, also when the torus
rank and its component action are specified by matrices. In the table
$\psi$ occurs with a fixed odd order. Use all distinct axis positions
and the color contractions above.

| Letters | Dimensions before mass factors | Spin generator |
|---|---|---|
| $\nabla^q\psi$, $0\le q\le3$ | $3/2+q$ | the product of the $q$ indicated gammas |
| $F_{rs}\psi$, $r<s$ | $7/2$ | $\gamma_r\gamma_s$ |
| $(\nabla_jF_{rs})\psi$, $F_{rs}\nabla_j\psi$ | $9/2$ | $\gamma_j\gamma_r\gamma_s$ |
| $\psi\psi\psi$ | $9/2$ | $(\psi^T C G\psi)G\psi$ for all sixteen ordered blades $G$ |

Include each mass monomial that keeps the weight at most $9/2$.
A derivative on a test profile is obtained by assigning that
derivative to the profile slot and lowering the field order by one,
retaining the gamma and vector index. A free current index has the
reflection character of an additional derivative. Total derivatives
give the divergences. Commuting derivatives on a single field adds
the curvature bracket, already listed. On a color singlet of degree
one the bracket is zero. The table is exhaustive by dimension,
fermion parity and the independent reflection characters of the
sixteen Clifford blades. For three spinors use the nondegenerate
$C$ to expand the first two positions in $CG$ and the last-to-output
map in blades. Reflection requires the two blades to be the same.
Take the alternating projection on all three combined slots. In
particular one cannot assume spin symmetry for a mixed torus tensor.

For explicit columns first average the signed axes over permutations
within equal extents and apply the color projection. On a cubic with
bracket tensor $f$ or symmetric tensor $d$ the resulting spin entries
before averaging are

$$
 (CG)_{ij}G_{uk}\ \pm (CG)_{ik}G_{uj}+(CG)_{jk}G_{ui}.
$$

These are array entries in the spin frame, with output $u$. Use plus
and unordered triples with repetition for $f$, minus and strictly
increasing triples for $d$. Transposition gives
$G^TC=(-1)^{l(l+1)/2}CG$ at length $l$, hence lengths $1,2$ for
$f$ and $0,3,4$ for $d$. For other colors take all combined triples
in increasing order and the full signed permutation sum. This gives
the Fierz relations as ordinary column dependencies. Internal pair
contacts have zero color contraction for $f,d$ by antisymmetry and
absence of an invariant single slot. Mixed contacts must be kept.

For each actual axial rotation use the character from [index](index.md).
With chirality signs $\epsilon_i=\pm1$ multiply each input spin
component by $e^{i\epsilon_i\alpha}$ in its block and the output
constraint by $e^{i\epsilon_u\alpha}$ for a current in that block.
Add spurion phases. Kill entries of nontrivial total character for
an invariant equation, or match the character of its specified
breaking. Apply this test to **linear combinations** of the columns.
Thus on a single simple orbit with cyclic order $m_R$ the forbidden
rows of the cubic have
$\epsilon_i+\epsilon_j+\epsilon_k+\epsilon_u\ne0\bmod m_R$.
For $m_R=2,4$ all nonzero bracket entries survive. For $m_R\ge6$
only sum zero survives. At order two the plane itself is a possible
relevant term. At order at least four only its mass descendant has
the needed transformation. Keep the other plane in the explicit
wrong-charge defect. A sector with an axial phase has the same
covariant source law with that phase and cannot be treated as an
invariant vacuum.

For clarity the relation columns for a simple ideal are as follows.
Call the two derivative positions $A_{j,p},B_{j,p}$ in table order,
$p$ an increasing plane, and the vector cubic $O_k$ for $G=\gamma_k$.
First divide by total derivatives, so $B=-A$. The remaining relations are

$$
 \sum_{\substack{j\in t\\\mathrm{triple\ axes}}}A_{j,t\setminus j}=0,\quad
 \sum_{\substack{1\le j\le4\\\mathrm{axes}}}
 (-1)^{\mathbf1_{j\in p}}B_{j,p}=0,\quad
 \sum_{\substack{1\le j\le4,\ j\ne k\\\mathrm{axes}}}
 A_{j,\{j,k\}}=\kappa O_k .
$$

They are Bianchi, the Dirac equation and the gauge equation respectively.
Here $\kappa$ is the nonzero coefficient in the canonical gauge equation
in the specified field units. Its value rescales the cubic column and
does not enter the rank. For a central factor the last right side is
zero. For mixed pairs place each equation at its actual factor and use
the listed multiplier colors. For the degree-one central rows the
additional columns are the ordinary derivatives of the free Dirac
equation through two derivatives, and the total derivatives of the
lower rows. For a mass use the mass term also in that Dirac equation.
This is the complete list of equation multipliers by the remaining
weight and reflection characters. The algebraic Bianchi and Clifford
relations can be imposed immediately. Equation and total derivative
columns remain separate for local contacts. The quotient by all of
them lists potential independent breaking classes only. To select a
basis for specified input matrices, row-reduce the forbidden entries,
multiply the full columns by that nullspace basis, and take the first
independent columns after the projected relations, in table order.
This prescription works even when every projection vanishes.

## Exact ranks and the cubic box

For one simple metric the ranks below use all axis signs, without a
mass. The final two columns give the bracket quotient after divergences
and equations for $m_R=4$ and $m_R\ge6$ respectively. At order two add
the relevant plane channels separately. The $d$ column, where present
and permitted by color symmetry, contributes one further marginal
class. The gauge equation contains the bracket only.

| Shape | Planes | Each derivative | Bracket, order 4 | Bracket, order at least 6 | Relations | Quotient 4 | Quotient at least 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1+1+1+1$ | 6 | 24 | 5 | 3 | 13 | 16 | 14 |
| $2+1+1$ | 4 | 14 | 3 | 2 | 9 | 8 | 7 |
| $2+2$ | 3 | 8 | 2 | 1 | 6 | 4 | 3 |
| $3+1$ | 2 | 6 | 1 | 1 | 5 | 2 | 2 |
| $4$ | 1 | 2 | 0 | 0 | 2 | 0 | 0 |

[Exact elimination](../checks/channels.py) forms the columns above.
In particular on equal sides the two vector-spinors are
$\gamma(F)\gamma_\mu\psi$ and
$\sum_{\substack{1\le\nu\le4\\\mathrm{axes}}} F_{\mu\nu}\gamma_\nu\psi$,
with the color metric understood. Their divergences span the two
$F\nabla\psi$ positions by the single and triple blades. The alternating
$(\nabla F)\psi$ position is Bianchi, leaving the gauge equation
position. The $f$ cubic vanishes in this invariant space even at
order four. The $d$ tensor survives the spin projection and must be
exhibited before applying any further symmetry. The vanishing of a
class in this quotient alone does not prove a quantum Ward identity.

## Order two and neutral constituents

In an order-two physical sum (for example with the index-two
flux of $PSU(3)$), every odd input has the required parity.
In the bracket column each nonzero entry already has charge
divisible by four. The two derivative columns flip chirality,
so no new entry occurs there. A relevant plane now has
allowed character. Its derivative with vector position $j$
and the required gamma is exactly $A_{j,p}+B_{j,p}$.
It contributes no new marginal relation. The dimensions for
the bracket and metric sector are therefore as follows.
The relevant and marginal columns are separate.

| Shape | Marginal quotient at order two | Additional planes | Central one-slot ranks at derivative orders 0,1,2,3 | Mixed cubic before axial tests | Mixed cubic with independent central circle |
|---|---:|---:|---|---:|---:|
| $1+1+1+1$ | 16 | 6 | 1,4,10,20 | 6 | 4 |
| $2+1+1$ | 8 | 4 | 1,3,6,11 | 5 | 3 |
| $2+2$ | 4 | 3 | 1,2,3,6 | 4 | 2 |
| $3+1$ | 2 | 2 | 1,2,3,5 | 4 | 2 |
| $4$ | 0 | 1 | 1,1,1,2 | 3 | 1 |

The one-slot entries are per free color before the axial and
component projections. Order the commuting derivative positions
increasingly with repetitions and use the same gamma word.
For a permutation, sorting its image has sign equal to the parity
of the strict inversions. Different sorted monomials are independent
by their momentum polynomials. Each orbit contributes one if
its stabilizer preserves sign and zero otherwise. This gives
the indicated ranks by orbit addition. With an independent
central circle only odd derivative orders flip chirality.
The ranks of the subspaces from the free Dirac equation at
orders $1,2,3$ are the preceding unprojected ranks at $0,1,2$
before charge restriction. Right multiplication by the
Dirac symbol is injective on polynomials by squaring it,
and equivariance permits averaging the preimage. Every
positive-order term is also an ordinary divergence by
factoring out a derivative before averaging. The order-zero
term must still pass the actual parity and charge tests.

For the mixed cubic take the two simple colors contracted with
their metric and one fixed central input. Place the two
identical simple slots first. Antisymmetry keeps exactly
$CG$ alternating, so $G$ has length $0,3,4$. The tensors
$(CG)_{ij}G_{uk}$ are independent before coordinate projection
by orthogonality on the first pair. A blade changes sign
twice on sorting the two copies. Thus lengths zero and four
give one each and the triples give the number of distinct
extent classes by their omitted axis. This calculation is per
chosen central slot and simple metric. For central output
the independent central circle requires
$\epsilon_k+\epsilon_u=0$, hence just the triples. Their
simple pair has opposite chiralities, so all simple axial
orders pass. Simple output with a single unmatched central
field fails the separate central sign. In the balanced
mixed sector the gauge equation for the simple color has
a simple adjoint slot, not a central one. It supplies no
relation on this mixed invariant. The central gauge equation
has no commutator source. The free and simple Dirac equations
introduce no derivative-free cubic at this weight.

For a purely central cubic, group the three color labels
as equal, two equal, or all distinct in an orthonormal
basis. For a fixed multiset the corresponding spin
construction is respectively the alternating column of
the first table, the mixed construction above, or the full
sixteen blades before the axis projection. With all labels
distinct, the color order resolves every permutation
without imposing another spin relation. These statements
describe the space before the remaining flavor symmetries.
For a central vector input with a central curvature, use
the metric-free tensor product of the corresponding color
spaces, then impose the actual linear symmetries. In the
derivative sector take the same three relation families
with right side zero in the third. In particular independent
central slots cannot be discarded by using the simple
bracket equation. For any prescribed finite component
action take the nullspace of its generator differences
on these columns and on the relations. For continuous
orthogonal flavor changes commuting with the represented
group also impose the infinitesimal generator equations
and a representative of each component. Equivalently
average over this compact symmetry group. Averaging commutes
with taking the quotient because a lift of an invariant
class averages to a lift of that class. Use the same operation
on the spurions when a mass is present. For $d=0$ every
spinor column is empty.

[The exact rank test](../checks/channels.py) includes the
order-two character test, the signed central jet projection
and both mixed ranks for all five shapes. No assumption of
a continuous chiral symmetry on an interacting simple
factor entered these counts.

