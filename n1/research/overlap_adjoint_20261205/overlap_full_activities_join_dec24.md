# All Grassmann degrees and the actual joined labels

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [weights (1)–(7)](overlap_full_activities_weights_dec24.md)
and [domain (1)–(5)](overlap_full_activities_domain_dec24.md)
through **0d11abed66ef2dc1b5c48fd4f792a0ad573d6e4a**.
The goal is a product estimate in the incoming interaction
norm even when every current odd slot has been selected.

## 1. Wick terms as local choices

Use incoming and outgoing field radii $r,r'\ge1$ and the
same original tag radius $h$. Select a disjoint incoming
family and one monomial of each label, charging its coefficient
with $r$ for each of its field slots and $h$ for each tag.
Each field slot is distinct, since the incoming supports are
disjoint and the monomials are exterior. For every field slot
choose either its mean at one outgoing slot or a contraction
with one other field slot. Use [lift (1)](overlap_full_activities_lift_dec24.md)
in the incoming presentation, with the product gauge rotations
restored on the incoming ends if the link integration uses
tree frames. Include these local rotations in the matrix
entries. Read each entry by its actual connected expansion.
For an absolute majorant the new primitives are
$$
 \begin{array}{c|c}
 \mathrm{choice}&\mathrm{cost\ for\ one\ entry\ term}\\ \hline
 \mathrm{mean}&(r'/r)\,|M^i{}_j|\\
 \mathrm{contraction}&r^{-2}|H^{ij}|
 \end{array}                                                        \tag{1}
$$
where $i$ labels an incoming coordinate, $j$ an outgoing
coordinate for the mean and another incoming coordinate
for the skew inverse. Upper positions on the contraction
are the two field slots paired against the two coordinate
readings. Take the modulus of the indicated term, with
the original sign retained in the integral. The contractions
are unordered edges, given the increasing order of their
ends once. The absolute weighted root sum of these choices
is at most
$$
             300 D_0 C_0\,(r'/r+r^{-2})                             \tag{2}
$$
in the notation of weights §2. Indeed site-pair matrix
terms use at most $144$ coordinate pairs, and the support
includes both endpoints. Extend the support to all
substitution variables as there. Projection and frame
restoration do not increase the original block operator
bounds.

No additional factorial is needed. The full set of
edges, with their types, ordered ends where applicable
and term choices, determines the Wick matching and every
remaining linear term. Every incoming occurrence has
one incident choice. Repeated output slots give zero.
A sign is the exterior permutation sign of that word
and its pairs. Disconnected components have no contraction
between them and the total parity including tags in each
is even. Moving one whole component past another has sign
one. Thus the signed result factors over the components,
with the product in the original exterior algebra.
Dropping the endpoint restrictions in a **positive**
spanning-tree upper bound on collections of labels can
only increase that bound. In particular a naive factor
counting matchings at each order would count the same
choices twice. This use of (1) requires both a radius on
the incoming fields and summable spatial matrix entries.

## 2. The Gaussian split and the list of choices

For each hard three-vector let $p$ be its standard Gaussian
probability of $|\phi_e|\le R$. Take $R$ with $p\ge1/2$.
Use the exact decomposition of its probability measure
as $p$ times the sum of the normalized restriction to that
ball and the unnormalized restriction to $|\phi_e|>R$
divided by $p$. Incorporate the scalar power of $p$ as
in weights §1. This split is on independent integration
variables and does not differentiate a moving boundary.

The following are the primitive choices.

1. Select incoming labels with their monomial and omissions
   as above. Impose disjointness on their **incoming**
   supports and use (1) on the selected field slots.
   Put $D$ equal to the selected set of incoming positive
   terms omitted. Omit exactly the incoming face factors
   on the incoming $H(X)$ lists.
2. Select the outgoing faces $H$ in [center (1)](overlap_full_activities_center_dec24.md)
   and the large hard coordinates. Each selected face
   carries its $1-q_P$ and omits $q_P$ in the output.
   For that union of flags determine all outgoing deletions
   by center §3. These choices and all the incoming labels
   are retained even if isolated.
3. Keep the following factors whole. Take the mandatory
   factors of [rough §1](overlap_full_activities_rough_dec24.md)
   including the terms on $D$. Also keep whole all finite
   factors below whose variable supports meet a large
   coordinate or outgoing flag. Include all Haar factors
   using a large coordinate. This covers the hard support
   required by rough §1. Include a whole local compensation
   in lift (6) wherever its support sees a flag. Else it is
   one on the contributing tuples. No incoming face factor
   omitted in step 1 is used.
4. The finite factors are center (2), (4), the hard Haar
   ratios, remaining incoming face factors and the exponentials
   of the finite terms of weights (3). For every remaining
   such factor, select its deviation from one or use one.
   For every long term in weights (3) make this same
   expansion on all tuples. Keep all selected deviations
   as primitives with their actual signs.

For these rules fix deterministic support bounds, independent
of the tuple. Include the entire dependence on the membership
of faces in $H$ in the support tests. In particular treat
the finite neighborhoods in center §3 when asking if a
finite factor sees a flag. It suffices for all appearances
of a flag to use the ball of its prescribed omission radius
plus twice the largest finite dependency diameter. No
decision whether to keep a short factor whole uses the
outcome at another short factor. It uses only the declared
finite support, the large coordinates, the flags and the
incoming lists.

## 3. Factorization on the outgoing lattice

Enlarge the label of each large coordinate or flagged face
to include every possible mandatory finite factor it calls
for, with all of that factor's support. Do the same at
each deletion or skipped incoming face in an incoming
label. Identity terms at an omitted incoming face need no
integration. Every mandatory factor has at least one such
owner, including a possible incoming deletion. Count the
factor once, regardless of the number of owners. All owners
then belong to the same component. For instance two
different flags affecting the same omitted quadratic
piece share that piece's support. Add to a selected optional
factor all the sites at which an incompatible choice could
affect its use. A deterministic enlargement of the original
neighborhood size $D_0$ by finitely many such radii suffices.
For a long factor include the substituted support, without
forcing any other long factor. These augmentations have
size at most a fixed multiple per original site. No
iteration to the transitive closure of *unselected*
neighbors is needed.

Join exactly by intersection of these supports. Distinct
components have disjoint Gaussian and frame variables.
All incoming exclusion tests, multiple-use tests for
slots, and decisions to use a mandatory factor in place
of a selectable deviation are internal to one component.
An incoming label intersecting another before enlargement
still intersects it after projection. The projection may
join additional labels and in that case their original
compatibility is decided inside the component.
Conversely disjoint permitted components can be chosen
together. Their union prescribes the incoming family, the
Wick edges, $H$, the large set and all selected deviations.
Every unselected ordinary factor is then assigned one.
Every unselected Gaussian integrates to one against its
normalized good measure. This also applies when all sets
are empty.

Integrate on each component and carry its full union support,
outgoing list of flags and list of omitted outgoing terms.
The remaining outgoing $q_P$ and undeleted positive terms
are outside the gas exactly as in domain (2).
When a local bound needs an unflagged chord in center (1),
use the specified smooth extension on the unflagged faces
of that component which are needed for the bound. Multiplying
once per such face changes nothing in the sum. A disjoint
component cannot omit that face, and its $q_P$ enforces
the extension. Thus each output label can be evaluated on
the entire compact tuple of its own support. This operation
also supplies the bounds near the ends of the transition
intervals. It imposes no restriction on any allowed
configuration of the original measure.

Equations (1)–(3) of weights and (1)–(4) of center now
give exactly (2) of domain on the output. In particular
the selected higher interactions, conditional scalar
factor, frame integrals and all original sources are in
**the same** sum. These identities are finite combinatorics
for finitely many expansion terms. Passing to the full
series requires the bounds on the actual component
integrals and (5) of domain.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
