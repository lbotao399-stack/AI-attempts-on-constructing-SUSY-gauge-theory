# Odd Wilson observables around the thermal circle

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at B08.5, D02, B09 and D10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. The two separated supports

Use the cylinder, $M,L_1,Z_1,p=2M$ and the two physical cuts of
[passage (1)–(5)](wilson_cylinder_passage_dec22.md).
Use $x$ for the long spatial coordinate. A slab comprises a fixed
finite interval in $x$ and any part of the remaining three circles,
including temporal windings. Use two gauge-invariant polynomials
$A,B$ in links, their conjugates and original Majorana variables
on such slabs. Each is odd in fermions and even under multiplication
of **all** temporal links on one physical time cut by the central
$-1$ of $SU(2)$. For gauge-invariant polynomials the choice of cut
is immaterial by a central rotation of the intervening sites.
Use the physical time trace and let $B_x$ translate $B$ by $x$.
For $0<\delta<1/2$ and
$I=\{x:\delta L_1\le x\le(1-\delta)L_1\}$ in one period, we prove
$$
 \boxed{\displaystyle
    \lim_{L_1\to\infty}
    \frac{1}{|I|}\sum_{\substack{x\in I\\\mathrm{translations}}}
            \left|\frac{I^{\rm phys}[A B_x]}{Z_1}\right|=0 .}       \tag{1}
$$
Here $I^{\rm phys}$ denotes the original undivided signed integral.
All transverse periods are fixed for (1). No clustering or unique
ground state is assumed.

## 2. Static slots at the initial cut

Expand each polynomial on all of its temporal bonds in irreducible
matrix entries. Resolve its gauge invariance by averaging over the
site actions, separately for each slab. Each time cut of each
polynomial carries a tensor $R$ of the irreducibles on the cut,
with **even** sum of doubled spins. Indeed changing that cut by
the center multiplies this component by the parity of the sum.
Keep the spin signs of the original gauge and gluino words.
Use [the temporal Haar rule §2](wilson_static_forest_dec20.md).
A bond matrix is integrated as the joint Gauss projection for its
two end indices on the kinetic cut. The two convolutions on that cut
are the two factors $V$ of passage §1. The averaged spatial coefficients
on a slice give intertwiners between the two incident lists. In these
statements reverse orientations use the dual representation. The same
calculation applies to a matrix occurring once on every transition of
the thermal circle, with the initial and final slot traced.

We need to remove the slots at **one** kinetic cut without any
string between slabs. Choose a connected rectangular box of spatial
sites covering the slots of the first slab on that cut, with at least
two sites in each direction. It may contain the complete short
spatial circles. Let $E$ contain its internal bonds and let $P_j$
be the projection of passage (3) on $E$. On all gauge links in
$E$ and the static tensor $R$ there are finitely many local
intertwiners $J_i$ into the space of just these gauge links, with
$$
                 \sum_{i\ \mathrm{maps}} J_i^\dagger J_i
                                  =P_j\otimes1_R .                  \tag{2}
$$
They act trivially on the Fock space. To construct them decompose
the finite range on the right into irreducibles of the site groups.
For any copy with doubled labels $a_v$ at the vertices the sum of
these labels is even. Each bond gives equal parity at its ends,
and the static sum is even. Pair the odd vertices by paths in the
box and take their edge multiplicities modulo two, say $b_e$.
Give the output gauge bonds labels $H+b_e$, where $H$ is even
and exceeds $2+\max_v a_v$. Every vertex has at least three
incident internal bonds. The combined incident labels and $a_v$
have even sum and none exceeds the sum of the others. Successive
$SU(2)$ tensor products therefore contain a singlet with this
extra label. Equivalently the incident ends contain $a_v$.
The Peter–Weyl ends are independent at the two ends of each bond,
so the output contains a copy of the whole desired representation.
Use an isometry of the selected input copy onto it, zero on the
orthogonal complement, as one $J_i$. Different maps need no
orthogonality of their outputs. This proves (2), with finite
link matrix units, also for a box crossing a spatial seam.

Apply (2) separately at the two slabs, with disjoint boxes. Replacing
the identity at this cut by the product of the two low projections
costs arbitrarily little in the normalized integral, uniformly in
the separation for large $L_1$. Indeed the complementary projection
is a first-failure sum. Apply passage (3) or its adjoint to the
incident half step. Apply passage (1),(2) and Schatten Hölder to
the other $2M-1$ half steps and use operator norms for the slice
insertions. The latter norms are bounded by the full coherent
calculation below. All slot dimensions are fixed. Choose $j$
before expanding the two finite sums in (2). By cyclic trace
each term now starts and ends on **neutral** kinetic space, with
the two local maps on one side and their adjoints on the other.
These maps are even. The scalar equals the trace with the original
projections up to the stated error.

## 3. Preserving the products of rows

On a slice with both slabs occupied use the ordered, joint coherent
map of [balanced rows §§1–2](wilson_joint_odd_blocks_dec14.md).
Between the two halves $W,W^\dagger$, each lower entry gives
a row of $B_m^{-1/2}c$ and each upper entry a row of its adjoint
with the original $\epsilon$ matrix. First stably put the lower
entries to the left, keeping the full permutation sign. This is
the exact joint formula, including all coincident contacts. Its
norm for a fixed word is bounded independently of $L_1$ by the
one-body bound. Truncate the convergent series for $B_m^{-1/2}$
in passage §2 at a fixed degree. By the canonical anticommutation
relations and a telescoping product this costs an arbitrarily small
operator error. Each truncated row is a finite covariant polynomial
supported within that degree of its initial site.

The two enlarged slabs are now disjoint for all $x\in I$ at large
$L_1$. The truncated products can be reordered into two factors
by graded commutation without **any** contraction across the slabs.
The discarded cross contacts were included in the original joint
formula and are paid by the preceding norm error. Every intralocal
order and sign is retained. Split into finitely many terms of
definite slice parities. Site averaging on the two slabs uses
disjoint site groups, so the factors separately intertwine their
own static lists. Equivalently the averaging matrices at each
time slice are contracted with the incident temporal matrix ends.
No insertion or truncation has changed the remaining half steps.
There are $2M$ half steps in each term, and all the operator errors
are bounded after division by $Z_1$ by (1),(2) of passage.

## 4. Collapse to one time

Consider one of these finite traces. Move the two local factors
on its left end to the right through the first half step. For
the first map use (5) of passage with the other slots as spectators,
then for the second use it with the changed slots of the first as
spectators. More explicitly, for maps $A_i:S_i\to R_i$ on the two
supports, and either choice of half step $H$, the two replacements are
$$
 \begin{aligned}
 A_1 A_2 H_{S_1 S_2}
        &\longmapsto A_1 H_{S_1 R_2} A'_2\\
        &\longmapsto H_{R_1 R_2} A'_1 A'_2 .
 \end{aligned}                                                       \tag{3}
$$
The first error has Schatten $p$ norm at most
$\|A_1\|\eta_2 Z_1^{1/p}$ and the second at most
$\eta_1\|A'_2\| Z_1^{1/p}$. Choose $\eta_2$ first, then $\eta_1$.
All other factors in the trace have a common bound in their
respective norms after extracting $Z_1^{1/p}$ per half step.

At the start $R_1,R_2$ are trivial by (2). Multiply the passed
operators by the existing operators at the next node, commuting
only across disjoint slabs with graded signs. The combined maps
again have trivial output slots. Repeat (3) through all $2M$
half steps, choosing each successive error after the previous
approximants have been fixed. The number of steps and terms is
finite. The operator norms and enlarged supports can grow with
the accuracy and transverse data, and are independent of the
separation and of sufficiently large $L_1$. Thus for every
$\eta>0$ the integral in (1), before taking modulus, is within
$\eta$ of a finite sum of expressions
$$
        \operatorname{Tr}(\rho\, D F_x),\qquad
                   \rho=T_1^M/Z_1                                      \tag{4}
$$
on the physical neutral space. The scalar coefficients, including
all permutations, are independent of $x$ in the translated interval.
Both $D$ and $F$ are bounded local odd operators on the full
gauge and Fock space preserving singlets. Each $F_x$ is the same
translate because the passage construction can be made before
restriction and acts trivially on spectators. The initial cut
adjoints were included in the two final factors.

Partition $I$ into a bounded number of classes in which the enlarged
supports of the $F_x$ are disjoint, by coloring their intersection
graph. In a class $J$ choose any complex phases $\alpha_x$ and put
$Y=\sum_{x\in J\ {\rm translations}}\alpha_x F_x$. Then
$$
    \|Y\|^2\le\|\{Y^\dagger,Y\}\|\le2|J|\|F\|^2 .
$$
Indeed the bosonic parts commute across disjoint supports and the
odd fermion parts anticommute. Choose the phases to take absolute
values of the traces in (4). Their sum over $J$ is at most
$\|D\|\sqrt{2|J|}\|F\|$ since $\operatorname{Tr}\rho=1$.
Divide by $|I|$, take the long limit and then send $\eta$ to zero.
This proves (1), including insertions on all thermal transitions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
