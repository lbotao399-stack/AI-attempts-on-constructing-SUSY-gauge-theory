# Reflected Wilson matrices and a bound on a separated odd source

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D04–D08, D10 and D12.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [physical action and rows](wilson_radial_target_dec23.md)
and [limit (1)–(2)](wilson_radial_limits_dec23.md)
through **6816370f82d8b7b893ca2fa27d03366873122e30**.

## 1. The reflected algebra of tests

A positive word uses a finite graph, anchors and smooth joint
test supported with all points and segments in $t\ge\tau$
for some fixed $\tau>0$, in one compact box. Include either
parity, complex components of the ordered products, their
gauge-invariant contractions and bounded functions of the
fixed graph products. Use the prescribed equation correction
on that word. Take finite linear combinations, permitting
different graphs and independent profiles on different words.
For the union graph use every shared interval once as in
[geometry §1](wilson_radial_geometry_dec23.md).
At finite spacing the single-hop equations and contractions
stay in the positive half eventually. For example an order
of the self-contraction removes two equations and supplies
a kernel $D_W C^{-1}$ of range one. A compact support at
distance $\tau$ leaves room for both the original spatial
discretization errors and these hops.

Use the antilinear order reversal $\Theta$ with the actual
link reflection $t\mapsto1-t$ in time indices and matrix
$S=-C\gamma_0$ on the Majorana components, from
[reflection §2](../continuum_20261123/wilson_majorana_reflection.md)
and [the coherent adjoint §2](signed_pressure_dec12_inputs/source_transfer_theorem.md),
blob **75324f1cb1179284b54652d2eb2dc8f16e2087a5**.
Only the spin identity is used from the open-slab discussion.
On links reflect the oriented path, invert reversed links
and complex conjugate the reading. Denote the full spin and
signed site permutation by $S r_\theta$. For
$D=D_W(m)$, Hermitian gamma matrices and the real covariant
shifts give
$$
 \overline D(U^\theta) S r_\theta=S r_\theta D(U),
       \qquad S C^{-1} S^T=-\overline{C^{-1}} .                      \tag{1}
$$
Indeed $\overline{\gamma_\nu}=-C\gamma_\nu C^{-1}$, so
$\overline{\gamma_\nu}S=S\gamma_\nu$ in space and
$\overline{\gamma_0}S=-S\gamma_0$ in time, where the
difference changes sign. The sum of forward and backward
hops is unchanged. Also $S^T=S$, $S C^{-1} S=C$
and $\overline{C^{-1}}=C^T=-C$.

Consequently the reversed ordered pair of reflected equations
has the conjugate contraction: the second minus in (1)
cancels the reversal of the skew kernel. This holds on
every internal pair by the signed disjoint-pair expansion.
The same applies to the mixed contact in the limit. The
contraction of equations in **different** reflected halves
is exactly zero for sufficiently small $a$ by range one.
Thus correcting each half separately gives the same product
as the joint correction there, including terms with both
internal and cross pairings. Odd permutations are made
before taking the expectation. In particular at degree $2k$
the reversal of the ordered components contributes
$(-1)^{k(2k-1)}=(-1)^k$, precisely offset by the $k$
changes of the pair matrices in (1).

Reflected graph products use the actual reflected lattice
paths. Their ticks and rounding need not agree with a new
rounding at the opposite time. Within the reflected half
all exact subdivision and anchor identities are transported
together. The two halves occupy disjoint boxes separated in
time, so their isolated runs stay disjoint from one another.
All proofs of [series (1)–(4)](wilson_radial_series_dec23.md)
apply to their union: the signs of the runs can differ, and
no proximity arrow or mixed position connects the two halves.
In particular the absolute bounds apply even before control
of the sign of a reflected matrix. This uses the physical
ratio with the original thermal seam.

## 2. The exact limiting Gram matrix

Let $s(F)$ be the right hand side of limit (1) on a single
word, integrated against its graph function and extended
linearly. For a family $F_i$ as above,
$$
 \boxed{\displaystyle
   \lim \frac{I[(\Theta F_i) F_j]}{Z_1}
              =\overline{s(F_i)}\,s(F_j),\qquad
   \lim\frac{I[(\Theta F) F]}{Z_1}=|s(F)|^2 .}                       \tag{2}
$$
In fact a surviving mixed pair is on one diagonal and so
cannot connect the two halves. In ordinary field order
the skew pairing is a direct sum with the reflected block
first. Its Pfaffian factors with no block interchange.
If a block has odd size it cannot have a complete internal
matching. The gauge variables of distinct halves are
independent, and (1) gives complex conjugation for the first
block. This proves (2), including all coincident terms on
each side. For an arbitrary fixed finite matrix the absolute
error on its quadratic form is bounded by
$$
        C (a+B^8\sqrt\eta+\eta^3+e^{-cB/\beta})
                      \left(\sum_{i\ {\rm words}}|c_i|\right)^2
$$
for $F=\sum_{i\ {\rm words}}c_i F_i$, by (2) of limits.
This includes a lower bound with the negative of that error.
The limiting identity also holds for the exterior readings
of bounded total radius in those finite geometries, by
absolute convergence. Rotating a compact experiment gives
the same result for reflection in any affine hyperplane,
with its conjugated spin action. This assertion uses the
limiting covariance and does not assume lattice covariance
at nonlattice angles.

For terms with fixed matrix polynomials on the graph, (2)
also passes through independent smooth compact smearings
of rigid placements that preserve a common positive margin.
To justify this stronger assertion at finite cutoff, estimate
the observed entries themselves as extra monotone paths,
at most three per original segment with fixed representation
dimensions. Apply the strip bound with no designated lengths.
In the surplus placement proof put all these paths into the
fixed exceptional set, costing $C a^{-1}B^4$ sites in total.
This bounds each moment by a constant independent of the
private interval lengths and anchor coincidences: in the
two-cycle estimate geometry (1) is uniform and a mixed
pair is bounded using no suppression. No inverse graph
density is used. The count depends only on the fixed
numbers of original segments, representations, slots and
the compact box. Dominated convergence now applies to the
finite placement integrals. The ordinary-only position
remainder still uses its full integrated bounds. No such
uniform placement claim is made for arbitrary varying
bounded Borel graph tests.

## 3. The quotient and the failure of a particle test

Include the empty word. Its norm is one. The null space of
(2) is exactly $\{F:s(F)=0\}$. The map from the quotient to
$\mathbb C$ sending $[F]$ to $s(F)$ is a surjective isometry.
Positive time translations, spatial translations and rotations
in the positive region act by the identity since $s$ is
invariant. The forward semigroup is strongly continuous
and has generator zero. The identity gives the corresponding
vacuum representation of the connected Poincaré group, with
joint translation spectrum $\{0\}$. Every separated vacuum
matrix element between chronologically disjoint slabs
factors by the same argument as (2). This identifies the
quotient of these histories. Multiplication of coincident
Euclidean words need not descend to it. For instance a
centered fundamental trace around a simple polygon is null,
but its square has expectation one. Field contacts are
retained in (1) of limits even when the corresponding
separated state vanishes.

On this quotient every vector orthogonal to the vacuum
vanishes. There is no nonempty positive-energy spectrum to
which one could assign a physical mass gap. In particular
these limiting tests alone cannot exhibit the interacting
state required in the complete D08 and D12 problems.

## 4. A stronger exclusion for power rescalings

Consider the odd color singlet made from a single gluino at
$X$ transported to $Y$ and contracted there with a clover
in any one plane. Take $|X-Y|\ge d_0>0$, with both points
in a fixed compact positive region separated from time
zero. Allow compact sums of such words, using any coefficients
whose sum of absolute values is bounded by $C a^{-p}$
for some fixed $p$. This includes fixed powers from the
clover normalization, sampling, fixed finite differences
with this support, and either chirality. No plaquette is
inserted on the long middle part of the transport.

For two such lists the reflected pairing is bounded in
modulus by
$$
         C a^{-2p}\exp[-c d_0\eta/(a\beta)] .                        \tag{3}
$$
Indeed on the middle step of each ray a run of length at
least $d_0\eta/(4a)$ is separated from both endpoints for
all sufficiently small $a$. Monotonicity prevents any
second use on the same ray. A clover contributes only a
fixed number of bounded-degree entries on adjacent bonds.
The reflected graph is separated in time. Split the two
rays at these intervals and apply the simultaneous strip
bound of series §1 with the actual lengths, two site
fermions and the fixed number of additional matrices.
The powers of $a$ remain outside the bound. Since
$\eta/(a\beta)$ grows faster than $\log(1/a)$, (3) tends
to zero for **every** fixed $p$. The proof only needs a
single such long interval in each product. It gives no
bound of this strength when the clover and gluino approach
the same point. A local gluino–glue probe and the mixing
of its constituents are separate physical questions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
