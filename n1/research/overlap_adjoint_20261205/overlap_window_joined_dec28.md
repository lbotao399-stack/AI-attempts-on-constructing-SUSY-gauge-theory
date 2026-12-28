# Two measured letters beside the opposite fine pair on one gauge history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **cf5110f5c6ba0d202bf1051cc2d66f34d51342f2**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Comparison (1) and (5)](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.
* [Isometry §§1–2](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Odd §§1–3](overlap_window_odd_dec28.md)
  **bece035261b49dfe6869f1fc7a34ea21c4510a37**.
* [Product (1)–(9)](overlap_window_product_dec28.md)
  **4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264**.
* [Thread §§1–3](overlap_window_thread_dec28.md)
  **9dd6cd74c44df61fbc8a841018c1d9833b64a798**.
* [Pin (1)–(3)](overlap_window_pin_dec28.md)
  **2086c159a64fd006823f4f9ff6baa161dc4a0755**.
* [Four §§1–3](overlap_window_four_dec28.md)
  **839ce6f9d79c714bc84074e225c212b7f32f2648**.
* [Startup (1)](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Inherited (2)–(3)](overlap_occupied_inherited_dec24.md)
  **69098102f891afa35f8f070a4ebdbe44ab4218f6**.
* [Components §§1–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Local §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Linear §§2–4](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.

## 1. Joint word and three labels

We prove estimates needed for the second line of
Comparison (5). Retain all gauge draws of the original
substitution on the *same* density, including shared
tree choices, signs and repairs. Fix one chirality
$\sigma$. Track two odd measured indices of this
chirality, denoted $1,2$, and the single opposite
charge label $m$ of the insertion
$$
             q_N\sum_{x\text{ fine}} Z_{-\sigma}(x;N) .            \tag{1}
$$
Use the ordered complete lines of Four §1 at the
microscopic level, including their sign and the sum
over the three colors. The pair is present on every
fine site, without any good mask. The sign on the
other two letters will be restored at the retained
output. For each odd index we first allow separately
the original product and the product of Product (3).
The factor $M_t$ of Product (8) will be applied at $t$.
The fixed index of a measured letter includes all its
spin and color choices, and its root at the current
level is also kept. The two roots may coincide.

We describe the exact bookkeeping because errors in
the single-letter estimate need not have small products
on each draw. Use odd sources for $1,2$ in their
fixed order and one commuting square-zero variable
for $m$. Use additional external coordinate indices or
separate formal variables at possible sites, killing
all products that repeat a label even with different
positions. The retained coefficient for two odd
sources multiplying raw slots is $-X_1X_2$ by
Connected §1. Change back once to the ordered
source polynomial. A pair entering as one even term
has its declared order in (1). All reordering below
acts on **full even factors** including their sources,
with the permutation of odd sources always retained.

We maintain the following representation.

* There can be raw *singleton* terms acting on the
  left of the entire evaluated ket. The exponential
  of their sum uses the actual $X_j$ at the current
  level. They anticommute as bare operators before
  including their source variables. Initially these
  are the two free columns. At the first integration
  put (1) also on the left, as its own raw pair.
* Other terms with labels are increments of the
  regular exponent or of one exceptional packing
  entry, with the actual tests of Startup (1).
  A term can carry any nonempty subset of labels
  consistent with charge and parity. In particular
  a term carrying just one odd label can be a sum
  of a raw and an ordinary increment, as in Odd §1.
  Use the original reference evaluation and all
  unmarked entries. In a joint term we retain even
  a degree-zero tensor on its attached supports.
  This last possibility arises only with all three
  labels, by charge modulo four.

To make a step, multiply the free indices by their
measured matrices on that step. In any term already
carrying both, use both matrices on that **one**
occurrence. Attach the reads of a matrix to the
occurrence carrying its index as in Odd §1 and
Thread §2. In a packing the old disjointness and
negative tests apply on the old supports. Two
occurrences meeting only through extra reads can
both occur. Enlarge them for joining. Products in
the coefficient algebra give precisely this rule
by multilinearity in the two free indices.
The matrices for two choices on a common draw
depend on the same gauge variables.

For a raw singleton, designate the portion to be
moved by Product (2) as prescribed in Product §§2
and 4. Its measured coefficient has the form
$H A_j X_{j+1}$ with $H$ a constant spin matrix.
Put all such portions first among the raw entries.
The other newly integrated raw terms use the third
list of Birth §2 **before** projected increments and
packing terms. The order change among raw terms
is valid by the anticommutation rule above.
Do not commute a raw slot through an evaluated
excitation. Now Product (2) holds on every remaining
ket. Thus the designated factors become the exponential
of the corresponding $H X_j$ on the left, outside
the integration. Perform the exact labelled step
on everything else. In particular all sends to
and from the third list, and all branches of an
intersecting exceptional term, are included.

This proves the representation at the next level.
For example in Product (3), before normalizing, the
moved term is $X_j$ and the other part of the
singleton is $Y_j$. After normalizing the moved
term is $D_j^{-1} X_j$. Its split into $X_j$ and
$(D_j^{-1}-1)X_j$ is exact even beside the other
labels. The second coefficient equals
$-D_j^{-1}P_jY_j$ and belongs to the raw part of
the new error. The ordinary part is $D_j^{-1}Y_j$.
In (7) there the same operation splits off $H_j X_j$
from $H_{j+1}X_j$ by adding the opposite raw term
to the error. These are identities of the raw
exponential in the given order, since a repeated
label is zero. They require no change of any
coefficient with several labels. A moved raw
factor does multiply the entire output, including
every remaining incident insertion. Failure to
keep this multiplication would change the joint
observable.

At level $t$ contract the two choice indices
independently with the signed difference of
the original product and the comparison, including
$M_t$ on each comparison occurrence. This acts
on raw and ordinary singletons and on each joint
coefficient. It is valid before the remaining
steps since a product carrying a given set is
multilinear in its distinct free labels. In
particular the contribution already carrying
both labels is a sum of four possible assignments.
We have no right to replace that contribution by
the product of two small singleton differences.
Below $t$ every measured matrix is the original
$A_j$. The singleton terms admit exactly the
signed splitting of Product §4. At and below $r$
send the whole remaining singleton into the
ordinary step as in Odd §1.

## 2. The norms and one-step estimates

Keep one entry for each nonempty set of labels,
including a given choice for each measured label
above $t$. For a set with a measured label take
the first such root as anchor. Use Local §1 with
input support exponent two, taking a supremum over
that anchor **after summing over every other
measured root**. The support contains both roots
when present. Include the ordinary increments,
exceptional entries and the raw alternatives of
the singleton, using the sum of their costs.
Where a singleton is split into moved and newly
integrated terms, use the sum of the split costs
as well. Thus (9) of Product applies also to this
cost, by its proof for $1-M_t H_j$ and $F_j$
separately. Use the factors $1/h$ per odd index
on both sides, increasing fixed constants for any
change of convention on (1). The norm for $m$
alone is the supremum of the charged costs per
anchor after summing its fine positions as in
Pin §1. Denote these quantities by $D_j(I)$,
where $I$ is the label set (the matrix $D_j$
in Product carries no such argument).

For sufficiently large fixed $L$, then $h$, delay
and side, one can take $\eta=1/32$. The following
bounds are uniform in the remaining depth.
For $j+1\to j$ use **either** of the two allowed
matrices on each free index with its wave and
normalization. The one-time change at $t$ has a
separate bounded cost. For subsets of size at
least two containing a measured label,
$$
 \begin{aligned}
    D_j(I)&\le \lambda(I) D_{j+1}(I)
       +p_j\sum_{\substack{\mathcal P\ {\rm partition\ of}\ I\\
                                     |\mathcal P|\ge 2}}
             \prod_{B\in\mathcal P} D_{j+1}(B),\\
   \lambda(I)&=
    \begin{cases}
        L^\eta&\text{one measured index},\\
        L^{-1+\eta}&\text{two measured indices}.
    \end{cases}                                                    \tag{2}
 \end{aligned}
$$
The scale polynomial $p_j$ can increase by fixed
powers as in Odd §1. The initial costs of the joint
increments are zero. Moreover
$$
                 D_j(\{m\})\le C L^{-j}/(1+j)                       \tag{3}
$$
by Pin (1)–(3), including on this same representation
of the unmarked input. The initial profile in (1)
is constant, so the sum over descendants at every
anchor is exactly the one in Pin. There is no
one-label scalar for this charge.

### Proof of (2), linear terms

Fix the input occurrence with all labels of $I$,
including its one or two measured positions. First
omit the explicit sampling coefficients, leaving
the path matrices before averaging. Their values
are bounded by a constant fixed before $L,h$ on the
principal chart, including both $D_j^{-1}$ and the
wave factor by Product (5). The positive normalized
derivatives and all changes of tests satisfy the
bounds in Odd §§1–2, with at most two added reads.
Every nonprincipal term costs $o_{L,h}(1)$ times
the norm of the occurrence by the same linear
rooting calculation. Both free indices transform
at their own roots. Retain them in the tensor on
a common lift when short, or with their original
signed paths and predicates when long.

For a principal occurrence of degree $d$ the
bound of Inherited (3) before counting roots is
$$
                   C_A e^{C A n/L}(C_A L^{-3/2})^d
$$
on the leading terms, with $n$ the old cover and
$A$ a fixed output exponent. Derivative errors
tending to zero may be absorbed after choosing
delay. With just one measured index the occurrence
is odd. A factor $C L^{-3/2}$ is therefore always
available. With two measured indices we use only
$C$, **including for a scalar**. For precision,
on a short scalar with a nonzero constant term or
open color there is no Hessian cancellation used
here. Work in the original trivialization,
including the second free index. Use Inherited
§2 just below (3) at fixed noise, before
averaging. Each first sensitivity costs $C$
plus its vanishing error. For a derivative on
the whole input array all six first sensitivities
can enter together without a dimension factor.
Higher sensitivities and differentiated densities
have only the error bound there. Integrate these
bounds with the stated spare exponent. This
proves the required order-one estimate without
using the shorter transported chart in Local or
subtracting any jet.
On long input take the spare exponential in
$n$ as in Linear §2. Use the enlarged support
and retain this scalar as a regular coefficient
with its original predicate. There is no extraction
of a possibly non-invariant constant with free
color indices. The small-activity estimates of
Local §2 above its principal occurrence calculation
do not use the short scalar cancellation.

There is no distance factor for two far-apart
measured sites in this estimate. To check this,
the coarse anchor differs from the parent of the
first site by bounded distance. The second labeled
site belongs to the old support, so its new read
is added there with a bounded number of extra
cover blocks. The old moment and derivative
norms keep their anchor at the first site.
A derivative of an added matrix at the other
site can cost a fixed polynomial in $1+b$ and
$1+n$, but has the small normalized derivative
factor there. The spare exponential absorbs
the $n$ polynomial. The same applies to a
lost end constant in a differentiated kernel.
There is no such polynomial on the undifferentiated
matrices. The factors in the deterministic
response bound on directions at the input are
unchanged up to fixed constants for the bounded
anchor shift.

Finally put in the explicit probability weights
$w_j(y,x)$ of the four centered boxes, including
their translates on the torus. Lift signs are
kept on the measured indices. The two sums of
these **positive majorants** are
$$
       \sum_x w_j(y,x)=1,\qquad \sum_y w_j(y,x)=L^{-4} .
$$
The second follows from the partition at fixed
offset and order in Isometry §2. There is also
a factor $L^{3/2}$ per measured index. With one
index, fixing $y$ therefore cancels the
$L^{-3/2}$ open gain. With two indices, for
input costs $c(x,x')$ summed over other data,
the exact count needed is bounded by
$$
 \begin{aligned}
   \sup_y\sum_{y'}\sum_{x,x'} L^3
         w_j(y,x) w_j(y',x')c(x,x')
       &\le L^{-1}\sup_x\sum_{x'} c(x,x') .
 \end{aligned}                                                       \tag{4}
$$
All path choices are summed after estimating the
common-draw coefficient. This count also includes
$x=x'$ or $y=y'$. For example two identical good
tests multiply to that same test, and (4) simply
bounds it by one. There is no change of the gauge
law at equal roots. Choose $L$ to absorb the
fixed constants into $L^\eta$ with slack and
take the small errors below that slack. These
are the linear multipliers of (2).

### Nonlinear terms

Apply Connected (3) with distinct labels on the
three input types, using the third list on a new
raw insertion exactly as in Four §2. In detail,
at a term that joins at least two marked occurrences
root the connected estimate at the one carrying
the first measured label. Take its full sum
over the other free positions that it already
carries and over any input anchor in the support
of the measured row at the prescribed output
site. The row is a fixed sum at fixed $L$.
For every other occurrence use the hit bound
of Local §2. A hit at a given site of a support
of cover $n$ restricts its anchor to distance
$C_L(1+b)(1+n)$ before any extra attached
lengths. The count of such anchors is polynomial,
and any second position is summed in that
occurrence's norm. A hit through an attached
length has its own spare exponential. In
particular any measured position not fixed
on output is summed through the corresponding
column weights in (4) or at the cost of a fixed
constant at this ratio. A fine pair has the
per-anchor bound (3). The old exponent two
has the spare unit used in Connected §3.
A change of anchor costs fixed polynomials in
the cover, displacement, degree and attached
lengths before the same spare exponents and
end gains. Thus these estimates have only the
allowed $p_j$ loss without a total-volume factor.

For a packing replacement retain its old supplying
tests including any repeated hit, as in Odd §1.
There is one common third list for a fixed
selection of newly integrated raw terms. Equal
ordered raw coordinates vanish. Distinct list
targets have the fixed send bound of Birth §2.
At a failure the fixed number of extra marked
factors can use the same compulsory flag gain.
There is no requirement of a separate gain for
each label. The exponentiation and reassembly
of the other lists proceed in the square-zero
algebra with the order of §1. Take arbitrarily
small independent radii for the participating
increments and cancel their product in the
multilinear estimate of Connected. A full
three-label scalar is already of maximal degree
in the labels and never appears in these
nonlinear terms. This proves (2) for all
allowed intersections. The split of a raw
singleton only changes which alternatives
are to be integrated and all those costs are
included.

The proof gives an estimate before the last bra.
In particular it has not replaced a connected
three-label coefficient by an average over
independent auxiliary histories.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
