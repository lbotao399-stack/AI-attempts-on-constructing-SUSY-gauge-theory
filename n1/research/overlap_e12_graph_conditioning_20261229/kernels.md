# Kernel tails and mixed derivatives of the supported density

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

Use [Space](space.md) and the hypotheses there.
Work at a fixed word length and fixed $t,d$.
We give the precise uses of smoothness at the
massless point. All derivative orders in this note
are fixed integers.

## 1. Localizing entries only for the finite span estimate

For a fixed number of entries of $D,1-D$ or ordered
link derivatives of these entries keep the full
operator series of
[Locality §§1–2](../overlap_adjoint_20261205/marked_locality.md)
through orders $<k_0=\lceil y^2\rceil$. In the
normalization there the norm of the undifferentiated
tail is at most $512(1023/1024)^{k_0}$. For any fixed
number $j$ of ordered invariant derivatives the same
argument gives $C_j(1023/1024)^{k_0}$. Indeed put
independent complex increments in the defining order
on disks decreased by the number of increments,
allowing repeated bonds and changing Lie basis by
fixed constants. The common spectral bound and Cauchy
estimate apply. Each truncated entry reads a window
of radius at most $1+2k_0$. Use a bounded clipping
outside the admitted support for this estimate. The
clip does not change the value on the support. No sum
of absolute values of paths of a hopping expansion
is used.

After expanding all prescribed site and index sums,
the integral of a difference with one such tail is
bounded by $C a^{-B}e^{-c y^2}$. Indeed use
[Variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
with no events on each remaining bounded list of
specified coordinates. For one singular majorant
use [Singleton (1)](../overlap_adjoint_20261205/overlap_local_singleton_dec29.md)
instead. Finite traces of products of kernels can
be expanded since a fixed number of independent slot
sums is polynomial in $1/a$. These statements concern
the full output, before graph projection.

The enlarged windows are still $o(H)$ for $H$ of
[Passage §1](passage.md), and only a bounded number
of them occur per term. On the preserved interval
the truncated kernels no longer read the selected
bonds. Their use in Passage therefore gives the
claimed estimate with these entries. In
[Pivots](pivots.md) use the **exact** kernels and
their uniform bounds of every required order,
including any orders already present in the entries.
There is no derivative of a clip introduced here.

## 2. Multiple bare faces

Let $p$ denote the original product of bare weights.
Use [Collar (2)–(4)](../overlap_adjoint_20261205/overlap_variation_collar_dec27.md).
On a face $W_\beta$ with any prescribed ordered
derivative of order $j\ge1$ keep
$$
    X W_\beta=b_{X,N} W_\beta+r_{X,N},\qquad
     |b_{X,N}|\le C_j a^{-17j},\quad
     |r_{X,N}|\le C_j e^{-a^{-8}/2}.                                \tag{1}
$$
The smooth multiplier vanishes close to the zero set
of the collar. A fixed sum or product of bare force
insertions here means face derivatives with the
original weights in place, with one copy of each
face. If a face is differentiated more than once
use its full ordered derivative, with the product
rule on any intervening insertions. No inverse of
a collar is multiplied into an already differentiated
face. All faces occurring explicitly in a term are
among the fixed windows avoided by the selected
bonds. In Passage replace by (1), and bound the
remainder as below.

If the insertion is defined instead by a **product**
of weighted ratios on the positive set of a common
face, the following separate estimate applies. For
ordered derivatives $X_i$ of total order $j$ the
weighted product is bounded by
$
 C_j(1+\beta)^j e^\beta e^{-s}(2j+s)^{2j},
                     \qquad s=-\log w ,
$
by Collar (1) on every factor. Extend the whole
weighted product by zero where $w=0$. Replacing
the product by $W_\beta\prod_i b_{X_i,N}$ costs at
most $C_j e^{-a^{-8}/2}$ pointwise by the same
supremum as in Collar (2). There is just one copy of
$W_\beta$. As these faces are avoided, continuity
along the selected motions and this bound suffice.
In particular this argument does not identify a
product of forces with a second derivative or
discard a term in that derivative.

For use after one derivative at each of a fixed
number $k$ of **distinct separated** private bonds
let $p_{\rm loc}$ be the product of the affected
bare faces, including any earlier explicitly
differentiated faces. Denote by $p_{\rm out}$ the
product of the unchanged other weights, so all bare
faces occur once. Let $\partial_S$ use one unit
invariant derivative at each bond in $S$ among
these $k$. All terms with no bare-weight residual
in the expansion of
$$
        p_{\rm out}\,\partial_S(p_{\rm loc} T_{I,t})               \tag{2}
$$
are bounded by a fixed power of $1/a$ times the
full $p$ times the norm of $\partial_{S'}T_{I,t}$
for some $S'\subseteq S$. The same conclusion holds
with smooth bounded multipliers with uniformly
bounded derivatives as used in Pivots. In the
restored conditional measure the normalized integral
of each of these terms is bounded by a power of
$1/a$ by
[Microscopic passage (2)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
at $q=0$ and Source §2 there. Choose the bonds with
its separations from $I$. The estimates apply in
each of the three basis directions. A direction
depending on other variables inside an absolute
upper bound can be expanded before integration.

## 3. The pointwise bound used only with a residual

At fixed $t,d$ the number of slots of the output
is fixed. On the common closed admitted support
the coefficient of each $\partial_{S'}T_{I,t}$ has
modulus at most $C a^{-B}$. To see this use
[Words (2)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
and the centered coordinate substitution of
[Shared contacts (1)](../overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md).
Expand in the fixed number of output indices and
raw coordinates, including the numerical pair terms.
The sums of original slot indices have polynomial
size. At fixed first output, choices and later
variables the first column uses the smooth clipped
raw links. By Variation (7)–(8) its derivatives on
one bond have polynomial bounds. Two selected
derivatives on one entry vanish because they are
separated by more than twice the first support
diameter. The undifferentiated remaining columns
obey (7). Auxiliary exponentials use the same
bounds and have fixed degree in this expansion.

A derivative of the fine fermion exponential
inserts $\lambda^T C(XD)\lambda/2$. Subsequent
derivatives either insert another such pair or
differentiate an already inserted coefficient.
Use §1 for all their entries. This leaves a fixed
number of original slots, including any new slots,
under the original Berezin exponential. Their
undivided integral is a signed minor Pfaffian
of a contraction, hence has modulus at most one.
Repeated slots give zero. Centering has just a
fixed number of additional contractions by the
charge form. This proves the pointwise bound
without a spectral inverse. It is used at fixed
$t$ and carries no uniform large-volume assertion.

As in Collar, if any residual of (1) occurs in
(2), bound that factor by $C e^{-a^{-8}/2}$.
The other faces cost $e^{O_d(a^{-4}\log(1/a))}$
in total including the original division. All
conditional choices with their likelihoods
restored have mass one. The resulting error,
even multiplied by $\exp(C_k y^{9/8})$ and a
fixed power of $1/a$, is at most
$C_k e^{-c a^{-8}}$. If the optional singular
coefficient is kept, integrate its fixed stencil
in product Haar after discarding the other weights
in this estimate. Its Haar first moment is bounded
by the indicated $7/4$ norm. For a truncation
at $T$ one can simply retain the extra factor $T$
in the bound, including when $T$ depends on a
frequency. No such coarse volume estimate has
been used on the main term.

For the differentiations of (2) the products
with their affected bare factors extend smoothly
by zero in the selected links. At fixed unaffected
data with a zero unaffected weight the integral
vanishes. Elsewhere all faces are admitted on
the support of the affected weights, including
their boundaries. The kernel has its uniform gap
there and the collar derivatives vanish at the
outer boundary. See also
[Weak graph §§1–2](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md).
This is the support justification used for the
one-dimensional integrations by parts. The first
likelihood is handled separately as a function of
bounded variation.
