# Local action of the physical supercurrent at all weights

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work on the four-AP sequence in
[Zero selection](zero-selection.md), using the second prescription
of [Fixed period](fixed-period.md) and its lifts. Use the original
current directions of [Full divergence](full-divergence.md) expressed
in those lifts. Both directions are retained with the same phases
as in [Mixed normalization](mixed-normalization.md).

## 1. Local charge matrices

Use the spaces $\mathcal F_b$ of [Thin frame §1](thin-frame.md),
including the unit. A field is tested on a profile, so
$1(g)=(\int g)1$. Denote the two left flux maps by $q_\alpha$
and the two opposite ones by $\bar q_{\dot\alpha}$. We prove
that there exist unique compatible linear maps
\[
 q_\alpha,\bar q_{\dot\alpha}:\mathcal F_b\to\mathcal F_{b+1/2}
                                                                    \tag{1}
\]
such that, for $f=1$ near the support of $g$ and zero near every
support in the separated exterior word $W$,
\[
 \omega((q_\alpha V)(g)W)=
      \omega(J_{\mu\alpha}(\partial_\mu f)V(g)W).                    \tag{2}
\]
The opposite map uses $\bar J$. Profiles are smooth with compact
support. For the sign, the shell stands immediately to the left
of the field. Both maps kill the unit, are odd, commute with
distributional differentiation and act by the signed sum on a
separated product. Iterating (2) with nested shells gives their
matrix products. The action is in the interacting selected state.
One need not infer an interacting map by comparing the free leading
terms of a current product.

The proof uses the full-density merger of
[Expansion §§2–4](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
in place of the two successive cancellations of
[Symmetry §§3–5](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
We include the estimates on the original normalized sequence.
The merger also gives a local product estimate for **any**
fixed finite list at positive rescaled separation.

Let $F_V(g;W)$ be the right side of (2). Full divergence (1)
at fixed period and then the infinite-period limit give independence
of $f$. In particular the flux through an empty region vanishes.
This removes any scalar in $V$. We can thus take $V$ centered.
The functional $F_V(g;1)$ is a constant times $\int g$ by joint
translation invariance and continuity. For continuity take one
common $f$ for every $g$ in a given compact set. The constant
belongs to the coefficient of the unit in (1). For now we retain
it. Write $F^c=F_V(g;W)-F_V(g;1)\omega(W)$.
A null field gives zero even with the separated shell inserted,
so the question is existence of a centered representative of
$F^c$ through weight $b+1/2$.

## 2. A replacement at one moving scale

Take an interior level $j$ of Thin frame §2, $a=a_j$,
$M=M_{0,j}$ and $X=\exp((1+\log\log x_j)^7)$. Every fixed
power of $X$ is $M^{o(1)}$. Write $B_j$ as in Thin frame §5
in each finite list, **before** the quotient. Put
$h_z(x)=h((x-z)/a)$, and let
\[
                 A(v,h)_z=\overline O(B_jv;h_z)
\]
denote the physically centered field. Take a fixed number $k$
of unit vectors in fixed lists with compact shapes in bounded
smooth sets a fixed positive distance apart in rescaled units.
Write $Y_z$ for their ordered product. Let $\psi$ be a smooth
compact shape of integral one. For a cut $u$ of the parity of
the product at least its lowest positive field weight, there
is a vector $d$ through $u$, on the full list, such that
\[
 \begin{split}
 |d|&\le X^C,\\
 \left|\omega(Y_z W)-\omega(Y_z)\omega(W)-
                         \omega(A(d,\psi)_z W)\right|
       &\le C_W X^C M^{-u-1+3/200}.                                \tag{3}
 \end{split}
\]
Here $X^C$ in the first line depends only on the cluster and
cut data. The second line is uniform on bounded sets of centers
and bounded smooth spectator profiles in a fixed compact region
at positive distance from the center and each other. The
spectator cost can use a fixed finite seminorm per field
independent of $u$. Exponents on $X$ can depend on the fixed
lists. The vector is independent of the center and all spectators.

First work at one fixed level-$j$ site near the origin, before
the two limits. Use the unaveraged singleton prescription.
Take the shapes and vectors one at a time, using linearity for
any fixed finite basis. In the second prescription each singleton
already includes the numerical subtraction across the whole
schedule. At $j$ the number accompanying the singleton is
therefore minus the sum of its numbers from the **remaining**
steps. For each larger subset take the joint number already
emitted. All these numbers, as well as the arrays at $j$, are
bounded by $P_j^C$ by Thin frame §2. In that bound a singleton
uses the total one-child estimate below $j$. The subgroup
of all cluster labels is to be replaced only once.

For precision, use ordered square-zero source marks $\eta_i$
of the parities of their labels. In the exponent add regular
entries and the above numbers, and keep the exceptional entries
in the disjoint packing. Form the regular coefficient for each
subset $S$ by summing signed products over partitions of $S$.
An exceptional selection for $S$ uses all its disjoint inner
exceptional entries and a regular partition for its remaining
labels. Their union together with the marked position and
regular reads is a clump. Keep the original exclusions between
exceptional entries. Collect connected components under overlap
of clump supports and the remaining exceptional supports, allowing
at most one clump for this cluster in a collection. A clump
carries the original flag requirements. The regular coefficient
alone goes in the exponent. Use as mark of the whole cluster
$\zeta=\eta_1\cdots\eta_k$ and for a nonempty proper $S$
use $\sigma_S=\tau\eta_S$ with $\tau$ a new commuting square-zero
variable. Entries that meet other groups keep their old marks.
The output is evaluated by the **linear** map sending both
$1,\tau$ to one after all multiplications.

Indeed two selected internal coefficients for the same cluster
give zero, by $\tau^2=0$ or repeated labels. Given any original
term the internal exceptional selection and the regular partition
of the internal labels are unique. Connected components partition
the enlarged exceptional collection uniquely. Conversely separate
these components and read the original term with precisely its
Koszul sign. The linear evaluation restores each term once.
This is Expansion Lemma 2 for the actual arrays. In particular
the replacement does not distribute the packing over a product
of independent insertions.

## 3. Cancellation and filled-cell estimate

With no outside marks present, each coefficient just constructed
propagates linearly below $j$. After the packing identity, assign
the common root to the reads, counting the extra point in the
cover for regular terms. It costs a bounded number of extra balls
since the original shapes have bounded extent in mesh units.
For a core of cover $n$ the possible exceptional neighbors have
at most $C(2b_j+1)^4 n$ incident sites. The actual unmarked
exceptional hit estimate of [Physical step](physical-step.md)
is $C\exp(-c S_j^2)$ there. Thus the neighbor sum costs at
most $\exp(n/8)$ after the stage delay. The product bound on
concatenated arguments and one spare cover exponent give $X^C$
for each new single-group coefficient. This includes the true
correction reads as in [Corrected expansion §1](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md).
Use only the value norm on an exceptional entry. A proper
coefficient thus has total nonnumeric norm at most
$X^C M_{s,j}^{-29/10}$ at $s<j$ by the linear child bound,
and total numbers bounded by $X^C$.

From the whole coefficient subtract one output insertion
on $\psi$ with the mark $\zeta$. This can be done in the merged
representation at $j$, using the array and number of that
one insertion returned to $j$. In products with outside
variables there are also the outer entries of this alternative
above $j$. They carry $\zeta$ and exclude every other mark
of this cluster. To see the identity, expand the coefficient
by linearity in the binary choice of original cluster or
negative output separately in each cell. Products containing
both are zero in the mark algebra. Keep the sign of the
output only once. A scalar multiple of the unit can be
included in exactly the same way.

Apply the single-insertion coordinate of
[Energy sign §3](energy-sign.md) through weight $u$ to the
merged whole array. There is no quadratic forcing in this
coordinate. Its norm at $j$ is bounded by $X^C$. For the
output coordinate, let $R=M_{j',j}$ in the earlier comparison
window of [Generation §§2–4](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md).
For a unit proposed output with coordinate norm $b'$ the
moments of weight $v\le u$ are bounded by
\[
 P_j^C(R^{v-u-1+1/100}+R^v b'+R^{-3}+R^{v-2u}).
\]
This estimate uses only the single smooth output, with the
fixed physical reading and the lower-weight triangular system.
The output moment transformation has identity diagonal and
bounded inverse. Since $P_j^C=o(R^\delta)$ for every fixed
$\delta>0$, we have $b'\ge P_j^{-C'}R^{-u}$. Thus solving the
square system costs at most $X^{C'}$. Its zero-coordinate
residual has total norm
\[
             X^C M_{s,j}^{-\theta},\qquad
                  \theta=u+1-1/100,\quad s\le j .                  \tag{4}
\]
Here use the zero-reading linear step through $u$ and its
inverse on the lifts as in Energy sign §3. Any initial finite
part of the schedule before that weight is eligible costs a
fixed factor. Subtract the number $N$ which cancels the total
numbers of this **difference**, including those in the initial
merged coefficient, at the end of the return. Its cost is
at most $X^C$. The choices of $d$ and $N$ are made with no
spectator present.
Use one fixed large cell containing the site, all allowed
spectators and their supports with margin. Fill its reflected
copies on the physical torus of side $3^i$. Take the grid
of [Volume currents §2](volume-currents.md) on the common
planes. Use the reflected subtraction in each cell, transporting
the entire construction with the field order. The ordered
lifts, returns and unaveraged scalar extractions are covariant
on these planes. Count as a group the cluster in a cell or
one spectator in that cell. Different groups have fixed positive
separation, also across the boundaries. The proof of Volume
currents (3) works with this count: the number per cell is
bounded, the same tour visits one point per group, and no
initial diagonal counterterm connects two groups.

Here are the weights in that recursion. Use the ordinary
fixed-field radii of Volume currents (2) for spectator labels
throughout, using just their own weight and number bounds.
Above $j$ give each cluster label radius
$r M_{j,s}^{-D}$ with $D$ larger by two than the growth
exponents of all the inputs and the alternative output, and
$r=c X^{-C'}$ with large $C'$. An output insertion counts
as $k$ labels. For $s\le j$ in the merged expansion use
\[
 \begin{array}{c|c}
 \zeta&r^k M_{\max(s,l_0),j}^{\theta-1/200}\\
 \sigma_S&r^{|S|}\\
 \eta_i\ \text{from outer entries}&r M^\theta .
 \end{array}                                                       \tag{5}
\]
Here $l_0$ is large and fixed, chosen after the margins.
Weights are applied in the algebra with the indicated
marks distinguished, prior to collecting identical
evaluated monomials. Equivalently keep the original
outer marks in independent slots until extraction, and
forbid label collisions and two internal choices from
the same cluster. This also avoids any use of
multiplicativity of the linear evaluation.

* Above $j$ the weighted single-group cluster sums are
  at most $C r X^C M_{j,s}^{-1/2}$ by Thin frame §2.
  A cross-group term meeting $m\ge2$ groups has the spare
  output cover $\exp(-c_0(m-1)M_{0,s}^{19/20})$ from
  Volume currents (3). At merging, the large weight of
  the original outer marks costs at most $M^{k\theta m}$.
  The cover pays this since $m\le2(m-1)$. Newly joined
  collections at $j$ still have a spare output cover,
  since the reads contain the marked locations up to
  the indicated displacements. More explicitly use
  the connected tree sum of [Fixed marks](../overlap_adjoint_20261205/overlap_order_marks_dec26.md)
  on the clumps and exterior packing entries with this
  reserve left on the union. A hit costs at most
  $C r X^C$ for a clump, the preceding exponentially
  small bound for an outer marked entry, and
  $C\exp(-c S_j^2)$ for an unmarked one. A spectator
  hit has its ordinary small bound. Incident site
  choices per cover ball cost $C(1+b_j)^4$, paid from
  the indicated smallness and the extra cover unit
  on each input. Thus the order sum is geometric.
* Below $j$ a single-group cluster term is linear.
  Indeed the only marks it can use are $\zeta$ or
  one $\sigma_S$. An original outer mark already meets
  another group, which remains in its read. The one-group
  sum costs at most
  $C r X^C (M_{s,j}^{-1/200}+M_{s,j}^{-29/10})$
  for $s\ge l_0$ by (4) and the proper estimate, and
  $C r X^C$ earlier. The scale polynomials on this sum
  are bounded as in Volume currents (8), including the
  comparison $P_s M_{j,s}^{-1/10}\le P(j)$ above $j$.
  Increasing $C'$ makes these products small. Ordinary
  single-group spectator arrays use their fixed estimate.
* For several groups the price of the change of radii
  within a step, even to terminal weights for numbers,
  is at most $M_{0,s+1}^{C(m-1)}$. For the third row
  of (5) there is **no change** below $j$. The first
  row gains at most $M_{0,s+1}^{\theta}$ per group.
  Thus Volume currents (3)–(4) apply, increasing $l_0$
  once. Sum emitted numbers with this bound before
  erasing their support. The whole isolated numbers
  cancel by $N$, and the proper ones cost at most
  $C r X^C$ per group. Earlier levels use fixed radii,
  reduced by constant factors if necessary.
Extract the product of all labels in one cluster. Either
it uses the first row of (5) or it uses at least one
original outer mark, since two proper subsets cannot be
combined. There are at most $2^k$ possibilities and the
weight is at least
$r^k M_{l_0,j}^{\theta-1/200}$ in every case. Apply
Volume currents (5) with the **same** vacuum denominator,
take the cutoff limit at fixed period and use its §3
reflection bound. The result for one copy of
$Y-O(B_jd;\psi_o)-N$ against $W$, still in the unaveraged
singleton convention, is at most
$C_W X^C M^{-\theta+1/200}$. All constants are independent
of sufficiently large period. The same applies for $W=1$.
Subtracting the latter times $\omega(W)$ removes $N$.

At fixed $j$ pass to further limits of the finitely many
coefficients, first at fixed period and then along the
chosen periods. No measurement in the prescribed limiting
state changes. For a centered product expand in sublists
before applying this argument. Every omitted unaveraged
singleton contributes its mean, bounded by $X^C$ by Thin
frame §2. Use the same $u$ on the remaining nonempty
sublists of the product parity. Sublists of the other
parity have an omitted odd singleton and coefficient zero.
An empty sublist drops out. Center the spectators by the
same finite expansion. This gives (3) after summing the
output vectors. Only singletons change under scalar
translation correction on disjoint supports, and these
changes disappear on centering. Translate all the physical
expressions from the fixed site to $z$, translating $W$
back for the estimate. A larger exterior compact needs
only a larger cell around the **same** site. Thus the same
vector works for every exterior. No regularity in the choice
of coefficients as functions of $a$ is needed.

## 4. Summation with the physical field weights

Here is the weight tracking from [Columns (6)–(8)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
on the ordered matrices of Fixed period §2. At any fixed cut
and for $\epsilon=1/100$,
\[
 \begin{split}
 |B_j^{-1}V|&\le C M^{b-4+\epsilon}|V|,\\
 |(B_j d)_{v,\beta}|&\le C M^{4-v-|\beta|+\epsilon}|d|.             \tag{6}
 \end{split}
\]
Use a fixed reference on the cut and actual derivative units
there. The first estimate is the inverse-step product of
Fixed period §2 after the $b_j^2$ conversions, using half the
slack in that product. For the second use the forward product
with prefactor $a_j^{-4}$. A drop $v_{i-1}\to v_i$ in a column
at $s_i$ can add at most $v_{i-1}-v_i$ profile derivatives
$\beta_i$. Converting to fixed derivatives gives
$\rho_{s_i}^{|\beta_i|}$ with $\rho_s\le P_j^C a_s$.
On a stretch of weight $v$ there is a factor $L^{-v}$ per
step. The extra diagonal factors telescope in the two
slot units, with $h_s/h_t\le1$ and the ratio $t_s/t_t$
bounded by $C x_j^{1/2}$ for $s\le t\le j$. Along a
stretch bound the operator norms of the diagonal by
$(t_s/t_{s+1})^{n_{\max}}$ plus $C L^{-9/10}$ after
factoring $L^{-v}$. Thus the errors cost $M^{o(1)}$
by the increasing ratios. The number of drops is bounded
and their locations cost a polynomial in $j$. An initial
derivative $\delta$ at $j$ contributes $a_j^{|\delta|}$.
Up to subpowers the resulting factor before the prefactor is
\[
 a_j^{v_0+|\delta|}
    \prod_i a_{s_i}^{-(v_{i-1}-v_i)+|\beta_i|}
     \le a_j^{v+|\beta|},\qquad \beta=\delta+\sum_i\beta_i .
\]
This proves (6), allowing fixed changes of units. The estimate
counts the derivatives even on a much lower field.

Fix a compact smooth profile $\chi$ of integral one and a
compact $\phi$ identically one on a neighborhood of its
support. Insert $a^{-4}\int dz\,\chi_z=1$ on $g$ and
replace the shell by $J_\mu(\partial_\mu\phi_z)$ on each
piece by Full divergence. The shell thus costs at most
$C M^{1/2+\epsilon}$ in the $A$ coordinates by (6),
including the factor $a^{-1}$ in its derivative. The other
field costs $C M^{b-4+\epsilon}$, on the shape
\[
 \chi(y)g(z+ay)=\sum_{|\gamma|\le m}
          a^{|\gamma|}\partial^\gamma g(z)\chi^\gamma(y)
                 +O_g(a^{m+1}),\qquad
 \chi^\gamma(y)=y^\gamma\chi(y)/\gamma!.
\]
The error is in every fixed shape seminorm. Even in the
reference distributions with the shell and term supports
approaching one another it gives $O_{g,W}(M^{C_0-m-1})$
including the center integral. Indeed use the joint
distribution bound of Volume currents §1 in the original
fixed lists. The supports are disjoint for each $a$, so the
joint subtraction terms are absent. Only the order of those
lists and the fixed test order enter $C_0$.
Apply (3) to each term with $u=b+1/2$. Before this
step take $b$ of the actual parity of $V$. The shell
and the shape are separated in mesh units. Thus with
$d^\gamma$ including the two factors from (6),
\[
 \begin{split}
 |d^\gamma|&\le C X^C M^{u-4+2\epsilon},\\
 F^c&=a^{-4}\sum_{|\gamma|\le m}
  \int dz\,a^{|\gamma|}\partial^\gamma g(z)
             \,\omega(A(d^\gamma,\psi)_z W)
                   +O_{g,W}(M^{-9/10}).                            \tag{7}
 \end{split}
\]
Indeed choose $m>C_0+u+4$. The replacement error costs
$X^C M^{4+u-4+2\epsilon-u-1+3/200}$.
Choose the coefficients on the finite list $|\gamma|\le u$
first, independently of $m$. For higher terms (3) only
their bounds will matter.

For the output profile the integral including $a^{-4}$ is
\[
 \sum_{|\kappa|\le m} a^{|\gamma|+|\kappa|}
     \frac{(-1)^{|\kappa|}}{\kappa!}
       \int y^\kappa\psi(y)\,dy\ \partial^{\gamma+\kappa}g
   +O_g(a^{|\gamma|+m+1}).
\]
The same expansion holds after differentiation in any
fixed seminorm. A term on field $v$ with final derivative
$\lambda=\beta+\gamma+\kappa$ costs at most
$C X^C M^{u-v-|\lambda|+3\epsilon}$ by (6). Discard those
with $v+|\lambda|>u$, since parity leaves an entire unit
of gain, and discard the remainder by the same bound.
We are left with one centered vector $V_j^\sharp$ through
$u$ independent of $g,W,m$, with
\[
       F^c=\omega(O(V_j^\sharp;g)W)+O_{g,W}(M^{-9/10})               \tag{8}
\]
where the field in (8) is centered. A finite set of pairs
$(g,W)$ separates this quotient by its definition. Restrict
(8) to them and use a left inverse on the resulting finite
column space. The vectors converge there with the indicated
error, so the limit works on **all** pairs by (8). This
avoids any need to divide by a vanishing short-distance
matrix element. Adding the constant of §1 proves (1)–(2).


## 5. Charge identities available at this point

The smaller-cut solution remains a solution in a larger
cut by (2), hence coincides there by uniqueness. The profile
derivative formula follows by using $-\partial_\nu g$ in
(2), keeping the same shell. Moving a shell onto disjoint
smaller shells by conservation and permuting each through
the preceding odd factors proves the signed sum. Applying
(2) first at the inner shell and then on the outside proves
the iteration formula. The same argument for a current in
the annulus between two shells gives the useful identity
\[
 \omega\big(\{q_\alpha,p\}V(g)W\big)
   =\omega\big((q_\alpha K_\mu)(\partial_\mu h)V(g)W\big),           \tag{9}
\]
where $p$ is any of the four odd fluxes with current $K$
and $h$ is an intermediate cutoff. Indeed put the $q$ shell
outside the $K$ shell defining $pV$. The term acting on
$V$ crosses $K$ and has sign minus. Move it to the left.
This proof does not require a global Ward identity. The
right side kills a constant part and an antisymmetric curl
in the current. The former integrates to zero and the latter
tests on a symmetric second derivative.

In particular the physical charge matrices up to the chosen
current normalization can also be specified by fixed separated
measurements (2) on a finite detecting list at each cut.
The proof gives a physical local map and a short-distance
error for its construction. Evaluating its charge-lowering
entries requires comparing representatives across the anomalous
grading. The separated quotient alone imposes no identity
for a coincident renormalized product.
