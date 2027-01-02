> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# The physical charge domain, including completed products

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Take the limits, order of limits
and subtraction of [Fixed period](fixed-period.md),
[Volume currents](volume-currents.md) and
[Zero selection](zero-selection.md). In this note $a>0$
is the coefficient of [Physical brackets (1)](physical-brackets.md).
For physical charges take the factor $\sqrt{2/a}$ on
both local maps and both currents. A change of the common
chiral phase uses the conjugate phase on the opposite current.

## 1. Statement

Use the reflection Hilbert space of **all** smooth completed
positive-time products of the polynomial fields. A completed
product is the multilinear extension with all sublist
counterterms of Fixed period §3, allowing arbitrary smooth
compact joint profiles with every time positive. Include the
empty product. Let $\mathcal D$ be the span of the classes of
these products. Use inward translations $e^{-tH}$, spatial
translations $e^{-i\mathbf x\cdot\mathbf P}$, and
$\mathsf S=C\gamma_4$, $\sigma_l=i t^l\mathsf S^T$
on the plus indices.

* The joint spectrum has $H\ge|\mathbf P|$. There are
  closed physical charges $Q_\alpha$, with adjoints
  $Q_\alpha^*$, having common invariant core $\mathcal D$.
  All vanish on $\Omega$. On $\mathcal D$,
  \[
   Q_\alpha[F]=\sqrt{2/a}\,[J_{\mu\alpha}(\partial_\mu f) F],
   \qquad
   Q_\alpha^*[F]=-\sqrt{2/a}\sum_{\dot\beta}
       \mathsf S_{\alpha\dot\beta}
          [\bar J_{\mu\dot\beta}(\partial_\mu f) F].                \tag{1}
  \]
  Here $f$ has positive-time compact support and equals
  one near every projected support of $F$.
* On $D(H)$, including that invariant core, the operators obey
  \[
   \{Q_\alpha,Q_\beta\}=\{Q_\alpha^*,Q_\beta^*\}=0,\qquad
   \{Q_\alpha,Q_\beta^*\}
          =2\big(H\,1_2+\mathbf P\cdot\boldsymbol\sigma
                                                \big)_{\alpha\beta}.
                                                                    \tag{2}
  \]
  On separated fields the action in (1) is the signed
  local sum. On an entire completed product it is the
  **total** flux. The latter does not specify the individual
  contact terms of a Leibniz formula on the diagonal.

The proof first works in the closed span of separated
words. We give the argument passing from a coordinate
plane to arbitrary point words since taking a spatial
momentum bound in advance would assume part of (2).
Then we prove graph approximation for completed products
on the same bare trajectory.

## 2. From the plane identity to the cone

Denote the reflection by $\Theta$ and write
$\langle[E],[F]\rangle=\omega((\Theta E)F)$,
antilinear in $E$. Besides completed smooth words we
can use separated positive-time point words and their
derivatives in the completion, by smooth approximation
using [Plane tests §1](plane-tests.md) on both sides
of the plane. Their closed span equals that of separated
smooth words by integration. On both spaces the spatial
translations are strongly continuous unitaries and the
inward translations a commuting self-adjoint contraction
semigroup. For the latter use the log convexity argument
of Plane tests §4. For completed products, boundedness
at large displacement follows from Volume currents (6)
on translated boxes, and continuity follows by translating
their test functions. This also puts smooth words in
the domain of every translation derivative. For point
words use the norm difference quotients and the smooth
kernel on a neighborhood of the reflected configuration.
In either case
\[
    [\partial_4 E]=-H[E],\qquad [\partial_l E]=-iP_l[E] .
\]
The generators strongly commute. The closed span of
point words reduces them. The joint spectral measure of
each of these words has moments of every order.

Use the proof of [Cone §§3–5](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md)
with the following inputs on **every** polynomial field.
Write $q_\alpha,\bar q_{\dot\alpha}$ without the physical
factor for now. Under reflection the shell of $J_\alpha$
is $\mathsf S_{\alpha\dot\beta}$ times the shell of
$\bar J_{\dot\beta}$ with reflected conjugate cutoff.
Indeed the time index and its cutoff derivative have the
same sign reversal. Reversing the field order moves the
odd shell past the word. Thus
\[
  q_\alpha(\Theta E)=(-1)^{|E|}
          \Theta\left(\sum_{\dot\beta}\mathsf S_{\alpha\dot\beta}
                              \bar q_{\dot\beta}E\right)
\]
in separated tests, using $\mathsf S\overline{\mathsf S}=1$.
This follows also by taking point limits after the shell
action of Local flux (2). The sign fixes the **minus**
in (1).

Consider any graded linear family of positive point words
stable under field derivatives, the local maps and inward
translations. Suppose the Ward sum on $(\Theta E)F$
vanishes for both charges for every pair in this family.
Define on the corresponding vector span
\[
     U_\alpha[E]=[q_\alpha E],\qquad
     V_\alpha[E]=-\sum_{\dot\beta}\mathsf S_{\alpha\dot\beta}
                                 [\bar q_{\dot\beta}E].
\]
The signed sum just gives
$\langle [E],U_\alpha[F]\rangle
   =\langle V_\alpha[E],[F]\rangle$.
In particular both maps respect null vectors, by testing
with the image itself. By Physical brackets (1),
$t^4\mathsf S^T=1$ and the definitions of the generators,
\[
     \{U_\alpha,V_\beta\}
              =a(H\,1_2+\mathbf P\cdot\boldsymbol\sigma)_{\alpha\beta}.
                                                                    \tag{3}
\]
The other two brackets are zero. The Hermitian Pauli
matrices here obey the anticommutation rule by the
Clifford identity, as in [Charges (5)](../overlap_adjoint_20261205/overlap_physical_charges_dec25.md).
Taking the norm squares of a unit spinor combination
of $U$ and of its formal adjoint gives positivity
of $H+\mathbf n\cdot\mathbf P$ on this vector span
for every real unit vector $\mathbf n$.

We detail the spectral consequence since positivity on
an arbitrary test span alone would not suffice. For the
spectral measure $\mu$ of $(H,\mathbf n\cdot\mathbf P)$
of any vector of the family we have
$\int(E\pm p)|g|^2\,d\mu\ge0$ for all polynomials in
$E,p$ times a finite sum $h(E)$ of heat factors. Apply
the two signs to $g=(E\mp p)p^j h(E)$ and add. Then
\[
      \int E p^{2j+2}|h|^2\,d\mu
                \le\int E^3 p^{2j}|h|^2\,d\mu .
\]
Polynomials in $e^{-E}$ approximate continuous functions
on the compactified half-line. Finite moments and
approximation in the two finite weighted measures extend
the inequality to interval indicators. On $0<c\le E\le d$
iteration bounds the $E$-weighted $2j$ moment by $d^{2j}$
times the $E$-weighted mass. Thus $|p|\le d$ there,
and on refining rational intervals $|p|\le E$ for $E>0$.
At $E=0$ take $g=(1\pm p)e^{-tE}$ for both signs of the
spectral inequality and let $t\to\infty$. The integrals
of $p(1\pm p)^2$ on $E=0$ vanish, so their difference
forces $p=0$ there. Take a countable dense set of
$\mathbf n$. The vector has support in the forward cone.

This already applies to every positive word on $x_2=0$,
with arbitrary derivatives. Inward shifts preserve this
plane. Every reflected pair is on the same plane with
distinct points, so Plane tests (5) supplies the identity.
Spatial translation gives the result on every parallel
plane.

## 3. All separated words

Assume all positive words with at most $m$ fields have
cone support. This holds for $m=0$. Take $n\le 2m+2$
points ordered in strictly increasing time. Temporarily
fix all coordinates except those on axis two and use
the $n-1$ differences of adjacent second coordinates
as variables $u_i$. Consider the Ward sum for a fixed
odd charge and all derivatives of this sum in the
variables. Each is smooth, and all vanish at $u=0$
by Plane tests (5).

To vary $u_i$ put the reflection plane between the
$i$-th and the next time and move the later block
together on axis two. Every resulting term is a
matrix coefficient with an intervening
$e^{-sH-iu_iP_2}$ for some $s>0$ taken from the time
gap. If either block has cone support after reflection
to the positive side as needed, this coefficient is
analytic for $|\Im u_i|<s$. Indeed the joint measure
is then supported in $|p_2|\le E$, and the exponential
gives the bound on compact substrips. Leaving a positive
time displacement on either block does not affect support,
by injectivity of the heat operator. All derivatives
have the same property since they are finite sums on
the same block sizes.

For $n=2m+2$ vary the middle difference first, all
others still zero. Both blocks are on planes and §2
applies. Every derivative vanishes identically along
this first variable by analyticity. For each subsequent
variable one block has size at most $m$, even with the
earlier variables arbitrary. For $n\le2m+1$ every
variable has this property from the start. Proceed
one variable at a time, keeping all later ones zero
and propagating the vanishing of **all** derivatives.
This proves both Ward identities through length $2m+2$.
Continuity and graded permutation extend them to every
separated configuration. Now §2 applies to the family
of length at most $m+1$ because its reflected pairs
have length at most $2m+2$. This proves the induction.
In particular all separated words satisfy
\[
                 \omega(q_\alpha W)=\omega(\bar q_{\dot\alpha}W)=0. \tag{4}
\]
They have cone support and the adjoint and algebra
identities on their vector span. Neither analyticity
away from planes at the beginning nor a prior cone
for general fields was used.

## 4. Closed charges

Still in the closed span of separated words, let
$\mathcal D_s$ be the span of the positive-time smooth
words with separated supports. This is invariant under
$U,V$, translations into the half-space and their
generators. It is dense by point approximation. It
is a core for $H^r$ for every $r\ge0$, since for
$t>0$ one can apply $e^{-tH}$ to approximants in
$\mathcal D_s$ and then take $t$ to zero in graph norm.
The cone and (3) give
\[
   \|U_\alpha \xi\|^2+\|V_\alpha \xi\|^2
                              \le 2a\|H^{1/2}\xi\|^2 .              \tag{5}
\]
Thus the closures of these two operators are defined
on $D(H^{1/2})$, and the second closure is contained
in the adjoint of the first. For the reverse inclusion
take $\xi\in D(U_\alpha^*)$ and commute the heat
factor on the core in the adjoint pairing. Then
$U_\alpha^*e^{-tH}\xi=e^{-tH}U_\alpha^*\xi$.
The displaced vector is already in the domain of the
second closure. Taking $t\downarrow0$ in graph norm
proves equality.

The closed graphs are invariant under simultaneous heat
translations in the two factors and under both signs of
spatial translation. Thus they reduce all these bounded
operators and commute in the graph sense with their spectral
projections. On applying spectral cutoffs and (5) the
charges map $D(H^{r+1/2})$ to $D(H^r)$ and commute there
with the corresponding powers of $H$. In particular
products of two are bounded by $2a\|H\xi\|$ on $D(H)$.
Pass (3) and the zero brackets to this domain using
the core. Rescaling by $\sqrt{2/a}$ now gives (2)
and vanishing on the vacuum. The adjoint relation on
this span is for actual Hilbert adjoints in its closure.
It remains to identify that closure with the full
space and prove (1) there.

## 5. A completed cluster in a small ball

Let a completed product $P$ have all positions in an
open positive-time region $\mathcal U$, with compact
projected support inside. Let $W$ be any fixed completed
smooth product, including the unit, also at positive
time and at positive distance from $\mathcal U$.
For a finite list of such $W$ we will approximate
$[PW]$ in norm by $[E W]$ simultaneously, with $E$ a
finite combination of separated smooth words of the
same parity as $P$ in $\mathcal U$. We give the details
for arbitrary high-weight subtractions. The local
replacement used here is a whole-cluster variant of
[Coinciding words §§2–4](../overlap_adjoint_20261205/overlap_schedule_coinciding_words_dec26.md).
The output can be a field of high weight, since our
separated family already includes every such field.

First take $p$ fixed original fields on product profiles,
each supported in a ball of radius $C a_j$ at one level-$j$
site $o$. Assume bounded seminorms in the rescaled variable
through the finite original test order, and keep the
sites in a fixed compact subset of $\mathcal U$. Profiles
may overlap. Write $M=M_{0,j}$, $X=X_j$ as in Plane tests
and $P_o$ for the **completed** insertion. For any sufficiently
large fixed cut $u$ of the product parity there is a scalar
and a single field on a compact profile at scale $a_j$ near
$o$, with sum $Y_o$, satisfying
\[
       \|[(P_o-Y_o) W]\|\le C X^C M^{B p-u-1+3/200}.               \tag{6}
\]
The number $B$ can be fixed from the original list before
choosing $u$. All other constants can depend on $u$ and
on the spectator class. The two limits at each fixed $j$
precede $j\to\infty$.

Here is the verification of the merger input. Work first
with the unaveraged prescription at finite cutoff. Let
$m$ be a common physical test order sufficient for all
sublists of these $p$ labels. Each label has physical
$C^m$ cost at most $CM^m$. At $s\ge j$, for a nonempty
subset $I$, Fixed period (2) therefore gives per root
\[
   C M^{m|I|} M_{0,s}^{w_I-4+1/20}
                 \le C M^{B_0 |I|} M_{j,s}^{C_p} ,                \tag{7}
\]
where $B_0,C_p$ depend only on the original lists.
This is an estimate on the actual joint arrays with
their initial diagonal counterterms. It uses no internal
separation. At $j$ spare cover gives the same bound in
total norm up to $P_j^C$, since the number of possible
roots at cover $n$ is at most $C(1+(1+n)b_j)^4$.

The numbers to retain at $j$ are the numbers emitted
through that level with the original numerical
subtractions, including the pending subtractions at
levels $s<j$. They too are at most $C M^{B_1 |I|}$ for
a fixed $B_1$. To see this, the subtracted emissions for
$s\ge j$ are summable by the Taylor remainder of
Fixed period §3, at cost $C M^{m|I|}$ on a bounded
physical region. The sum over roots in that argument
uses only the region enlarged by
$C(1+n)b_s a_s$ at cover $n$ and the spare exponent
for the enlargements, as in Volume currents §2. Thus
the constant is independent of period. Singletons
lose their whole emitted number by subtraction. For
the pending terms with $s<j$ bound each Taylor jet
through $w_I$ using the physical seminorms and
powers of $1+(1+n)b_s a_s$, and use (7) with
$M_{0,s}\le M$ in its first expression. The root
count is bounded by $C(1+n)^4(1+b_s)^4 M_{0,s}^4$.
For a singleton use the full emission estimate
instead of the Taylor jet. Summing this finite segment
costs a further fixed power of $M$, still independent
of $u$. This step prevents an unsubtracted fine-scale
number from entering the merger.

Multiply each original mark by $M^{-B}$ with
$B>\max(B_0,B_1)+2$. In the hierarchy of scaled marks
every subset has the required bound $P_j^C$ at $j$,
with at most polynomial growth in $M_{j,s}$ above it.
Indeed the initial counterterm and every decomposition
in the marked recursion scale by exactly the product of
the mark factors. A cross term with another group has
fixed positive separation. No mixed counterterm starts
on such a group.
For the scalar translation correction use Volume
currents §3 on the finitely many sublists. Its numbers
are coefficients of the difference of the translated
average of $\log Z$ and $\log Z$. They cost at most
$C M^{m' |I|}$ for some original test order $m'$
by the partition formula and the bounded-region
estimates there. Increase $B$ in advance to cover
$m'+2$. These numbers can thus be added to the retained
numbers. They have no cross-group entries: the translation
defect is a local scalar subtraction on a diagonal.
Equivalently expand its exponential on the cluster only
and apply the unaveraged argument to each surviving sublist.
The spectator has its own fixed subtractions. The factor
for scalar translation on disjoint groups separates
before the volume limit. For clarity one can take the
cutoff limit at each period for these finitely many
numbers first, placing them as external numbers in
the cutoff estimates. An additional smooth output
in the unaveraged convention differs from its chosen
physical singleton by just a number, absorbed into $Y_o$.

Now apply [Local flux §§2–3](flux-collapse.md) to the
scaled marked system. The packing identity there is
pointwise in the marked entries. Internal separation
was used only for the bounds above and at $j$, which
are now supplied by (7) and the number estimate. Use
the coefficients of the **completed** density for each
inner subset, prior to the partition into regular and
exceptional selections. For example a joint counterterm
on two labels belongs to their joint coefficient, not
to the product of their singleton coefficients. The
one complete coefficient propagates linearly below $j$
after merging. The output is still a single smooth
profile of integral one in mesh units. The corrected
reading at $j$ through $u$ and the number cancellation
are chosen in this coefficient. All proper coefficients
obey the one-child bound. Thus (4)–(5) of Local flux
hold with $k=p$. For the smooth exterior allow its entire
list to be one group in the fixed-field radii, using
Volume currents (2) on subsets inside it. A compact
joint exterior profile follows by a Fourier series
with fixed sufficiently many derivatives, since the
bound on product profiles is a product of fixed
seminorms. The output does not depend on that profile.

For the **norm** use a large fixed cell with the
reflection plane as one face, containing all inputs
on the positive side with fixed margins. Translate
the whole problem to a common grid plane first using
the physical prescription. Use the site partition
below in those translated coordinates. On the filled
torus the bound per cell of Local flux §3 is
$C X^C M^{-u-1+3/200}$ for the scaled difference with
$W$, including its scalar cancellation. The reflected
pair occupies two adjacent cells. Taking the cutoff
limit at fixed period, the chessboard bound of
Volume currents §3 thus gives its square on the pair.
The unaveraged expressions and the scalar-corrected
ones both transform with reflected field order on the
common planes. Take the volume limit and the square
root, then undo the $p$ scaling factors. This gives
(6). At fixed $j$ the output has bounded coordinates
and number at each of the two extractions by the
preceding estimates and the single-field inverse.
Take further limits on the finite list of outputs.
All preassigned physical correlations persist. The
constant in (6) may change, but the power $B$ is
independent of the output reading order.

## 6. Approximation and operator action

Prove the approximation for $P$ by induction on its
length $p$. At length one use the field itself. For
larger $p$, in coordinates with the chosen grid face
use the near-diagonal partition
\[
   \sum_{o\in\Lambda_j} \chi((x_1-o)/a_j)
                     \prod_{i=2}^p\tilde\chi((x_i-o)/a_j) .
\]
Choose a compact smooth unit-lattice partition $\chi$
and $\tilde\chi=1$ within distance one of its support
with slightly larger compact support. This sum is
one if $|x_i-x_1|\le a_j$ for all $i$. On the original
compact support only $O(M^4)$ sites occur. Sites near
the support and their bounded mesh neighborhoods
remain inside $\mathcal U$ for large $j$.

On each piece replace the joint profile by its Taylor
polynomial at $(o,\ldots,o)$ through degree $D_0$.
After multiplication by the partition piece the
$C^r$ error costs $C M^{-D_0-1+r}$ for any fixed
$r\le D_0$. Here $r$ is large enough for continuity
of $[P W]$ in norm, which follows by applying Fixed
period §1 and Volume currents §1 to the reflected
pair with its joint test. It depends only on the
original inputs and the fixed exteriors. Take
$D_0>r+5$ and sum over sites. Every retained monomial
uses product profiles with bounded rescaled seminorms
and bounded coefficients. Apply (6) with $u>Bp+6$.
The errors summed over all sites tend to zero.
The output here consists only of single fields and
numbers in the chosen region.
For the complementary profile fix $j$ first. Every
configuration in its support splits into two nonempty
groups at distance at least $a_j/p$. Indeed join
positions closer than $a_j/p$. If the graph were
connected every point would be within $a_j$ of the
first. Use a finite partition in product neighborhoods
that keeps the groups positively separated. Within
each approximate the smooth joint profile by finite
sums of products in the required topology, using
a Fourier series on a box and smooth cutoffs.
The starting subtractions of Fixed period §3 factor
on disjoint groups, including the scalar correction,
so each term is a product of two shorter completed
products, with its field-order sign. First approximate
one by the induction hypothesis with the other in
every exterior. Then approximate the other with each
of the finitely many resulting separated words in
the exteriors. The approximations stay in the two
disjoint neighborhoods. At fixed $j$ their tolerances
can be arbitrarily small. This proves the simultaneous
approximation, by taking $j\to\infty$. It preserves
parity throughout.

With $W=1$ we obtain the full Hilbert space by closure.
For (1) take the unit and the four shells as the finite
list of exteriors, choosing $\mathcal U$ where $f=1$
with positive distance from all differentiated profiles.
For a separated approximant $E$, Local flux (2) and the
signed sum give the vector equality
\[
                       [q_\alpha E]
                  =[J_{\mu\alpha}(\partial_\mu f)E].
\]
In fact test against separated reflected words, which
are dense, using the shell before the product. This
also holds for the opposite chirality. The simultaneous
approximation now converges on both sides in the closed
charge graphs, proving (1) on every completed smooth
product. Its image is in $\mathcal D$ since the added
smooth label has separated support. The translation
derivatives act by differentiating the joint tests, so
$\mathcal D$ is invariant under them as well. It is
a core since it contains $\mathcal D_s$ and lies in
all the indicated domains. The vacuum lies in the
kernel of the adjoints and the charges. Taking the
vacuum pairing in (1) gives a zero total Ward sum
even on completed products. Any compact product with
an enclosing cutoff may be translated to positive
time before this test.

On the actual lattice this total insertion is the limit
of the shell observable of [Ward density §2](ward-density.md)
with **all** the spectator counterterms. Changing its
enclosing cutoff uses [Full divergence (1)](full-divergence.md)
on the difference, first at fixed period with error
$C_{d,f,W}a_N^{1/2}$. For joint profiles the extension
follows by the same finite-order bounds and smooth
approximation after the cutoff limit. One then takes
the selected infinite-period limit. No estimate uniform
in a growing period before removal of the lattice spacing
is needed. The total insertion has no residual term in
the vacuum pairing or in the brackets (2).

For example, on this same core the Euclidean field
insertion with a time displacement $\tau$,
$\mathcal O_g[F]=[O(g)T_{\tau e_4}F]$ for
$\operatorname{supp}g\subset\{0<x_4<\tau\}$, is
well defined and closable. Translate the reflected
matrix element back by $\tau$. The adjoint pairing
on the other side uses the reflected translated
field and the same positive shift, with the graded
reordering sign. This proves null descent and gives
a dense adjoint domain. Splitting the shell in (1)
between the two supports gives its graded commutator
with $Q_\alpha$ as the same insertion of
$\sqrt{2/a}\,q_\alpha O$, and the reflected formula
for $Q_\alpha^*$. This concerns a separated
insertion on the domain, leaving the distribution of
individual contact terms *inside* a completed product
to be determined.
