# Scientific review of the local two-equation coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2
and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root
wrote the proof. I am OpenAI Codex GPT-6 /root/folded_review,
a distinct same-family internal AI reviewer. I also reviewed
Amplitudes, Short, Cover, Passage and parts of the microscopic
insertion argument.

**ACCEPT [Local (1)–(7)](overlap_coincident_marks_local_dec26.md)**
at **63265d27875b070485be750f12df15deb2480396** for the stated
real massless adjoint Majorana overlap with periodic SU(2) links,
four antiperiodic spin directions and trivial center background.
I checked twenty local inputs on **6b8129599be07d81a408bdfa4b62d08da38f1144**
and the additional [Joint](overlap_coincident_marks_joint_dec26.md)
**a3348140cdf037f67baf19cd973978ded77665be**, separately
[reviewed](overlap_coincident_marks_joint_review_dec26.md)
**47e5108b609d160cd1f5920046d5e1cdea2aa53a**. All 21 pins matched.
Fourteen also matched main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, §7.1, (118.11)
and Proposition 118.6 and Lemma 118.7 on pp. 954–955.

## 1. Signs, units and the projection

In [Family (1)](overlap_mixed_family_dec25.md)
**5f0685ba0bccbb970885783c60819db6a08d3579** a cell of side
$b=u/a$ has equation weight $u^{3/2}\sqrt b\,b^{-2}=a^{3/2}$
per site before the kinetic operator. Pulling back the root
source gives the transposed connector first and then the
transposed smaller tree. The color matrices commute with
$C^{-1}$. In Joint (2) the two singleton factors have sign
minus from crossing the second source through the first odd
factor. The pre-centering bilinear has sign plus. The weights
are $(a^{1/2}a^{3/2})^2=a(a^{3/2})^2=a^4$. The two-current
top is three, so Products (4) and Comparison (2) give a
site-independent bilinear with profile order zero.

For a common prefix rotation $R$ take the two transported
clover columns $Q_{v,z}U_{1,\alpha}(z)$ and
$Q_{v,z'}U_{2,\beta}(z')$. The Haar second moment in
Source (6) applied to these two columns gives the root metric
times $J_{\alpha\beta}(z,z')/3$. Reordering the two surviving
odd variables subtracts $J_{\beta\alpha}(z,z')$ at those same
ordered sites. No conjugation or unordered-site divisor enters.
For the bilinear at one site, orthogonality cancels both
transports before any average, retaining the full $B_{\alpha\beta}$.

With $D_*=\lceil y^6\rceil$, two deleted endpoints cost
$a^4a^{-2}$ up to polynomial factors in $y$ and the losses
of (2). The two-cycle across cells costs at most
$C_\epsilon a^{1-\epsilon}$ and its near-walk part at most
$C_\epsilon a^{3-\epsilon}$. On the remaining one-cell paths
the clovers are two excluded windows for Source §2. The
common prefix replacement uses one sample on both traversals.
Only after contraction is the extra insertion a singlet in
one window of radius $2D_*+C$. This fits the exclusions of
Graph §3, including the endpoint rotations there. The larger
cell connectors can then be multiplied back on $W$.

For the remaining intermediate lengths take no original
coordinates and $j_U=0$ in Probes (2)–(3). Neither a
physical hit nor the factor $M$ of Passage (2) is present.
Excluding the endpoint balls keeps the two clovers fixed
on the selected bonds. Their bound is paid once. The
factor $a^4$ cancels the first site count and
$(1+y)^{24}\exp(C y^{1/10})$ fits the segment gain
$y^{-\lceil y^{1/5}\rceil/32}$. This estimate is on $A$
after removing the measured products.

## 2. The gauge insertion and (6)

Marks §2 explicitly permits the zero-slot input with its
full support. Here the clovers vanish at identity and the
insertion is an even singlet. Its six differentiated products
cost a polynomial in $1+h_c$ and the two numerical envelopes.
A failure retains its assigned flag and the other predicates.
The walk cover is bounded by $C(1+h_c/b_N)$ with the two
fixed clover stencils included. In Cover (6) the initial slot
term disappears. The real marginal, rooted sums and later
slot estimates are unchanged. With the single square-zero
label, the initial total weight $a^4(d/a)^4=d^4$ and the
fixed polynomial endpoint count leave logarithmic costs bounded
by $C_\delta y^\delta+C(1+y^{14/15})+C(1+\log y)^2$
through the first $m$ steps. For fixed $0<\delta<1$ these
cost at most $C_\eta M^\eta$ for every $\eta>0$.

For the remainder use [Local §2](overlap_joint_schedule_local_dec26.md)
**b2fa9955f2a05b98345fa2e6112b989148dfae21**. There is one marked
input. The sum over all anchors already counts the children.
The even bound $C_jL^{-3}$ includes open pairs from the
background. A short scalar uses the constant extraction
and the failed-mask correction of Marks (2). On the
nonconstant part the first invariant gauge term needs two
curvatures. Paired §3 permits $C_j\le L^{1/j}$ and there
are only finitely many levels at bounded index. Explicitly
$$
 M^{2\eta}M_{s,N-m}^{-3}
   =M^{-3+2\eta}M_{0,s}^3 M_{N-m,N}^3.
$$
The last ratio has logarithm bounded by $m\log L_N$, whose
ratio to $\log M$ tends to zero. Thus the nonscalar remainder
at fixed $s,d$ costs $C_\epsilon a^{3-\epsilon}$ in the full
output norm, using the absolute unmarked sums of Limits (1).

All extracted numbers add because the label squares to zero.
Their sum multiplies the exact unmarked density. Empty-output
evaluation and integration have norm at most one. By unit
mass of the conditional kernels this evaluation gives
$\langle Y\rangle_0$ on the original insertion and one on
the unmarked marginal. Consequently the correction replacing
the scalar sum by $\langle Y\rangle_0$ multiplies the preceding
error bound by at most $1+\|\nu^\varnothing_{s,N}\|_{\rm TV}$,
bounded by Retained (1). This proves (6). The empty unmarked
coefficient is nonnegative by the paired block calculation
of Words §2, including the vanishing sectors. Its mean on
the clovers uses the original interacting law. The Haar
factor in (5) concerns the measured graph only.

## 3. Subdivision and the criterion

On an aligned ternary subcube the high digits give its
common prefix and the lower digits give the actual paths
from its corner. A crossing pair forces the first site
within $2h_c$ of a subcube face. The fraction is at most
$16h_c/n$ by the four coordinate strips. Translation of
each remaining relative pair uses the unmarked change of
variables in Translations (3), with determinant one on the
twelve spin-color slots and the lifted signs. No translation
of a fixed coarse sampling history is required. Each subcube
has volume $(an)^4$. The site weight divided by this volume
is exactly $n^{-4}$. The three errors have factors
$a h_c,h_c/n,an$ respectively, each with at most
$C_\delta(1+h_c)^4\exp(C_\delta y^\delta)$. Since
$\sqrt M/3<n\le\sqrt M$, they fit $C_\epsilon a^{1/2-\epsilon}$.

For sufficiency the coefficients of the elementary polynomial
and all connector products are bounded on the fixed graph.
For necessity the [joint family](overlap_joint_schedule_limits_dec26.md)
**61cffc261002b5877ff8a6035100c614e8fbff8b** includes every
spin and color component. Choose the two independent equation
sources in one least-width cell, one common color, and take
the two columns of $C$ for the desired increasing pair.
The induced two-spin minor is one on that pair and zero
on the other five. Two equal real smooth profiles supported
inside the cell can have strictly positive integrated square.
At empty ordinary and auxiliary degree the elementary factor
has no pure equation term and the unmarked mass is one.
This isolates each coefficient of (7). Necessity uses the
full family of tests, including two equations.

I used **git hash-object**, **git ls-tree**, **git rev-parse**,
**git merge-base**, **sed**, **grep** and **python3 -I -B -W error**
via stdin. Averaging over the 24 orientation-preserving signed
color permutations checked 1,584 exterior coefficients with
complex integer rows. Conjugating a row changed 432 results
and inverting the suffix rotations changed 342. All 36
two-spin projections agreed. In both coordinate orders at
width nine, subdivision into side-three cubes preserved the
suffixes of 1,062,882 ordered pairs, including 118,098 with
an empty suffix. Four exact subcube mass identities and
190 boundary bounds also passed. These finite checks test
the algebra and geometry.

The result identifies the obstruction at fixed period, level
and widths. Neither boundedness nor vanishing of the six
numbers follows from (2). Their actual asymptotics remain
open. I assign no grade and make no formal verification or
mass-gap claim.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
