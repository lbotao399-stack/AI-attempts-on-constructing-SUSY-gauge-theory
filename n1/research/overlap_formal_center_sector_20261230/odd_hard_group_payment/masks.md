# Failed masks and complete coverage at fixed output

Here a failed mask means an **output good-test difference**
meeting an actual flag. Remote failures and large Gaussian coordinates
inside the integration are handled [separately](integration.md).
Let $d(X)$ be the connected cover number at radius $b$ in the
output metric, $V_b=(2b+1)^4$. The hit at exponent $A$ is the
supremum over sites $z$ of the sum over full supports containing
$z$, with weight $e^{A d(X)}$ times each label's absolute majorant.
Use weighted suprema on the original branches with label, radii,
slot weights and tests as in Marked/step (S1). All additional
enlargements must be counted first. The fixed-$V$ final flag-read
fringe used solely for the last coverage predicate of N p. 160
does not create a new incompatibility. All numerical reads do.

## 1. Where the price comes from

Use [integration](integration.md) through (13) and the ordinary
exclusion restoration there. Denote the resulting original flagged
entries by $i$, with full supports $X_i$, nonempty assigned sets
$D_i$ and majorants $w_i$ before any mask change. Equivalently
start a later round with the preceding merged entries. Suppose
the hit of
$$
     w_i\,e^{W_i+\nu |D_i|}\ \text{at exponent } A+1
                  \quad\text{is at most } B .                     \tag{14}
$$
Here and below include the extra factors **inside** the supremum.
$W_i$ is the weight in (7) times $a$, or the single-step output
chord weight of (2). It adds on disjoint assignments at fixed
output. We have $\nu=c_L S^2$ and $B\le C_{L,h_*}e^{-c'_L S^2}$
with reduced rates. Such a tilt uses each *output seed* once.
Taking it on each mask would be incorrect.

For corrections $j$ with supports $Y_j$, let the hit of their
absolute values $f_j$ at exponent $A+2$ be at most $H$.
Include every sign and both tests in the exact expansion.
For $X\subseteq Y$ keep
$$
  \chi_X F=\chi_Y F+(\chi_X-\chi_Y)F,\qquad
  \chi_X c=c-(1-\chi_X)c .
$$
Evaluate the difference on the old good branch. For nonnested
supports pass through the union if both formulas agree on
the common domain. Use $\chi_X=1_{G_X}$. Each selected difference
has a failed flag in its retained support. Its sign in the
exponent is inherited from the unaltered expression. The
constant identity uses a numerical identity value, never a
value depending on a held repair tag. Its support stays recorded.
These are identities in the even exterior algebra with the
ordered source labels. Multiply the flagged gas by the correction
series. There is no logarithm of a forced gas.

## 2. A bound allowing large hits of failed masks

Let $\lambda\ge1$ satisfy $\lambda H\le\nu/2$. Give each
occurrence a counting weight $\lambda$. Form one vertex from
an original flagged entry and all the mask occurrences assigned
to it by the rule below. At exponent $A+1$, with retained
weight $W_i+\nu |D_i|/2$, the hit of these vertices is at most
$$
                   R=B(1+V_b\lambda H).                          \tag{15}
$$
Consequently for $d_0=4V_b$ and $d_0 R<1$ the connected merged
hit at exponent $A$ is at most
$$
          R/(1-d_0 R).
$$
The part with at least $j$ failures for $j\ge1$ is bounded by
$$
 \lambda^{-j}\,
 \frac{B(1+V_b)\lambda H}{(1-d_0 R)^2}.                           \tag{16}
$$
In particular this is an estimate before summing over the
containing positions. It allows $H$ of order $S^2$ with small
fixed prefactor even when $4V_b H$ is large.

**Assignment and divisors.** On a legal assembled packing,
give each correction to the original entry with its first
witnessed flag in a fixed physical order. The first flag is
chosen among failed sites explicitly tested by that occurrence.
The original assigned sets partition the covered flags. Keep
the entire occurrence and all of its other intersections.
An occurrence assigned to $i$ meets $X_i$, so these vertices
are connected. Collapsing each to one vertex preserves
connectivity of the full union. It never deletes the disjointness
test on the original $X_i$. Retain negative predicates too.
Any additional flag in a merged support has its owner already
in that component, by overlap. A disjoint component cannot
change the chosen owner. Conversely unpack the vertices with
their incidence tests to recover the original assembly.
Several identical copies carry the same test and same owner.
The exponential divisor on a numbered list splits into the
product of owner divisors, by interleaving the owner lists
in order. The same majorant covers distinct-label expansions
by forgetting the restriction after inserting the divisor.
This argument applies separately to each exponential and
then by the multinomial rule to their sum. An original
flagged entry is a nonrepeated object. Numbering the original
family costs its own factorial, canceled in the tree sum.
No sum over unobserved orders is made.

**Ordinary hit.** Now relax restrictions for a positive bound.
For a fixed $i$ sum all corrections meeting $D_i$, with the
spare exponential still included. This is at most $H |D_i|$.
Their series costs $\exp(\lambda H |D_i|)$, paid by the
released part of (14). A hit $z\in X_i$ thus costs at most $B$.
For a hit $z\in Y_j$ point one such occurrence, removing one
factorial position. For each of at most $V_b d(Y_j)$ possible
owner sites sum original entries there with all the other
occurrences as above. This costs at most $B$ per site. The
spare unit on $Y_j$ pays $d(Y_j)$ by $v e^{-v}\le1$.
This proves (15). All these majorizations are labelwise.
For the summed suprema one can use the union of **possible**
witnesses within $Y_j$ in the last count. At a fixed owner
use incidence to its fixed assigned set. No field-dependent
choice of an entire family of maxima is necessary.

**Pointed bound.** Require one occurrence of a subfamily of
hit $H_m\le H$, with $H_m=H$ allowed. Write $h=\lambda H$,
$h_m=\lambda H_m$, $d=|D_i|$ and $s=\nu/2-h/2$. Take
$\nu\ge4$ after delay. Then $s\ge1$ and $h\le2s$. For
each correction $e^{-d(Y)}$ and $d(Y)e^{-d(Y)}$ are at most
$1/2$. Thus the unpointed sum leaves $e^{-sd}$ after the
flag charge. At $z\in X_i$ point a subfamily occurrence at
cost $B h_m d e^{-sd}/2\le B h_m/2$ uniformly in $d$.
A hit on a subfamily correction costs $BV_b h_m/2$.
If the hit lies on a different correction at the same owner,
point both occurrences. The uniform cost is at most
$BV_b h h_m d e^{-sd}/4\le BV_b h_m/4$ by $sd e^{-sd}\le1/2$.
Thus a vertex required to have a subfamily occurrence has
hit at most $B(1+V_b)h_m$, including hits on unmarked siblings.
Mark one such vertex among the $k$ positions of a rooted
intersection tree. The hit root need not be that vertex.
By the tree calculation of (13) this gives (16) using
$\sum_{k\ge1} k(d_0R)^{k-1}=(1-d_0R)^{-2}$.
Remove $\lambda^j$ only at the end. This avoids any assumption
of one fresh flag per failure. The same proof covers a marked
subfamily by pointing one of its occurrences, with its own
hit in the numerator and the total hit in (15).

In particular the actual fixed number of mask rounds can
reserve its cover units and fixed fractions of $\nu$ in
advance. For masks meeting only hard sites the same proof
can spend part of (11) in place of part of $\nu$. Before taking
the supremum, separate each label by the actual hard subset
$H_i\subseteq D_i$ according to the incident face tests. Retain
these tests. Their multiplicity $2^{|D_i|}$ fits a further fixed
fraction of the ordinary flag reserve. Assign these masks to
the first qualifying hard site and use $H_i$ for the owner sum.
No supremum over variable memberships is moved past a sum. If $H=0$
there is no nonzero correction. The unweighted criterion
$H=o((1+b)^{-k})$ for every fixed $k$, used in N p. 160,
is more than sufficient here.

## 3. Which corrections are covered

At fixed reserved exponents write $P_b=C_{L,h_*}(1+b)^C$
and $P_s=C_{L,h_*}(1+b+S)^C$, with fixed powers that can
increase between lines.

* Startup uses A/startup 138–187,308–326 at value hit
  $P_b y t^3$. Inside a distinct-label expansion use
  $|e^F-1|\le |F| e^{|F|}$, losing a bounded factor after delay.
* The short principal comparison moves to a common ball of
  radius $C b$ on an injective lift (Marked/step 259–280,
  A/division_linear 117–168). Its difference uses the
  rough bound $P_s D_{\rm in}$ for a marked input of cost
  $D_{\rm in}$. Indeed the pre-cancellation formula uses
  (13)'s ordinary component bounds and Rows (13) with no
  gain from an identity germ. Each additional ball costs a
  fixed cover increment, with $C_L(1+b)^4$ possible nearby
  anchors. Rearrangement of short scalar constants
  (Marked/step 337–347) costs the same. The rescaling in
  [integration](integration.md) makes this hit small.
  With a single incoming occurrence the marked failed-mask
  contribution after restoration is therefore
  $\le P_s D_{\rm in} e^{-c_L S^2}$ by (16) at $\lambda=1$,
  with a polynomial in $1+y$ allowed instead at raw birth,
  also if its original entry already carries the mark by
  the ordinary distinguished-vertex bound.
* For the wave use A/wave 149–163,200–206,293–319. Keep the
  plus sign on the missing unmasked graph path times the wave.
  Also keep the opposite of the relocated short and long
  difference on a failed larger test. The path reserve,
  slot costs and full enlargements give $P_b h_*^2|\zeta|$
  for the former and the corresponding rough small-coefficient
  hit for the relocation. Use A/reset 73–81,167–186,244–278
  for the signed classical and clover adjustments on A's
  fixed subtractions. Both direct clipping discrepancies and
  the relaxed selectors stay attached. The latter have the
  two true-length reserves. At fixed $L$ the indicated
  enlargements and the price $|d_{\rm loc}|+|d_q|\le C_{L,h_*}/S_{x_s}$
  give at worst $P_b(\alpha+1/S_{x_s})$ for the reset changes,
  where $\alpha$ is the regular normalization cost of A/reset.
  The original A fit and bounds on these scalar adjustments
  are inputs here. No flux-specific fit is part of this proof.

Only value bounds are used on these forced outputs. The
derivative estimates for the regular coefficients producing
the corrections must be made on their own domains. Arbitrary
new families require the full hit hypothesis of §2.
