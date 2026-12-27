# The action of a separated supercurrent flux at fixed period on the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§16.1, 48, and Proposition 118.6 and
Lemma 118.7 on pp. 954–955. Keep the order
of the parameter choices, common draws and
the ordered numerator transfer of the cited
estimates. No constants of the SU(5) construction
are assigned to the adjoint law.

* [Action (1)–(19)](overlap_supercharge_action_dec25.md)
  **407b0cef3ceed85256150d3a01715276e270ec4a**.
* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Matching §1](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Pairs (1)–(5)](overlap_current_comparison_pairs_dec26.md)
  **afee01fdb6a2ebaca66c442a0aa0c946d896894d**.
* [Fixed marks §3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Derivatives (1), (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Contacts §4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Joint (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (2)–(3)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.

## 1. Claim and the order of the argument

Use Common on the massless SU(2) adjoint
Majorana trajectory, with spin antiperiodic
in each direction, periodic gauge links and
trivial center background. All components
and their saturated coefficients enter the
same integral. Here take a **fixed** selected
physical period $d$. Number the levels of
the increasing schedule from zero through
$N$ and use the cutoff limit $\omega_d$.
Write $M_{i,s}=a_i/a_s$, $i\le s$, as in
Columns, and $L=L_{s+1}=M_{s,s+1}$ on
one step. Include the pre-ratio constants
of this calculation in Common §1. Only
the weight bounds through four are used
for the special linear estimates.

Let $J_{\mu\alpha}$ be any spin component
of a conserved covariant current in the
space $V_{7/2}$ of curvature–gluino fields
in this scheme. Use either output chirality.
Take a bounded sequence of reference
coefficients with that limit. Conservation
at fixed period means that the expectation
of $J_{\mu\alpha}(\partial_\mu f)$ vanishes
beside every word separated from the support
of the smooth profile $f$. The direction
slot is paired with the Euclidean gradient.
No conservation at the bare cutoff will
be needed. The words $W$ here are arbitrary
fixed finite products of the physical
polynomials of Products, with their
subtractions, derivatives and coincident
points, and any fixed buffered centered
auxiliary observations of Limits.
A separated set avoids the supports,
the reads and the buffers of $W$.

For $w=3$ or $7/2$ let $O(v;g)$ be the
corresponding bilinear or current component
in reading coordinates per unit physical
volume, with smooth profile $g$. Use
profiles in a chart on the torus with
the prescribed spin lifts. Take a smooth
$f$ equal to one near $\operatorname{supp}g$
and with $W$ separated from its support.
As in Action (2), connected across a
bracket and $W$ means
$$
 \omega_d^{\rm c}([A]W)
      =\omega_d(AW)-\omega_d(A)\omega_d(W).
$$
Consider the flux
$$
 X_\alpha(v,g;W)
       =\omega_d^{\rm c}\big([J_{\mu\alpha}
                    (\partial_\mu f)O(v;g)]W\big).                 \tag{1}
$$
By conservation this is independent of
$f$ in the indicated class since the
difference vanishes near $g$ and the
spectators. The same assertion on
overlapping charts uses the sign of the
spin transition of the flux.

**Proposition.** For all these tests the
flux is evaluation on a single local
field, modulo the common kernel of
connected separated evaluations, in
the following coefficient spaces of
Action (1),
$$
 \begin{array}{c|c}
 w&\text{output coordinates}\\ \hline
 3& V_{7/2}\\
 7/2&\mathcal V=V_3\oplus V_4\oplus(V_3\otimes\mathbb R^4).
 \end{array}                                                      \tag{2}
$$
The last summand is the bilinear on
$\rho_0\partial_\mu g$, with the length
$\rho_s=b_s^2 a_s$ of Columns (1).
In this auxiliary calculation keep the
**whole** $V_4$ column, prior to the
external choice Derivatives (8). The
redundant columns are used as internal
linear coordinates. No equality of an
independently fitted derivative column
to a differentiated lower field is
being assumed. Section 5 below describes
the precise interpretation of this
statement in the limit. For the charge
two vector output the elimination of
the extra coordinates is a separate
rank question.

We prove the proposition by first
approximating at resolution $q$ uniformly
in the cutoff at fixed $d$, next taking
the cutoff limit, then letting $q$ increase
**at that period**. A bounded coefficient
map in the period is not a hypothesis.
This is useful when the external fields
in $W$ have unbounded possible weights
but a finite list has been specified.

## 2. The localized pair

Take fixed smooth profiles $\chi,\phi$ of
compact support as in Action (5), with
$\phi=1$ on a neighborhood of
$\operatorname{supp}\chi$ and
$$
      \sum_{\substack{k\in\mathbb Z^4\\\mathrm{grid\ translates}}}
                           \chi(\,\cdot-k)=1 .
$$
For example divide a positive bump on
the unit cube with slightly larger support
by its positive periodic sum. One may take
both profiles invariant under the signed
permutations by using a centered cube and
an invariant cutoff. On the full level-$q$
grid in the torus put
$f_x(y)=\phi((y-x)/a_q)$,
$\chi_x(y)=\chi((y-x)/a_q)$ on the local
lift at $x$. Use one lift for both tests.
When $g$ is the variable in the **output**
field, it carries the product spin sign
of the pair. Take its value in this
lift to form $\chi_xg$, then extend that
test with the sign of the second field
and $f_x$ with the sign of the current.
Changing the lift of $x$ multiplies the
pair by one, since the output transition
is the product of the two input transitions.
On the original chart one may simply
take the ordinary profiles there. For
large $q$ only its interior lifts are
needed on the support of $g$.

The difference of the cutoffs in (1)
is then zero near each localized second
factor. At the **cutoff limit**, for
all sufficiently large $q$ depending
on $g,W$,
$$
    X_\alpha(v,g;W)=
     \sum_{\substack{x\\\mathrm{level}\ q\ \mathrm{sites}}}
         \omega_d^{\rm c}\big([J_{\mu\alpha}
             (\partial_\mu f_x)O(v;\chi_x g)]W\big).               \tag{3}
$$
Terms disjoint from $g$ are zero.
At finite $N>q$ estimate the right
side without invoking this identity.

Use $\epsilon=1/100$ and the majorant
$p_q=\exp(C(1+\log\log x_q)^3)$ of
Pairs, with $x_q$ the scale of Step.
The constant $C$ may increase finitely
often. It is independent of $q,N$.
For unit bounded input vectors
the two singleton sizes at $q$ are
bounded, respectively, by
$$
 C a_q^{-1}M_{0,q}^{-1/2+\epsilon},
       \qquad C M_{0,q}^{w-4+\epsilon},
$$
apart from $p_q$, by Columns (8) and
Products (3). Write $P_q$ as in
Action (6), with the actual mesh ratios,
$$
                 P_q=M_{0,q}^{w-7/2+2\epsilon}.                   \tag{4}
$$
The product of the displayed sizes is
$C^2 a_0^{-1}P_q$. The fixed $a_0^{-1}$
is part of the constant. In connected
terms with both labels one may balance
each size at $P_q^{1/2}$ by reciprocal
rescalings. This rescaling changes no
product or field normalization.

Measure the dependence on $g$ by the
profile norm of Columns §1 with, say,
six derivatives. The supremum is
**inside** the sum over entries.
At $s\ge q$ the ratio
$\rho_s/a_q=b_s^2/M_{q,s}$ is bounded
by $C b_q^2(1+\log M_{q,s})^4/M_{q,s}$
by Pairs §2. Hence all six weighted
derivatives in the multiplication by
$\chi_x$ cost at most $p_q$ and the
current test costs at most $p_q/a_q$.
The same bounds hold on the ratios of
the input and output unit balls by
$\rho_{s+1}/\rho_s\le4/L$ and the actual
choice of $L$. Exactly one factor in a
connected term acts on $g$. The other
profile factors are numerical inputs.
Thus the estimates of Pairs §2 apply
with this inside supremum. Both
supports lie in a fixed multiple of
the unit ball in the scaled variables
and their distance is bounded below
there, uniformly over the tests $g$.
Changing that ball size and separation
changes only the fixed covering and
exponential constants.

## 3. Extracting one field

Use connected arrays in the exponent of
Products. For each $x$ keep the two
special labels of (3) in their order.
Write $A_s^o(x)[g]$ for their nonscalar
joint array at root $o$, before introducing
$W$. The scalar and the product of two
singleton arrays will be accounted for
separately. In the source-exponent
convention a cluster replacing the pair
has the parity of the sum of the two
input parities. To see the sign, put
its formal source in the ordered position
of the pair. In Reflection (14) a list
with $b$ odd labels has field operator
$\mathrm i^{b\bmod 2}$ times the
coefficient with the sources on the
left. The exponent $b\bmod 2$ is the
same after this replacement. The
interchange of the two odd sources when
the second label is a current has already
been included in that coefficient. Thus
the joint array can be subtracted from
a one-label array in the same convention,
also in the presence of further sources.
There is no extra minus on the replacement
of two odd labels by one even label.

For $s\le q$ let
$$
    K_s^o[g]=
       \sum_{\substack{x\\\mathrm{level}\ q\ \mathrm{sites}}}
                     A_s^o(x)[g].
$$
It has only the one variable profile $g$.
Its entries read that profile on the
descendants of their support. All roots
at level $s$ differ by translations of
the full grid at $q$. Hence all readings
of $K_s$ are common in the respective
root frames. No averaging of the field
positions in $W$ is made.

For $s\ge q$ Pairs (3)–(4) give the
per-root bounds
$$
  p_q P_q^{1/2} M_{q,s}^{-9/20}
     \quad\text{and}\quad
  p_q P_q M_{q,s}^{-7}
$$
on a balanced singleton and the joint
array. These are the undifferenced
bounds only. For different weights take
the product of the two singleton bounds
in the forcing of Pairs (4). The worse
one-label exponent is the current
exponent there. An odd output has an
even better linear multiplier than an
even one. The joint starting term is
zero, including for two currents, since
$\partial f_x$ and $\chi_x$ have disjoint
supports. The scalar increment obeys
the same bound. At $s=q$ the total
over roots for one center $x$ is at
most $p_q$ times the corresponding
size, by the root count in Pairs §2.

Let $\mathcal T_s$ denote the linear
step summed over the children and $B_s$
the sum of the quadratic forcing for
the two labels. For $s<q$ the two
balanced singletons for a fixed $x$
each obey, in the **sum** over roots,
$$
     p_q P_q^{1/2} M_{s,q}^{-29/10}.
$$
Indeed a linear step on total norms
costs at most $C_jL^{-3}$, as in Pairs
(5). The profile of the second is
already inside the functional and
only $g$ is tested anew. Its unit
ball at $s$ restricts to the unit
ball at $s+1$. For the count per output
root in the forcing, a term of cover
$n$ sees at most
$C M_{s,q}^{4}(1+n)^4 b_s^4$ centers
$x$, by the physical diameter bound of
Columns §3 and the supports of the
two fixed scaled functions. In fact
the positions from either label must
be within $C a_q$ of that center in
the lifted metric. Spend spare cover
on $(1+n)^4$, also for the sum forming
$K_q$. The change $s+1$ to $s$ costs
at most $L^{29/5}$, absorbed by $p_q$
since $s<q$. Consequently
$$
 \begin{split}
  K_s&=\mathcal T_sK_{s+1}+B_s,\qquad
                       |K_q|\le p_qP_q,\\
  |B_s|&\le p_q P_q M_{s,q}^{4-2(29/10)}
              =p_q P_q M_{s,q}^{-9/5}.                            \tag{5}
 \end{split}
$$
These last bounds are per root.

Use the readings $\mathcal P$ and
diagonal lift $\mathcal D_s$ of Columns
for **one** profile through weight
$\bar w=w+1/2$. The spaces are precisely
(2). Denote by $\mathcal M_s$ the
averaged transport in Columns (6).
At $q$ put
$c_q=(\mathcal P\mathcal D_q)^{-1}
                  \mathcal P K_q$,
$Q_q=K_q-\mathcal D_q[c_q]$.
At each $s<q$ take
$$
 \begin{split}
 z_s&=(\mathcal P\mathcal D_s)^{-1}
        \mathcal P(\mathcal T_s Q_{s+1}+B_s),\\
 Q_s&=\mathcal T_s Q_{s+1}+B_s-\mathcal D_s[z_s],\\
 c_s&=L^4\mathcal M_s c_{s+1}+z_s .
 \end{split}                                                       \tag{6}
$$
Thus $\mathcal P Q_s=0$ and $K_s=\mathcal D_s[c_s]+Q_s$.
In particular when $\bar w=4$ remove
also the first profile readings in
the bilinear. Keeping only constant
field tests would not give the next
bound.

Since $\bar w$ is $7/2$ or $4$, the
linear factor on the complement,
including projection costs, is at
most $C_j L^{4-(\bar w+1)}\le
C_j L^{-1/2}$ by Columns (3). At
each index take $C_j L^{-1/8}\le1/2$,
including the neighboring constants
as in Step §1. In the bound multiplied
by $M_{s,q}^{3/8}$ this gives a factor
$1/2$. The rescaled forcing is at
most $p_qP_q$ by (5). Descending
summation yields
$$
         |Q_s|+|z_s|\le p_qP_qM_{s,q}^{-3/8},                     \tag{7}
$$
where $z_q$ is omitted. This proof
is on the unit ball of variable
profiles with the indicated inside
supremum.

Use the ordered products $\mathcal L_{s,i}$
of Columns (7). The vector $v_q$ below is
a **root** coordinate, as in Action (11).
Equations (6) imply
$$
 \begin{split}
    v_q&=c_0
       =\mathcal L_{q,0}^{-1}c_q+
          \sum_{\substack{0\le i<q\\\mathrm{levels}}}
                    \mathcal L_{i,0}^{-1}z_i,\\
    c_s-\mathcal L_{s,0}v_q
       &=-\sum_{\substack{0\le i<s\\\mathrm{levels}}}
                     \mathcal L_{s,i}z_i .
 \end{split}                                                       \tag{8}
$$
The matrices need not commute. In
the second line use
$\|\mathcal L_{s,i}\|\le C M_{i,s}^{1/100}$
from Columns (8) and
$M_{i,q}=M_{i,s}M_{s,q}$. The geometric
sum over $i$ has ratio at most
$3^{-3/8+1/100}$. After the final
lift this proves
$$
 \begin{split}
  |\mathcal L_{q,0}v_q|&\le p_qP_q,\\
  |\Delta_s|&\le p_qP_q M_{s,q}^{-1/3},
          \qquad
  \Delta_s=K_s-\mathcal D_s[\mathcal L_{s,0}v_q],
                         \qquad 0\le s\le q .                      \tag{9}
 \end{split}
$$
For each fixed $q$, $v_q$ is bounded
independently of $N$ and its dependence
on $q$ is at most polynomial in $M_{0,q}$.
Indeed each forward coefficient matrix
$L^4\mathcal M_s$ costs at most $C_jL$
by Columns (5)–(6) and $w_0\ge3$.
The root reading determines a physical
argument $a_0^{-4}v_q$ with the profile
derivative coordinate interpreted as
in (2). Crucially $v_q$ uses no test
$g$ and no other field. It is linear
in the given input $v$.

## 4. The estimate with a distant word

At the physical start denote by
$O(a_0^{-4}v_q;g)$ the one-label
insertion from (9) with its singleton
scalar subtraction. At finite $N$
we claim
$$
 \begin{split}
 \bigg|&
 \sum_{\substack{x\\\mathrm{level}\ q\ \mathrm{sites}}}
       \omega_{d,N}^{\rm c}
           \big([J_{\mu\alpha}(\partial_\mu f_x)
                      O(v;\chi_xg)]W\big)\\
 &\hspace{15mm}
       -\omega_{d,N}^{\rm c}
           \big(O(a_0^{-4}v_q;g)W\big)\bigg|
            \le C_{d,g,W} M_{0,q}^{-1/4}.                           \tag{10}
 \end{split}
$$
It suffices to take $q$ above the
fixed observing and reference levels
and the separation threshold, and
$N>q$ beyond the vacuum onset at $d$.
The constants can grow with $d$.
Here $J$ denotes its chosen bounded
reference representatives at the
cutoff. Use first the physical and
centered auxiliary marginal, with the
scalar correction on the spectators.
The latter have exactly the same
coefficients on both sides.

**Scalar subtraction.** In a nilpotent
source expansion subtract the entire
numerical term on just the two special
labels in the connected exponent,
summed over the steps. This operation
changes the expectation of the group
and $W$ by a number times $\omega_{d,N}(W)$,
and the expectation of the group alone by
the same number, with signs as at the
start of §3. The operation therefore has
no effect on the left of (10). One may
do the same on the one-label replacement.
The current has zero singleton scalar.
For a second label that is a bilinear
the **total** singleton subtraction is
zero in the translated convention, as
in Matching §1 of the comparison.
The intermediate singleton terms require
care. A subtraction or extraction on
just this second label could multiply
a single current with $W$. We deal with
these terms below. Scalar extractions
with a proper subset of $W$ are always
kept.

**An observing level.** Fix $r$ at or
above all auxiliary levels of $W$,
independently of $q$. Work with the
entire coefficient density at $r$ as
in Limits (1), keeping pending scalar
subtractions from the finite steps below.
For one localized singleton the sum over
roots of any one-step scalar extraction
below $q$ is bounded by
$p_qP_q^{1/2}M_{s,q}^{-29/10}$,
by the same total norm proof as for
the singleton. In the scheme before
translation correction, each such
singleton has its full scalar sum
subtracted by Products §4. At $r$ only
the pending terms on $s<r$ are left,
of total size at most
$C_r p_qP_q^{1/2} M_{r,q}^{-29/10}$.
For the translation correction on
a singleton, Translations (5) gives
the average of the difference of the
already subtracted expectation over
a terminal cell. That expectation has
the same bound by evaluating at $r$
with the vacuum and its fixed-period
bound of Limits (1). This argument
holds uniformly over these translations,
by the center-independent singleton
count. Thus a singleton scalar left
over at $r$ has the same small size
in either scheme. No estimate of
the uncombined scalar of all fine
steps in a spectator product is
being used. For two disjoint labels
there is no common translation correction.

**Mixed sets above the localization
level.** In connected coefficients let
a mixed set contain at least one special
label and a nonempty subset of the
physical labels of $W$. Take $q$
large enough that the profiles of the
special pair in every nonzero summand
are a fixed positive distance from
all these spectator supports. No
incident starting term involving both
sets of labels occurs. This includes
the one-label replacement. For $s\ge q$
use Products (10) first on the individual
terms. In this use of (10) all ordinary
fixed-order test norms of the two
scaled profiles cost only powers of
$M_{0,q}$. So do (8), the number of
centers at fixed $d$ and the reciprocal
balancing factors. The separation from
the spectators is uniform. Regard the
special pair as one group in applying
Products (10), allowing all internal
contacts of that group. Thus after
summing centers the mixed sets at
$q$ and their scalars from higher
steps cost at most
$C_{d,g,W}\exp(-c M_{0,q}^{19/20})$
with a decreased positive $c$.
The same estimate applies separately
to the replacement with $W$. Counting
the roots at each higher step costs
at most $C_d M_{0,s}^4$ already absorbed
in this estimate.

**Mixed sets below the localization
level.** We give the detailed induction
since an estimate on the pure pair
would not control the other connected
terms. Work with evaluated profiles
and exponent two. For a set touching
both supports, use exponent four in
a single output step and pass to two.
As in Products (10), this gives a
factor $\exp(-c M_{0,s}^{19/20})$ for
all $s$ above a fixed threshold. The
same gain holds after combining terms
with both special labels and subtracting
the replacement. Indeed each surviving
support of the combined input records
a descendant read of $g$ or its profile
derivatives, in addition to any incident
physical spectator. For the pure
difference (9) this follows from the
profile in its second summand and from
the factor $\chi_xg$ in its first.
For a one-special-label input the
center $x$ is one of those intersecting
$\operatorname{supp}g$. Thus the
requirement is kept under union and
parent placement, even on a sum from
which the disjoint starting terms have
been removed. No cover gain is required
when the spectator is purely auxiliary.

**Matching the coefficient operations.**
Use the same two formal source labels
also on the replacement. At the
microscopic start put its coefficient
on their ordered product, with no
singleton for either of those two
labels in this term. Their two formal
positions are at its one root. The
coefficient of that product acts on
the complementary spectator sources
exactly as a single occurrence, since
each original source has square zero.
In the signed difference at a step
there are two possibilities. If the
two labels have already joined, apply
the same linear-in-that-occurrence
map to the difference at its recorded
root. If they are still separate use
their two arrays in different incoming
parts. These terms occur only on
the pair side. This is coefficient
extraction prior to norm estimates.

One must align the placement in this
calculation. Keep all pure groups
and their original subtractions fixed.
For an output meeting a special and
a spectator group assign the output
among incident **input roots**, with
the same shares on the two sides when
the special occurrence is already
joined. For example assign the full
share to the parent of the input
containing the first special label
present. For a purely linear operation
use the parent as always. This is the
incident-anchor estimate of Fixed
marks §3 and Connected §1. It is a
choice in the evaluated expansion of
these mixed terms only. Their starting
counterterms vanish by separation and
no new reading, diagonal subtraction
or physical coefficient is defined on
them. The sum of the shares is one
before substitution, hence gives the
same integrated coefficient. Retain
the full recorded support, including
both original read points when present,
all tests and their changes. In the
estimates the distinguished input still
has at most $L^4$ child roots, and the
others use the identical hit bound.
In particular one does not subtract
two outputs computed with incompatible
anchor weights for a pair and a single
label.

We claim the following bounds up to a
factor $C_{d,g,W}$ for mixed arrays and
individual scalar increments, per root.
In the second line sum over $x$ and
subtract the connected term on the
replacement and the same subset of $W$.
$$
 \begin{array}{c|c}
 \text{special labels}&\text{bound}\\ \hline
 \text{one, fixed }x&
       p_q P_q^{1/2} M_{s,q}^{-29/10}e^{-c' M_{0,s}^{19/20}}\\
 \text{both minus the replacement}&
       p_q P_q M_{s,q}^{-1/3}e^{-c' M_{0,s}^{19/20}} .
 \end{array}                                                       \tag{11}
$$
Use a sufficiently small fixed $c'>0$.
For the lower finite set of levels one
can enlarge the constant. The initial
bounds at $q$ follow from the higher
step estimate. Induct on the number
of labels in the set and down the
levels. Each spectator-only input has
a fixed power bound in $M_{0,s+1}$
by Products (6). Every fixed power
of $L$, adjacent local constant and
scale polynomial is bounded by
$C M_{0,s}^{C}$ by Step (3)–(4).
The multiplier on a linear input
including children is at most $C_j L$
before spending cover. The costs from
shifting the weights in (11) by one
step are at most $L^{29/10}$. Thus for
large $s$ the weighted linear multiplier
is at most $1/2$ and the cover gain pays
all fixed powers at this step, retaining
the displayed exponential.

In the forcing with one special label
use its singleton bound or the first
line of (11) on a proper subset. With
both special labels in **one** part, the
corresponding forcing for the replacement
has exactly the same other parts and
coefficient operations by multilinearity
of Connected (2). Pair the two terms
before taking norms. The special part
uses (9) or the second line of (11)
on a proper subset. The count of centers
has already been used there. With the
special labels in **different** parts,
use the two one-label bounds. Even
counting all centers on this fixed
torus costs only
$$
        (d/a_q)^4=(d/a_0)^4 M_{0,s}^4 M_{s,q}^4 .
$$
The last factor leaves
$M_{s,q}^{4-29/5}=M_{s,q}^{-9/5}$.
The preceding $M_{0,s}^4$ and the
powers of $L$ from shifting by one
are paid by the mixed output cover.
These estimates are on a fixed list,
so each nonlinear term uses only the
already bounded proper subsets. Increase
the exponent constant in $p_q$ once per
such induction, without repeating that
loss in a linear step. This proves (11)
including its scalar version.

**Restoration.** For a fixed physical period,
summing the first or second line of (11)
over roots and over $r\le s<q$ costs a
constant times its prefactor with
$M_{0,q}$ in place of $M_{s,q}$. For
$\eta=29/10$ or $1/3$ this uses
$$
 \sum_{\substack{r\le s<q\\\mathrm{levels}}}
       M_{0,s}^4 M_{s,q}^{-\eta}e^{-c'M_{0,s}^{19/20}}
 \le M_{0,q}^{-\eta}
   \sum_{\substack{s\ge r\\\mathrm{levels}}}
       M_{0,s}^{4+\eta}e^{-c'M_{0,s}^{19/20}} .
$$
The last series is finite since
$M_{0,s+1}\ge3 M_{0,s}$. At $r$
one may remove the whole numerical
coefficient on just the joint special
pair or just the replacement in the
restored exponent, including anything
pending on the lower steps, by the
initial scalar observation. The original
subtractions on the spectators and the
singleton estimates just proved remain
in force.

Restore the coefficient of the full
word by the finite partition formula
at $r$. When both special labels are
in one part, subtract the replacement
there and use (9) or (11). With the
two in different parts apply the first
line of (11) or the pure singleton
estimate at $r$ twice and count at
most $(d/a_q)^4$ centers. All other
parts are bounded at this level by
Limits (1) and Translations (5)–(6).
The unmarked density and vacuum division
at fixed $d,r$ have the bounds in the
proof of Limits (1). Pair the resulting
whole coefficient with the bounded
fixed-level auxiliary observation on
its common draws. We obtain, for the
adjusted expression and for its value
with $W=1$, the bound
$$
        C_{d,g,W}p_q P_q
             (M_{0,q}^{-1/3}+M_{0,q}^{-9/5}).
$$
Subtract the latter times
$\omega_{d,N}(W)$ so that the entire
adjustment cancels. Since
$P_q\le M_{0,q}^{1/50}$ and
$p_q\le C_\eta M_{0,q}^\eta$ for
each $\eta>0$, this proves (10).
The argument also applies to a
bounded linear combination of
spectator words on a fixed finite
set of profile and vector spaces.
At the limit, applying Contacts §4
within $W$ merely replaces it by
such sublists with the indicated
profile derivatives or integrated
numbers. No changed block joins two
distinct separated supports here.

## 5. Taking the limits used in (10)

At each fixed $d$ adjoin for this
calculation only the independent
columns of $V_4$ as **linear probes**
on separated spectator words. Before
the external reduction Derivatives (8)
the proof of Limits (1) applies to
the unreduced columns, by Products
(3), (6), (8)–(10). In particular a
fixed root reading on $V_4$ has exactly
the required bounded density at each
fixed observing level. Including these
extra tests in the compactness argument
of Limits §2 gives simultaneous cutoff
limits. To spell out this use, add a
finite basis of the $V_4$ readings to
the dimensions in that countable
selection, with the same dense profile
sets. The compact conditional integral
from the next level acts on the full
ket and preserves the ordered numerator.
The estimates were prior to any pairing
with the auxiliary test. Thus convergence
in square integral extends to all bounded
Borel tests on that fixed history. Limits
on the prescribed list are unchanged.
Since only connected evaluations are
used on a single internal column,
any scalar choice on it cancels.
No volume or reflection assertion on
additional external fields is needed.

At each fixed $q,d$ take simultaneous
limits of the finite matrices
$v\mapsto a_0^{-4}v_q$ in (8), using
their bound after (9). The selection
can be made for all $q$, periods, spin
indices and the finitely many basis
vectors at once. There is no extraction
for $g$ or $W$. Write $\mathcal N$
for the common kernel in (2) of all
the linear functionals
$$
       \ell_{g,W}(v')=
          \omega_d^{\rm c}\big(O(v';g)W\big)
$$
on these fixed-period separated tests,
allowing all physical and buffered
auxiliary words. The kernel and the
maps below can depend on the period.
The derivative coordinates of (2)
use the original bilinear on the
differentiated profile. By (3) and
(10) the values of every $\ell_{g,W}$
on the limiting vectors at $q$
converge as $q$ increases to
$X_\alpha(v,g;W)$. The threshold
$q_0$ can be different for each
pair $(g,W)$.

In the quotient by $\mathcal N$ these
functionals span the dual by definition.
A finite subset is a basis. Convergence
on it implies convergence in that
finite-dimensional quotient. Evaluating
at every other $(g,W)$ gives a
unique linear action, written
$\mathsf Q_\alpha$ as in Action (15),
$$
   X_\alpha(v,g;W)
       =\omega_d^{\rm c}\big(
               O(\mathsf Q_\alpha v;g)W\big).                      \tag{12}
$$
For the other chirality it is
$\overline{\mathsf Q}_{\dot\alpha}$.
If the input has zero connected
separated evaluations, apply this
to the words with the extra separated
current and to that current alone.
The part with the input mean vanishes
by conservation. Thus (12) descends
also in the input. The actions are
equivariant for the proper signed
permutations on the lifted torus and
add the charge of the current modulo
four. Indeed the classes are determined
by all tests, the conditional laws and
placements intertwine those operations,
and the choice of a cutoff equal to
one near the inner profile is immaterial.
In particular one can move the central
chart using the common terminal grid.
Arbitrary continuous rotations on the
torus are not used.

Equation (12) proves the proposition.
If an identity obtained this way is
expressed solely in the physical
fields, one can apply Joint (1) at
that period. For fixed measured
arguments the auxiliary coefficient
is a bounded test in (12), with the
invariant averaging of Volume (2)
when color contractions require it.
Integrate it against the finite
measured coefficient measure on
each sublist in source order. When
using connected values, the subtracted
mean of the local bracket is the same
for every value of those arguments.
This does not require factorization
of separately centered measured
parts. Passing a resulting identity
to four-space still requires control
of the coefficients as $d$ grows.
The fixed-period quotient argument
alone supplies no such control.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
