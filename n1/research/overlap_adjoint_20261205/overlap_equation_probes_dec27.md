# A single microscopic force with growing lists of elementary probes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(6)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Startup (1)–(3)](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Rows (1)–(3)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Breaking §§1–3](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Support §§2–4](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Transport (1)–(2)](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Contact (1)–(12)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Collar (1)–(4)](overlap_variation_collar_dec27.md)
  **30afa9221d0039ece64f9da0b28b25cc7f932016**.
* [Columns (1)–(7)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Marks §§1–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products (1)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Amplitudes (1)–(4)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Probes (1)–(10)](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Paired (1)–(5)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Squares (1)–(3)](overlap_coincident_marks_squares_dec26.md)
  **31f226116b807d4c9c47e16294f860d50a0b0911**.
* [Retained (1)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local §§1–2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Graph (1)–(3)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Rough §§1–3](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.


## 1. Insertion and assertion

Use the increasing schedule of Contact, the same
unmarked fit, almost-every-coupling and zero-energy
selections, and cutoff first at fixed selected period
$d$. Write $a=a_N$, $M_{i,s}=a_i/a_s$, $m_s=M_{0,s}$,
$M=m_N$, $H_s=M_{s,N}$ and
$y=x_N=x+(11/(3\pi^2))\log M$. Let $h_N,t_N$ be
the slot and link units and $S_N=\exp((\log\log y)^2)$.

Take one insertion $U$, **linear in the original
centered letters**, at the microscopic start.
The following list suffices. Use a smooth physical
profile in bounded sets of the Columns test norms,
with the appropriate lifts. The fields have both
their original charges unless projected.

* The first five rows $b_i$ in the table of Rows,
  the full gluino equation $\mathcal E_1$, or the
  clover divergence $O_1$ of the current.
* The Wilson force $G_W$, collar force $G_w$ or
  centered difference of the clover $O_3$ of Support.
* Either current of Breaking on a fixed smooth
  profile derivative in the units of Contact §2.

Use on the site rows $Z_N=k_1/(a_N\Lambda_N)$
with $0<k_1\le1$ of Rough. Allow linear combinations
of the indicated normalized insertions with coefficients
bounded by $C_\delta\exp(C_\delta y^\delta)$ for
every $\delta>0$. For the last item this includes the
two physical projections in Contact. In the first
two items the bounded local root masks of Support §2
can also be used, with their good and failed placement
and the original signed symmetries. The row of three
letters in the last part of Rows is excluded here.

Use the following finite truncations first. For $D$
the half-overlap cut the expansion of Breaking,
Lemma 1 after $\lceil y^2\rceil$ blocks. On each
face multiply the logarithmic derivative of the
collar $w$ by $\chi(-y^{-2}\log w)$ from Collar,
extended by zero on $w=0$. These are estimates
on the **insertion**. There is no change to the
action, its contact matrix or the occupied state.
Section 2 removes them also on the growing lists
in (1)–(2). The proof can therefore use either
the truncated or the original insertion.

In the notation of Probes §1 fix the output level $t$
and retain all the centered output coefficients.
Use $T_{U;I,t}$ in source order, with $n$ further
original centered coordinates $I$ at prescribed sites
and the full output on the auxiliary column $B_t$.
Use $\mathcal B$ for the $q$ events there and
$d\mu,\mathcal Z$ for the original gauge and history
integration and vacuum. Take the groups, distances
and lengths $l_i$ in Probes (1), in particular at
most $C_*y^{1/5}$ groups of bounded size separated
by $\lceil\sqrt y\rceil$, with the allowed additional
bounded list. No probe is separated by assumption
from the summed physical profile. Write
$\varepsilon=10^{-9}$ and $\theta=3-2\varepsilon$.

For each $\delta>0$, with the exterior Hilbert norm,
$$
 \boxed{\displaystyle
 \mathcal Z^{-1}\int{\bf1}_{\mathcal B}
                \|T_{U;I,t}\|\,d\mu
   \le C_\delta M\exp(C_\delta y^\delta-qS_N^{3/2})
      \prod_{\substack{i\in I\\\mathrm{coordinates}}}
         C y^{\varepsilon/2}M_{N-l_i,N}^{-\theta/2}.}              \tag{1}
$$
The constants may depend on $t,d,C_*$ and the test
bounds. For arbitrary sites with $n\le C_*(1+y^{1/5})$
and no events the right side can be replaced by
$$
       C_\delta M\exp\{C_\delta y^\delta+
                              C(1+n)\log(2+n+y)\}.                 \tag{2}
$$
The one power of $M$ matters. An extra $M^\epsilon$
in (1) for fixed $\epsilon>0$ would defeat the
last path average.

## 2. Size at the microscopic end and the cutoff on a face

By Transport (1)–(2) on the full interval,
applied to the channel norm $\rho_N$, one has
$$
 \rho_N\ge M^{-1/2}\frac{h_0t_0}{h_Nt_N}e^{-C S_N^{1/2}},
 \qquad
 Z_N\le C M^{1/2}\frac{h_Nt_N}{h_0t_0}e^{C' S_N^{1/2}} .
$$
Both the units and their inverses cost at most
a fixed power of $y$ by Step. Thus the absolute
site cost of $U$ including the units is at most
$C_\delta M^{1/2}\exp(C_\delta y^\delta)$.
Here and below take smaller positive $\delta$ on
finitely many factors when necessary. The bound
holds on the sums of the absolute suprema of the
individual chain terms, centered at either end
for a specified slot. Indeed the endpoint displacement
gives at most $C(1+k)^4$ possible roots on a chain
of $k$ blocks, paid by the spare exponential of
Breaking. Collar (1) gives a bound $C(1+y)^4$
for the truncated multiplier. At regular arguments
the cutoff on $w$ is identically one. On failed
arguments use this polynomial and only the value
bound. Two occurrences pay the polynomial twice.
There is no product of two unbounded logarithmic
derivatives in the estimates.

We verify removal of the cutoffs for fixed words
with polynomially many terms and polynomial
coefficient costs in $M$, as in Graph §2. The
discarded chains cost $C e^{-c y^2}$ before
these losses, so Retained (1) suffices.
On the support of the discarded face term,
$-\log w\ge y^2$. By Collar (1), writing $X$
for a unit link derivative,
$$
   |(1-\chi(-y^{-2}\log w))Xw|
          \le C e^{-y^2/4}\sqrt w\,{\bf1}_{\{0<w\le e^{-y^2}\}} .
                                                                    \tag{3}
$$
Indeed $(2+v)^2 e^{-v/4}$ is bounded for $v\ge0$.
We use (3) before any signed integration. Here is
the normalized bound needed on the remaining
positive face weight, including on the singular
components of the spin integral.

At a fixed face replace just its factor $w$ by
$\sqrt w\,{\bf1}_{\{0<w\le e^{-y^2}\}}$ in the
positive gauge measure, keeping the original
denominator. With any fixed list of microscopic
coordinates at prescribed sites and output at $t$
the integral of the coefficient norm on this
measure is at most $C_{t,d}M^C$. To see this,
use the complete-line inequality of Paired §2
on the fixed coordinates only. Each positive
reading enlarges the chosen lines by the three
adjoint colors at their given sites. It remains
to evaluate the signed marked arrays with those
finitely many fixed even labels and the selected
face. The latter is entirely in the exceptional
array at startup. Indeed near the identity $w$
has a fixed positive lower bound, and outside
that neighborhood the face fails the small test
eventually. In Startup §§2–4 put the stated factor
in place of $w$ in the **one** incident group.
The price relative to the clipped action for this
face uses
$$
       e^{\kappa(2-\operatorname{Tr}U_p)}
       \sqrt{w(U_p)}\,{\bf1}_{\{0<w(U_p)\le e^{-y^2}\}}/w(1)
                  \le e^{4\kappa}/\sqrt{w(1)}
$$
with $\kappa$ the collar slope. Its dependence is
already in that halo. Keep the characteristic
function as a held hard value, with no derivatives
on it. All hybrids are still on the original
support wherever this factor is nonzero. Thus
the same flag price and the bound (3) of Startup
remain, with a fixed extra multiplier. The group
is tagged by the specified face. Its sum over
anchors is bounded by the per-site sum on the four
incident vertices with the cover reserve used on
a possible change of anchor. The tag occurs only
once since the incident flags belong to one group.
Consequently the fixed-label bound of Paired
(3) with $p=0$ applies after this first step.
Explicitly the linear cost with a fixed label
has no child sum and is at most $C_j L^{-3}$
on each late step after scalar extraction,
with the notation of Paired §3. Each joining
cost uses only a fixed product of Step polynomials,
occurs at most the fixed number of labels minus
one, and has at most $1+N$ choices of its step.
The same bound summed over the step of scalar
extraction suffices. At the fixed output use
the unchanged unmarked bounds of Limits (1).
These estimates prove the asserted polynomial
bound, also for coincident coordinates by the
same complete-line argument. They use the marked
coefficient on the original expansion and no new
normalization. Combining with (3), a fixed number
of further powers of $M$ and site sums still gives
a bound $C_P a^P$ for every fixed $P>0$.


For completeness take now the growing lists of
(1)–(2), including $n+q\le C(1+y^{1/5})$.
In the discarded terms drop **all** event
restrictions. On the chain tail apply Probes
(3) with empty physical list and one extra
coordinate. On the face in (3) apply Probes
§§2, 4–6 with empty physical list, lengths
zero and coordinate radii $y^{-\varepsilon}/(1+n)$.
Here are the details for the extra tag in
this use. The single marked exceptional
component just constructed, at radius one,
has total root cost at most
$C'_j e^{-c'_j S_N^2}$ by Startup (3) and
Step §2, including the anchor choices, after
reserving a fraction of the per-seed price.
It is treated as a fixed even insertion. If
a coordinate pair meets its assigned set
the original hit of that pair is used,
with the root summed on the marked component.
There is no second charge for that component.
All other probe sums are the undisturbed
coordinate sums of Probes §4 with the decreased
radii, so their hits are at most
$y^{-\varepsilon/2}$. The tagged terms in
the same sum are linear in that tag.
With one old tagged input and no other marked
inputs the late-step total cost after scalar
extraction contracts by Local (4). With
additional probe parts the multiplier is at most
$p_s\sum_{\substack{l\ge1\\\mathrm{additional\ parts}}}
(p_s y^{-\varepsilon/2})^l\le1/4$
as in Probes §4, where $p_s$ is the step
polynomial there. No new tag is generated.
Thus its final cost and accumulated scalar
are bounded, including the finitely many
early levels. Restoration costs $\exp(Cn)$
for all untagged probe parts. For a positive
reading the change on the face is a single
nonnegative multiplier, common to all the
lines, so the enlargement and selection of
Probes §2 are unchanged. Undoing the radii
costs at most $\exp(C(1+n)\log(2+n+y))$.
This proves the needed bound also with the
changed face weight. In both tails the
omitted event and length gains are recovered
since
$$
 q S_N^{3/2}+(1+n)\log(2+n+y)+\log M=o(y^2).
$$
The extra input to this argument is the
exceptional-group estimate above, with the
same positive denominator. It is independent
of (1)–(2). The proof also permits a prescribed
restriction of the root sum in the discarded
terms.

The extension to the growing list uses the
single-tag observation of OpenAI Codex GPT-6
/root/curl_review.

## 3. Two equal-charge labels

Separate the two chiral input rows of $U$. At fixed
links take one such row divided by $M$ and its
partner in Squares (1), with their original sources
and the same gauge history. Thus their starting
costs per root are bounded by
$C_\delta M^{-1/2}\exp(C_\delta y^\delta)$.
The partner has the same chirality. There is
no scalar on either singleton, by oddness,
or on the pair, by the charge two rule of
Words and Paired §2. This applies to the
extracted scalar at each stage. It does not
forbid a scalar on a set containing a probe.

We claim that at any level $s\ge t$ the pure
connected arrays with $k=1,2$ of these labels
have per-anchor bound
$$
                C_\delta e^{C_\delta y^\delta}m_s^{-k/2}.
                                                                    \tag{4}
$$
Here the profiles have their original positions
and may be kept as tests of Columns before
evaluation. Use $w=7/2$ for one and $w=3$
for two such positions, the respective lowest
weights. No order of a profile derivative
is retained at these weights. For the first
application of Marks include the entire support
and charged slots of both inputs. A fixed number
of chain sums costs at most the product of
their bounds in Breaking, Lemma 1. More explicitly,
on a chain of length $l$ include the cover
$C(1+l/b_N)$ and allow a fixed power at the
given order of $1+l$. The sum at a specified
hit costs at most a further $C(1+l)^4$ by §2.
The reserve and these polynomials are paid for
on each chain separately. Fixed-order constants
and the maxima of the powers against the remaining
exponential are included in the fixed-ratio
delays of Step (3)–(4). If both hit the same
failed group retain one flag gain on it. The
number of labels is at most two, so that one
gain pays the fixed powers of $y$, with reserve
for the event prices of Probes §4. This is also
the bound when both truncated logarithmic
derivatives use the same face. Constant profiles
allow the numerical orders of Amplitudes. For
the full tests the charge pairing has two
distinct positions, with the signed placement
of Products (2)–(4). There is no relative
point exclusion.

Here is the linear estimate used to prove (4).
On the interval $i$ through $l$ with $i\le l$
the forward propagation including its child sums,
on data of one of these two types, costs at most
$$
              C_\delta e^{C_\delta y^\delta} M_{i,l}^{4-w}.
                                                                    \tag{5}
$$
It suffices to prove this on eligible levels, with
the linear map $\mathcal T_s$ of Products. The data
are translated arrays acting on the profiles before
evaluation, as in Columns §1. Split the data at $l$
into their column and zero-reading remainder.
At each step read the propagated remainder and
subtract the column with precisely those readings.
Since $\bar w=w=w_0$, the residual multiplied by
$L^{w-4}$ costs $C_j/L$ by Columns (3), including
reading and subtraction at the lower end. Here
$L=L_{s+1}$ and $j=J_{s+1}$. The regenerated
reading in these units costs at most the same
factor, with the pre-ratio constant enlarged.
Take $C_j/L\le1/4$ on the late steps.
This is the zero-reading estimate also for
the paired forcing, with the two-profile tests.
The matrices on columns in the same units
are exactly $N_s$ of Amplitudes §1 by Columns
(4), since only the constant reading occurs.
Thus each remaining interval of propagation
of a regenerated reading has bound Amplitudes
(2), with **one** factor $C_\delta e^{C_\delta y^\delta}$
for the whole interval. The sum of the
regenerated terms has geometric multiplier
at most $\sum_{\substack{n\ge1\\\mathrm{steps}}}4^{-n}=1/3$.
Use Columns (5) and the Step delays on the
two endpoint costs and the finite early levels
at fixed $t$. This proves (5). If the first
step uses the truncated raw label, apply the
separate first-step bound above, with its fixed
power of $L_N$ absorbed by the delay. The use
of common readings in (5) is on the unrestricted
profile arrays. One cannot remove arbitrary sites
before applying it.

For a singleton, (5) times the starting size
gives $m_s^{-1/2}$ with the loss in (4).
A pair starts with zero connected entry.
For a forcing at $l+1\to l$ the per-anchor
cost is at most $C_\delta e^{C_\delta y^\delta}
m_{l+1}^{-1}$ by Products (7), including all
fixed step powers. On continuing it through $s$
the additional mesh factor from (5) is
$M_{s,l}=m_l/m_s$. Summing these bounds costs
at most $1+N\le C(1+y)$ times the one in (4).
This proves the claim. The same bound holds
for a hit of any such pure entry by spending
one cover unit and absorbing the fixed polynomial
of $1+b_N$ of Marks. All assertions about
incidence below use these evaluated hits.

## 4. Adding the coordinate and event probes

Use Probes §§2, 4. For the initial coordinate
radii $y^{-\varepsilon}$ and event radii
$y^{-\varepsilon}e^{2S_N^{3/2}}$ the pure probes
have total nonscalar cost at level $s$ at most
$$
                  C(n+q) H_s^{-\lambda},
                    \qquad\lambda=3-\varepsilon,                  \tag{6}
$$
by Retained (3)–(5) as used in Probes §4, keeping
the initial radii fixed. This is the sum over
all anchors and nonempty subsets with their
radii, obtained by summing over a distinguished
probe. The hit is at most $y^{-\varepsilon/2}$
with the larger radii used in that argument,
also for the present ones. For (2) include
the additional divisor $1+n$ on the initial
coordinate radii and keep lengths zero.
Probes §4 proves precisely these estimates
for that case as well.

We give the mixed calculation since the pure
physical hit in (4) need not be small near the
observation level. Let $W_s(k)$ count all
entries with $k=1,2$ physical labels and
at least one probe, in the **total** root
norm of Probes §4 at the initial radii.
Count each extracted scalar on the step that
produces it and propagate only nonscalars.
Then at fixed $0<\delta<1$,
$$
                    W_s(k)\le C_\delta
                       e^{C_\delta y^\delta} M^{-1/2}.             \tag{7}
$$
Here is a direct induction on the number of
physical labels. At one step distinguish the
mixed part if there is one. If it already
contains $k$ physical labels the only extra
parts are pure probes. The linear cost on
late steps is at most $1/4$ by Local (4).
The cost of the other terms divided by the
distinguished sum is bounded by
$$
             p_s\sum_{\substack{l\ge1\\\mathrm{additional\ parts}}}
                     (p_s y^{-\varepsilon/2})^l\le1/4 ,
$$
as in Probes (8)–(9). Here $p_s$ allows the
fixed products of scale polynomials of Step (4),
at most $C_\eta y^\eta$ for every $\eta>0$.
On finitely many earlier levels one may
instead use the fixed linear constants and
the bounded pure-probe sum of that proof.

If the distinguished mixed part uses fewer
labels, $k=2$ and the remaining physical
label uses either a pure hit (4) or a mixed
hit bounded by its total cost with the
cover reserve. Sum over any number of
further pure probes by the same series,
including the at most quadratic multiplicity
in their count for the positions of the
physical inputs. By the induction hypothesis
the result costs the right hand side of
(7). At no stage is a factor for the number
of probes applied to the old mixed sum on
a step with all physical labels already used.

If no mixed part enters, distinguish one
pure probe part, summed as in (6). At least
one physical hit is needed. The product of
all physical hits is bounded by
$C_\delta e^{C_\delta y^\delta}m_{s+1}^{-k/2}$.
Use the same geometric series over the other
probes. The cost at this step is at most
$$
 C_\delta e^{C_\delta y^\delta}(1+n+q)
       H_{s+1}^{-\lambda}m_{s+1}^{-k/2}
   \le C'_\delta e^{C'_\delta y^\delta} M^{-1/2} .
$$
Indeed $H_{s+1}m_{s+1}=M$ and $\lambda>k/2$.
These are estimates on the rooted tree sums
of Marks §3, including both the excluded and
restored terms. Equivalently use a separate
small radius on each of the two physical tags
in the absolute sum for that step, then undo
it on their actual occurrences. Their count
is bounded by two. The pure probe series
does not pay this undoing per vertex.
At the top the initial shared failed-group
terms use the estimates of §3 and the last
paragraph of Probes §4 on the incidences.
If an event and a raw insertion meet one
assigned set, keep that event price, using
only the remaining flag gain on the finite
polynomial losses. Sum the positions of the
physical attachment on its chain as in §3
and the choices within the group against the
remaining per-seed price. This gives the
last displayed forcing with $H_N=1$ too.
The recurrence with multiplier $1/2$ through
all late steps proves (7).

For (1) increase the coordinate radii to
$y^{-\varepsilon}M_{N-l_i,N}^{\theta}$ only
on the already evaluated mixed coefficients.
By Probes (1) this multiplies their costs
by at most $\exp(C(1+y^{1/5})\log(2+y))$.
Together with summation over at most $C(1+y)$
steps of extraction, (7) still gives at most
$M^{-1/3}$ for all sufficiently large depths,
since $\log M=(3\pi^2/11)(y-x)$. The pure
probe bounds use the growing radii of Probes
§4 throughout as there. In particular their
scalar sum and final nonscalar sum cost
$C(n+q)$.


## 5. Return to the original coefficients

At the fixed output append the complete line for
each coordinate with its final radius, including
multiplicities as in Probes §2. Let $p$ denote
the complete-line reading on this output, and
$P(f)$ the reading including the pair of §3 for
the row $f$ divided by $M$ there. The partner
uses the conjugated row and the spin matrix
of Squares. Both readings are nonnegative,
on each rank and with each subset of appended
complete lines. Thus the dominating event
probes and the independent color enlargements
of Probes §2 apply before integration. On the
resulting signed polynomial calculation use
(4), (7), the estimates after (7), and restore
at most two parts containing physical labels.
As in Probes (10), divide by the event radii
after extraction, without dividing by the
coordinate radii. Each integral is bounded by
$$
 C_\delta\exp(C_\delta y^\delta+C(n+q))
               \big(y^\varepsilon e^{-2S_N^{3/2}}\big)^q .
$$
No subtraction of an empty-output number
was required, since the two labels have
equal charge.

The first line of Squares (2) bounds the
square of the vector norm on the enlarged
output by $2pP(f)$. Apply Cauchy–Schwarz
under the same positive gauge measure with
the event indicator and the original vacuum
division. Select the first slot of each added
line and divide by the square roots of its
radii, using the original ordering sign.
Undo the factor $M^{-1}$ on the row.
Absorb the per-event constants and
$y^\varepsilon$ into $e^{S_N^{3/2}}$ and
the per-coordinate constants into the
product in (1). The decreased radii for
(2) cost at most $(1+n)^{n/2}$ additionally.
This proves (1)–(2) on summing the two
chiral estimates.

For later use one may omit the summands of
$U$ whose roots lie in a prescribed set of
at most $(1+y)^C$ sites, chosen independently
of the field. The same (1)–(2) then hold
when the retained row is used in place of
$U$. To see the needed qualification, the
omitted sum costs
$C_\delta M^{1/2}\exp(C_\delta y^\delta)$
before using the estimates for the additional
coordinates. For (2) use Probes (3) with
$U$ empty and one extra coordinate. For
(1) an extra coordinate can approach the
prescribed groups. Set to zero the lengths
of the members of the groups within
$2\lceil\sqrt y\rceil$ of this extra site,
including members of the bounded exceptional
list if necessary. There are only boundedly
many such probes by the distance and group
size. Keep the corresponding groups as part
of the bounded additional list. The other
groups remain separated from that list and
the new site as in Probes §1. All events
retain their original demands. The length
losses cost a fixed power of $y$ since
$M_{N-l_i,N}\le\lceil y^{1/32}\rceil$.
The bounded list in that proof is counted
in $n$ with length zero. Thus its estimate
for the empty physical list pays the new
coordinate, with the power $M^{1/2}$ still
to spare. This argument uses the single
remaining letter at each root, including
the possible displaced ends of $D$.
No lower bound on a pointwise vacuum
coefficient has entered.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
