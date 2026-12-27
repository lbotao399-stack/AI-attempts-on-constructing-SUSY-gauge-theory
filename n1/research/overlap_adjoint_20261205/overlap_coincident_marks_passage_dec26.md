# Decay of the same-cell spin matrix for overlapping microscopic currents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the conditional law and the real history of
November §§7.1, 8.7.2, 10.1 and 118, with the
adjoint hypotheses and first-step choices of the
following proofs. The original kinetic kernel and
all current stencils are evaluated at the same
links throughout.

* [Probes (1)–(10)](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Amplitudes (3)](overlap_coincident_marks_amplitudes_dec26.md)
  **b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
* [Source (1)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Cover (1)](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Graph (4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Retained (7)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Growing groups §§1–3](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Bonds §§2–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§2–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Averaging §§1–2](overlap_division_passage_dec24.md)
  **3bd287a89c41638c7a064e2696c8ba85c6715346**.
* [Fine contacts (1)–(2)](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Words (1)–(5)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Equation (1)–(4)](overlap_mixed_equation_dec25.md)
  **4a83a8df65cebcd6310bcd956844edea0a6ed042**.
* [Gauge collar](gauge_weight.md)
  **b48862a87ad76d1e70707bb647f582671a73238f**.

## 1. Result on the retained arguments

Use the massless adjoint Majorana overlap, all four
spin directions antiperiodic, periodic SU(2) links and
trivial center background on the fit of Probes. Keep
all sectors, the full microscopic pair of Graph (4)
and the original vacuum normalization. At fixed
period $d$, observing level $t$ (called $s$ in
Source) and width $u$ put
$$
     a=a_N,\qquad M=a_0/a,\qquad
     y=x_N=x+\frac{11}{3\pi^2}\log M,\qquad b=u/a .
$$
Consider the alternating spin matrix $D_{\alpha\beta}$
of Source (4) on the retained gauge arguments $A$.
It contains $b^{-5}/3$ times the sum over ordered
endpoints in one cell, contracted with the actual
signed adjoint product $Q_{v,z}^T Q_{v,z'}$ on their
two suffixes. Here $v$ is the last common vertex,
$z,z'$ the sites and $\alpha,\beta$ their spins.
Write $l_z,l_{z'}$ for the suffix lengths. Put
$$
               h_c=\lceil y^{4/3}\rceil,\qquad
               D_*=\lceil y^6\rceil .
$$
We prove, for some $c>0$,
$$
 \boxed{\displaystyle
       \|D_{\alpha\beta}\|_{\rm TV}
                \le C\exp(-c y^{1/5}\log y).}                       \tag{1}
$$
Here total variation is after projecting to $A$,
with the two fine slots centered in their given order.
This works also with the full centered exterior output
at $t$, and with arbitrary numerical multipliers of
modulus at most one on the ordered pairs. The region
$\max(l_z,l_{z'})<h_c$ already satisfies Cover (1).
The extra estimate required is for
$h_c\le\max(l_z,l_{z'})<D_*$. At this length only
an adjoint matrix entry needs to be averaged on one
of the suffixes.

## 2. A derivative with all untouched physical terms together

Take $m$ original centered coordinates in a list $I$
with $m$ bounded, at arbitrary sites. In the notation
of Probes use $U$ equal to the full prescribed pair,
including the deterministic scalar, and $T_{U;I,t}$
with the output $B_t$. Prescribe $k$ distinct bonds
and $q$ events as in Growing groups §2 with
$$
           k+q\le C_* y^{1/5},\qquad H=\lceil\sqrt y\rceil .
$$
Require mutual distances at least $10H$ among the
bonds and event sites and from them to the original
$m$ sites. Use the minimum periodic distance to
the endpoints of each bond. The smeared physical
currents are unrestricted. Let $\partial_{\rm list}$
apply one unit left derivative on each chosen bond
to the undivided vector, holding the first auxiliary
output, choices and later draws fixed. It does not
act on the gauge law or the event indicator. With
$S_N$ of Step we claim that, for every $\delta>0$,
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int\mathbf1_{\mathcal B}
               \|\partial_{\rm list}T_{U;I,t}\|\,d\mu
 \le C_\delta M\exp(C_\delta y^\delta)
                        y^{-k/16} e^{-q S_N^{3/2}/2}.}              \tag{2}
$$
Here $\mathcal B$ imposes the prescribed events.
Uniformly bounded directions chosen at evaluation
give the same result. Constants can depend on all
fixed data, including the bounds on $m,C_*$ and
the profile norms.

We use three exact operations before estimating
the differentiated sum.

1. A derivative on $B_t$ gives exterior multiplication
   by the differentiated column with one extra original
   coordinate, as in Moving §2. Its summed price is at
   most $C_{t,d}a^{9/5}$ by Retained (8). Its extra
   site is within $H/100$ of the bond after delay.
   Two chosen derivatives cannot hit the same entry.
   The minors of simultaneous exterior multiplications
   account for all assignments to the output subset.
2. Represent the centered source word using the
   compensating field of Words §1, including all
   centered output and physical rows. On the
   microscopic Majorana density a nonempty part $J$
   of the partition of its differentiated bonds gives
   $\lambda^TC(\partial_J D)\lambda/2$ in field
   order by Bonds (3), where $D$ is the original
   overlap and $C$ the charge matrix. Here $\lambda$
   is the original uncentered gluino. The compensating
   covariance is independent of $D$. The new uncentered
   letters can be converted by exactly the fine contact
   of Fine contacts (2) on all pairs incident on a new
   letter. This includes a hit on a physical letter or
   an output letter. A hit on the latter acts by exterior
   multiplication with its actual column, at cost
   $C_{t,d}a^{9/5}$ by Retained (7). The same operations
   apply in each term left after the local equation of
   §3 below.
3. A derivative on a physical coefficient differentiates
   a clover on its incident stencil. The centered
   bilinear has numerical weights independent of these
   links. The scalar in the centered expression also
   has zero derivative. We use the **centered** product
   of the two rows, so differentiating a row already
   differentiates its contribution to the uncentered
   correction in Graph (4). No second correction is
   to be added.

To make precise the role of the subtraction, use the
source polynomial of the full physical coefficient
before extracting the additional slots. It is a
linear combination of the two-row word, a two-slot
sum and a scalar, all in centered order. An
uncentered contact or an equation action on this
polynomial is a left derivative on a fine letter,
with the actual covector of the contact or equation.
It annihilates the scalar. Otherwise, if neither
such an action nor a link derivative hits the
physical word, it is the **same** full polynomial
ahead of the remaining centered word. Indeed every
one of its three parts is even, so moving an
extra letter across a whole part has sign one.
Conversions between source and field order can be
made on the full ordered coefficient, as in Moving
§2. Inserting two further letters in the conversion
changes the phase by $-1$, independently of whether
the incident term contained two physical slots or
none. Equivalently one may convert the physical word
to the signed field combination of Graph (4) first
and convert back after the other even operations.
This proves the grouping also for the terms with a
long Wilson kernel. In particular no estimate on
the bare scalar by itself will be used.

**Cost when a physical term is hit.** By Amplitudes (3)
the numerical weight at a site for a single summed
row is bounded by $C_\delta M^{-1/2}\exp(C_\delta y^\delta)$,
and for a bilinear by
$C_\delta M^{-1}\exp(C_\delta y^\delta)$.
The spin and color choices at one site are bounded.
A direct clover derivative restricts the row to a
bounded list of sites and has bounded value there,
since the stencil uses fixed compact matrix products.
The separated derivatives cannot hit that same
clover twice. A fine contact into a current fixes
its site by the local $C^{-1}$, and the remaining
clover value is bounded. A fine contact into the
bilinear fixes the site of **both** its letters.
An equation with row $G_R$ of Bonds (5) does the
same after summing a row of absolute size $C R$,
where $R=\lceil y^{1/32}\rceil$. No extra free site
sum occurs. An ordered physical term so affected
has at most one surviving summed current beside
boundedly many individual coordinates. The two
row indices were independent in the original
product. If only one is hit, the other can still
be taken as the whole row, since further hits are
separate contraction terms. A repeated coordinate
in the remaining centered word gives zero, with
no exclusion needed in the site sum.

## 3. Simultaneous local equations

Use the actual Wilson gap of Gauge collar and
the contour of Bonds §2. The endpoint suprema for
each ordered part of the differentiated projection
have bounded absolute sum after weighting by
$\exp(c l)$ for some fixed $c>0$, with a fixed
factor per differentiated bond. Here $l$ is the
length from one endpoint through the bonds in
order to the other endpoint. This follows by
inserting one hop derivative between successive
resolvents, with each resolvent bounded by a
summable exponential. Seams have their original
signs.

Keep only partitions into singletons and endpoints
within $H$ of each corresponding bond, up to the
errors estimated below. Around each surviving
differentiated kinetic term take exactly the
radius-$5R$ test of Bonds §3. In a bad box retain
the term with its possible fine contacts and
sum over one supplying flag among $C R^4$ sites.
In a good box fix the radial gauge on its short
lift **after** differentiation. Frames on individual
endpoints only change the bounded spin and color
choices, with the original signed lifts. The
unaffected physical polynomial remains invariant
under these gauge changes, and we can use the
bounds back in the original coordinates.

Retain first the two endpoints, written $u_1,w$,
within radius $R/16$, keeping the other terms
through $H$ as a separate case of price $C e^{-cR}$.
In field order on the first endpoint use
$$
   \lambda_{u_1}=(G_R D\lambda)_{u_1}+(B_R\lambda)_{u_1},
               \qquad B_R=1-G_R D .
$$
Here $G_R$ is the truncated free inverse of Bonds (5)
with its specified half normalization. The row sums,
including the suprema there, are bounded by $C R$
on $G_R$ and $C$ on $B_R$, with the improved bound
$C(R^3\tau(y)+e^{-cR})$ for $B_R$ ending at radii
at most $R/8$ and $C e^{-cH}$ past $H$.
Use the original startup threshold $\tau(y)$.
Apply the undivided equation of Bonds §4 on the
first term. It pairs to a fine letter at $z$ by
the local $-C^{-1}$ in field order at the equation
site, including when the other letter is centered.
It pairs to another equation by $-D C^{-1}$ with
the indicated site order. Thus an equation either
hits its own second letter, the output, a physical
slot, or another box through an exponentially
small error. Displacements within the original list
are excluded by the distances to the bonds. The
output case costs $C_{t,d}R a^{9/5}$ as in Moving
§3. All physical hits have the bounds of §2.

For the internal contraction the full color and
spin sum is
$$
         \tfrac12\operatorname{Tr}(K_{\rm near}G_R C^{-1}),
         \qquad K_{\rm near}=(C\partial D)|_{\text{both near}} .
$$
The sign uses skew transpose of $K_{\rm near}$.
The free part has color trace zero from the single
adjoint generator. Retain this trace before taking
norms. The comparison in Bonds (6)–(7) costs
$C(R^2\tau(y)+e^{-cR})$. For the $B_R$ alternative
an endpoint beyond $R/8$ and through $H$ has
distance at least $R/16$ to $w$ and no internal
fine contact. If both letters survive, use on
both the largest common length $\ell$ permitted by
$$
       0\le \ell\le N-t,\qquad
                       K b_N M_{N-\ell,N}\le R/16 .
$$
Here $K$ is the separation constant of Probes (1).
This is possible eventually and the cap $N-t$ does
not bind. The product of the two length gains is at
most $(16K b_N L_N/R)^\theta$ by the next ratio.
If an output contact removes a letter, use length
zero and its small column factor. Endpoints within
$R/8$ and the omitted $C e^{-cR}$ case can also give
internal contacts, paid within their stated costs.
The true $D$ and all cutoffs within this calculation
are evaluated at the given links. Equations are
applied only after the link derivatives have all
been taken.

**Three estimates for the sum.** The following bounds
make explicit where the factor $M$ in (2) is needed.
All the extra coordinates in any term number at
most $m+2k+2$. Factors $C_\delta$ and positive
rates may change below. It suffices to prove (2)
at $0<\delta<1/5$.

* If there is a hit on the physical term, use
  Probes (3) on at most one surviving current
  and the remaining individual coordinates, and
  discard all event restrictions. Even dropping
  the negative powers of $M$ from the hit weights,
  the bound for the sum of these terms is
  $$
    C_\delta M^{1/2}\exp\{C_\delta y^\delta+
       C(1+m+k+q)\log(2+m+k+q+y)\}.                                \tag{3}
  $$
  It holds also for the unlocalized tails of the
  resolvent. In those terms a fine contact fixes
  the physical site to the actual endpoint, and
  the absolute sum over the endpoints belongs to
  the contour estimate. The bound uses no count
  of all clover sites.
* Without such a hit, a partition containing a
  nonsingleton part or an endpoint past $H$ gives
  $C^k e^{-cH}$ in the sum of envelopes for each
  ordered choice. This applies also to $B_R$ tails
  past $H$ and contractions of equations between
  distinct boxes. A mixed equation and ordinary
  letter in different retained boxes have no
  common site. Use Probes (3) on the intact pair
  and drop all event requirements in these errors.
  Their total bound is
  $$
   C_\delta M\exp\{-cH+C_\delta y^\delta+
                C(1+m+k+q)\log(2+m+k+q+y)\}.                       \tag{4}
  $$
  For both (3) and (4) one may use $C^k k!2^k$
  for derivative assignments and ordered partitions,
  and $(m+2k+4)!$ times a fixed exponential for
  all pairings, with each output contact treated
  as one exterior multiplication. All other factors
  cost at most fixed powers of $1+y$ per occurrence.
  There is no factorial in the main separated term.
  Since $S_N=\exp((\log\log y)^2)$,
  $$
   (1+m+k+q)\log(2+m+k+q+y)+q S_N^{3/2}+y^\delta
                                      =o(\sqrt y).
  $$
  Thus (3) and (4) together cost less than half
  the right side of (2), using $\log M=(3\pi^2/11)(y-x)$.
* In the other terms use Probes (2) on the **whole**
  list. Each differentiated bond contributes one
  bounded group of coordinates and events, possibly
  empty. Include the original $q$ events in their
  own groups. All displacements leave at least $H$
  between groups and from them to the $m$ original
  coordinates. For the separated pair just chosen
  there is no other coordinate or flag in its
  group. All other lengths are zero. For each
  fixed configuration of endpoint indices the
  envelopes above are uniform in the links.
  After using Probes (2) sum their bounds. There
  is one choice per box between the column or
  kinetic operations, then only internal operations
  or output wedge multiplications. For several
  column operations take the wedges in the order
  of the boxes. Their minors include the full
  alternating assignment sum. Consequently there
  is only a fixed factor per box. The price is
  bounded per derivative by
  $$
     C_{t,d} y^{2\varepsilon}
       \left\{(16K b_N L_N/R)^\theta+R^3\tau(y)+e^{-cR}
         +(1+R)a^{9/5}+R^4e^{-S_N^{3/2}}\right\}
                              \le\tfrac12 y^{-1/16}.               \tag{5}
  $$
  Indeed $\theta/32-2\varepsilon>1/16$,
  $\tau(y)\le C y^{-1/2}S_N$ and the fixed
  first-step factors are below every positive
  power of $y$ eventually by Step (3)–(4).
  Each prescribed event has the factor
  $\exp(-S_N^{3/2})$. The fixed original coordinates
  cost at most $C_m y^{m\varepsilon/2}$, absorbed
  into the exponential in (2).

This proves (2), using Probes directly when $k=0$.
In particular (4) would not allow a further positive
power of $M$ from first taking the absolute site
sums of the two physical rows.

## 4. An adjoint passage on the longer suffix

Fix one ordered pair in the range
$h_c\le\max(l_z,l_{z'})<D_*$. By the tree proof
of Source §4 the two suffixes share no bond.
The longer suffix has a coordinate-monotone lift
of spans less than half the period eventually.
There are no measured gauge walks left in
Source (4). Any norm-one test of $A$ on the
retained output can be used, since it is held
fixed on the first conditional draws. The
product $Q_{v,z}^T Q_{v,z'}$ uses each bond
selected in the longer suffix just once.
Keep the real spin signs. We may use either
orientation and leave the shorter suffix
unchanged.

On the longer suffix take
$$
                 b'=\lceil y^{1/5}\rceil
$$
segments. Use within each segment
$n_*=\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
selected bonds at the spacing $d_L$ of Growing
groups §3, enlarged for the monotone lift. The
choice $C_1$ there achieves
$(1-c'_j/\beta_{\rm bare})^{n_*}\le y^{-1/8}$
at $j=J_N$. Leave gaps of $\lceil300H\rceil$
steps between segments and require distances
at least $30H$ from the two endpoints $z,z'$.
On this lift a subpath of length $l$ has endpoint
distance at least $l/4$. Each excluded endpoint
ball therefore occupies an interval of length at
most $C H$ in path parameter, using the first and
last visits. The complement has an interval of
length at least $(h_c-C H)/3$ after deleting
these intervals. By Step and Growing groups,
$\beta_{\rm bare}$ is between constant multiples
of $y$ and $d_L C_1$ is bounded by every fixed
positive power of $y$ eventually. Thus
$$
     b'\big(d_L n_*+\lceil300H\rceil\big)
                            =o(y^{4/3}).
$$
This proves that the selected sets fit with the
stated separations, including bond endpoints.
They may meet the physical stencils.

Apply Conditional §§1–3 at this index. At the first
output and choices held fixed, all later draws fixed
and the unselected links fixed, the selected bonds
are independent in the conditional **gauge** law.
The undivided fermionic polynomial is in the integrand.
The windows use the full first-step support, with
at most one selected link in each affected factor.
The step uses its own fitted coefficient in the
predictor likelihood, and the six physical faces
use $\beta_{\rm bare}$. The Hessian comparison
of Conditional (2) and the ball estimate of
Averaging (2) give on each successful chart a
mean contraction $1-c'_j/\beta_{\rm bare}$ and
a derivative multiplier bounded by
$C'_j/\beta_{\rm bare}$ for one adjoint matrix.
All remaining factors on that segment are
ordered orthogonal matrices or preceding
conditional means. The summed cost of derivative
multipliers in the successive replacements is
bounded by
$$
 \frac{C'_j}{\beta_{\rm bare}}
   \sum_{\substack{0\le i<n_*\\\mathrm{preceding\ means}}}
        (1-c'_j/\beta_{\rm bare})^i
                   \le C'_j/c'_j .
$$
Only one derivative is needed per such segment.
Its direction in the left coordinates is uniformly
bounded on the chart. Derivatives on distinct
segments do not act on one another's coefficient
or tests. Smoothness on the charts holds for
the full physical polynomial by the Wilson gap
and the smooth clovers, including at a vanishing
vacuum Pfaffian.

At failure keep the product and use one of at most
$C'_j n_*$ possible flag or noise events in that
segment. Restore the success probabilities before
dropping the corresponding tests in the absolute
integral. Each event window leaves the separations
required by (2). Apply (2) once to the combined
list of derivatives and prescribed events, with
$m=2$. Absorb the reciprocal contraction rate
into $C'_j$ as in Growing groups. The sum of
the three prices per segment satisfies
$$
       y^{-1/8}+C'_j y^{-1/16}
            +C'_j n_* e^{-S_N^{3/2}/2}\le y^{-1/32}
$$
by Step (3)–(4). The matrix ordering and a
norm-one evaluation of the output use just
one fixed norm factor outside the product of
these estimates. Thus for an entry $P$ of
$Q_{v,z}^T Q_{v,z'}$ and any such test $\Lambda(A)$,
$$
 \frac1{\mathcal Z}
       \left|\int P\,\Lambda(A)(T_{U;I,t})\,d\mu\right|
       \le C_\delta M\exp(C_\delta y^\delta)y^{-b'/32}.            \tag{6}
$$
This is a signed integral. In particular (6)
does not replace the conditional law on the
selected links in total variation.

## 5. Summation

The number of first endpoints is at most
$C a^{-4}$. Each second endpoint is within
$2D_*$ of the first, giving at most
$(1+4D_*)^4$ choices. There are nine ordered
color choices. Use (6) with the actual
$b^{-5}/3$ in Source (4) and take the supremum
over the tests. Since $b^{-5}a^{-4} M=a_0/u^5$,
the resulting variation bound is
$$
           C_\delta(1+y)^{24}
              \exp\{C_\delta y^\delta-b'\log y/32\}.
$$
Take $\delta=1/10$. This is bounded by
$C\exp(-y^{1/5}\log y/64)$ eventually.
Cover (1) on the complementary lengths costs
at most $C a^{1/2}$, also below that bound for
large $y$. This proves (1). The argument needs
neither Fourier inversion on these suffixes
nor separation of their endpoints from the
physical current supports. The decay established
here is faster than any inverse power of $y$.
It supplies no bound by a fixed positive power
of $a$ on this whole range.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
