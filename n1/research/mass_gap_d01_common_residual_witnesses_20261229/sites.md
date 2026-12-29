# Mixed site estimates with a distance cap at positive sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## 1. What is needed from the short distances

Use [Stop (1)–(3)](stop.md) and write
$$
 \varepsilon=10^{-9},\quad\lambda=3-\varepsilon,\quad
 \alpha=3-2\varepsilon,\quad p=\alpha/2,\quad
 D_0=\lceil a^{-1/10}\rceil,\quad D_*=\lceil a^{-1/20}\rceil .
$$
Use periodic maximum distance in fine units. Let $I$ consist
of $b$ local ordinary rows of
[Hybrid §1](../overlap_adjoint_20261205/overlap_spectrum_hybrid_dec25.md)
with size at most $P a^{5/2}$ per site and $j$ unscaled
spin-color coordinates at prescribed sites. Allow repetitions.
The local rows may be restricted to arbitrary deterministic
subsets of sites **separately for each row**. Mark any $f$
of the prescribed coordinates which have distance at least
$D_0/2$ from every other prescribed coordinate. No separation
from the summation domains of the local rows is assumed.
Put $k=b+j$. We will use
$$
     [\,\|T^m_{I,t}\|\,]_m
       \le K_t[P(1+k)^2]^k\,a^{2b/5}D_0^{-p f}.                  \tag{1}
$$
In contrast to the zero-mass result on arbitrary distances,
the cap here is strictly shorter than a fixed physical
distance. We also verify the separated derivative estimates
needed for [Rows](rows.md) and [Contacts](contacts.md).

## 2. Background increments

Use [Source (5)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
with its sum over the two complementary sublists. In a
positive complete reading one may replace a chosen
coordinate and its partner by the signed bilinear
summed over its three colors. All three contributions
are nonnegative at fixed links, also with the other
paired arguments and the output lines. A local row
and its partner remain **summed**. For either sublist
give each of these two odd directions radius
$a^{-2/5}/(1+k)$. Thus their total cost per anchor on
input is bounded by $P a^{21/10}$. Introduce the
microscopic site labels later. Use commuting mass
occurrences with their physical coefficients as in
Stop §2, without this increase of radius.

With no site labels, write $D_r$ for the per-anchor
cost of increments containing at least one local
direction after $r$ steps and $G_r$ for the part
with at least two. Include new scalar extractions
at that step and remove them before the next step.
The bound of Hybrid (2) becomes
$$
 D_r\le P a^{21/10} l^{6r/5},\qquad
 G_r\le P a^{21/5} l^{12r/5}.                                      \tag{2}
$$
Here and below the per-anchor costs include all powers
of the mass. To verify this at the raw step use the
multilinear bound (1) of
[Local](../overlap_adjoint_20261205/overlap_spectrum_local_dec25.md)
on all the local and site stencils, including the
two signed mass bilinears. Summing the geometric series
with at least one or at least two local occurrences
gives the two bounds at $r=1$. Site restrictions
operate by zeroing individual coefficients. No
derivative on a Borel stencil is taken. Thereafter use
[Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
with Stop (2). The linear multiplier with preimages
is at most $l^{6/5}/2$. Terms having an input already
of the required local degree and a further input cost
at most $P(H_{r-1}+D_{r-1})$ times that input bound.
The other forcing on $G_r$ is bounded by $P D_{r-1}^2$.
The new multiplier tends to zero uniformly in $r$
since $a l^r\le a_0^1$, $D_{r-1}\le P a^{9/10}$
by induction and $P\rho\to0$. Choose fixed polynomial
envelopes first for $D_r$ and then for $G_r$. The
geometric margins prove (2) with no polynomial loss
per step. A scalar with one odd label is impossible
also at nonzero mass. Thus the total additional
extracted scalar costs at most
$$
       P d^4 a^{1/5}\sum_{r\ge1} l^{-8r/5},
$$
and $V_t D_{n-t}\le V_t P a^{9/10}$ at the stop.
Both tend to zero. Pure mass scalars have already been
removed as in Stop §2.

## 3. A site with and without neighbors

Use [Sites (1), (4)–(6)](../overlap_adjoint_20261205/overlap_division_sites_dec24.md)
for the geometry and radius increase. Let
$b_y=b(y)$ there. Choose $K$ as in that proof.
For each of the $f$ separated labels take the largest
nonnegative $h_i$ with $K b_y l^{h_i}\le D_0/2$.
Use zero length on the others. These choices work on
every sublist. After delay all lengths are at most
$n-t$. At step $r$ the radii on the site bilinears are
$$
        r_i(r)=\frac{l^{\alpha\min(r,h_i)}}{Q_0(1+k)}
$$
with $Q_0$ a sufficiently large polynomial. The costs
summed over all anchors distinguishing a site $i$ are
bounded by
$$
        u_i(r)=\frac{P_0}{Q_0(1+k)}
                   l^{\alpha\min(r,h_i)-\lambda r} .               \tag{3}
$$
Here $P_0$ is fixed before $Q_0$. The estimate includes
the new scalar at its current radius. At step one
use Local (1) with the distinguished site. Additional
occurrences are summed by the geometric derivative,
since their total per-anchor bound before the first-step
polynomial is at most $C(m+a^{21/10}+1/Q_0)$.
Increase $P_0$ for this single initial step.

For later steps use the prescribed-root linear estimate
of [Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
for both parities and the distinguished-occurrence
proof of Connected §3. In a term containing $i$, first
sum the occurrence containing $i$ over its anchors.
Each remaining occurrence costs its hit norm. By (3)
their site part is at most the sum of all $u_i$, up
to a scale polynomial for the change to a hit. The
background hit is at most $P(H_{r-1}+D_{r-1})$.
Consequently the multiplier at incoming radii is bounded
by $C_A l^{-3}+P(H_{r-1}+D_{r-1}+P_0/Q_0)$.
Fix the output cover reserve as in Sites, with a
spare exponent to convert anchors and make the radius
change. Take the original $l$ large enough for the
linear half allowance as in Sites §3, then $Q_0$
and the delays to make this multiplier at most
$l^{-\lambda}$. The estimate is applied to the whole
component containing the indicated label. In an entry
with several site labels use the support argument
below to change **all** those radii together. This
proves (3) by induction.

For two or more site labels in a connected support,
Sites (6) applies to these sites alone. Other anchors
and mass insertions can only increase the cover
needed. The visiting argument there gives
$\sum_{i:h_i\ge r}l^{h_i-r}\le C n_X/K$ for cover
$n_X$. It pays all changes from $r-1$ to the final
site radii using only the spare exponent. This
includes the case of an extracted scalar. For a
single site, pay its one step change in (3).
A new scalar with one site and **no** other insertions
vanishes by charge two modulo four. With other
insertions it needs a new estimate.

Specifically, restrict to exactly one site $i$ and
at least one mass or local insertion. The cost of
that part including the new scalar is at most
$$
              P(a l^r \rho+a^{21/10}l^{6r/5})\,u_i(r).             \tag{4}
$$
At the first step this follows by distinguishing
both the site and a required background occurrence in
Local (1). At later steps the linear bound on this
part is at most $l^{-\lambda}/2$ before increasing
the radius. Every nonlinear term with just the one
site must have another input, necessarily from the
background in (2) or Stop (2). Rooting at the site
bounds this forcing by $P(H_{r-1}+D_{r-1})u_i(r-1)$
at incoming radii. Divide the recurrence by $u_i(r)$
after the radius increase. The resulting multiplier
is at most $1/2$ and the displayed background envelope
is increasing. Summing proves (4). This step retains
the factor $a l^r$ on a mass. A bound just by $\rho$
would fail at the next operation.

For a scalar of (4) pay the remaining change to final
radii. Even replacing $l^{\alpha h_i}$ by $D_0^\alpha$
and summing over **all** steps gives a cost per label
at most
$$
  \frac{P}{1+k}\, D_0^\alpha
          \sum_{r\ge1}l^{-\lambda r}
                (a l^r \rho+a^{21/10}l^{6r/5})
       \le \frac{P}{1+k}(a^{7/10}\rho+a^{9/5}) .                   \tag{5}
$$
Thus the singleton scalar costs are bounded uniformly.
All other costs of (3) have a summable
$l^{-(\lambda-\alpha)r}$ and total $O(1)$ after
the choice of $Q_0$. At the stop retain the full
exponential and disjoint packing, apply (3) of Stop
for the normalization and pair with $\xi_t$.
Undoing the radii costs $[(1+k)a^{2/5}]^2$ per
chosen local row, and $Q_0(1+k)l^{-\alpha h_i}$
per chosen coordinate. On a separated site the
last power is at most $(2K l b_y/D_0)^\alpha$.
Apply the square root to the two complementary
readings in Source (5), integrate by Cauchy–Schwarz
and sum at most $2^k$ choices. This proves (1).

## 4. Many derivative groups and the short Fourier comparison

Here the original $j$ slots are unscaled coordinates.
We also need the sharper dependence on the number of
separated added groups in
[Moving (1)–(3)](../overlap_adjoint_20261205/overlap_division_moving_dec24.md).
There are no summed local rows in this use. Take $j$
original slots, $k'$ separated derivatives and $q$
prescribed events as in Moving (2), with
$j+k'+q\le a^{-1/2000}$. In the same units as (1),
$$
 [\mathbf1_{\mathcal B}\|\partial_{\rm list}T^m_{I,t}\|]_m
 \le K_t[C(1+j)^{13/100}y^{\varepsilon/2}]^j
              y^{-k'/16}e^{-c S_y^2 q},
 \qquad S_y=\exp((\log\log y)^2).                                 \tag{6}
$$
We verify the changes to Moving, including its uses of
[Retained (4)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
and [Bonds §§2–5](../overlap_adjoint_20261205/overlap_division_bonds_dec24.md).
The second use is for a bounded number of probes with
no original coordinates and $10\lceil\sqrt y\rceil$
separation, as in
[Fourier §1](../overlap_adjoint_20261205/overlap_division_fourier_dec25.md).

* On the paired lists use the actual radii of Sites
  (4)–(5), with weight $(1+j)^{-13/50}$ on the
  original coordinates at zero length and unit weight
  on the added groups. The condition on the descendant
  sums is reproduced by Sites §4. In the second use,
  Fourier §1 bounds the descendant sums by a fixed
  constant after delay, since the only positive lengths
  satisfy $l^{h_i}\le C\lceil y^{1/32}\rceil$. In both
  uses positive lengths obey $l^{h_i}\le y$. The local
  hit bound of Sites §3 for the probes now has the
  additional $P\rho a l^r$ of Stop (2). This fits
  the $y^{-\varepsilon/2}$ smallness test there after
  delay. In detail, the distinguished estimate
  [Marked (2)](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
  has the same linear part, and the nonlinear rooted
  sum has at most a further fixed polynomial times
  that hit in its multiplier. At raw startup enter
  the signed mass bilinears on the same raw list
  as the forced bilinears before any independent
  overcount, with the total coefficient per site
  increased by $C m$. The multiplicity on a failed
  site is still bounded by the available coordinates.
  The prescribed flags and smooth noise majorants
  of Retained §2 use the same assigned seed once.
  Their restored indicators enter both factors of
  Source (5).
* If two or more probes occur, charge all outstanding
  radii by Sites (6). A single flag or noise label has
  no length. For just one bilinear there is a new scalar.
  Repeat (4) without local rows and with (3) replaced
  by $C y^{-\varepsilon}\omega_i
  l^{\alpha\min(r,h_i)-\lambda r}$ from Sites (5).
  The factor $P\rho a l^r$ still bounds the part
  containing any positive mass degree, including at
  raw startup. Even multiplying by $y^\alpha$ to
  restore its missing radius costs only $P\rho$
  after summing in $r$, per probe. This proves the
  paired estimates of Retained (4), with an allowed
  fixed factor per letter or event. There is no
  factor growing with the group count **per**
  additional probe. For the nonsparse errors use
  zero lengths, drop events and use (1) with $b=f=0$.
  The price is at most
  $K_t\exp\{C(1+j+k'+q)\log(2+j+k'+q+y)\}$.
* Differentiate the **full** polynomial. The first
  column derivative and the wedge on any new output
  contact have price $C_l a^{9/5}$ by Moving (1),
  since $t\le n/4$. Use the physical centered argument
  with the fixed unit contact for the bare derivative
  and undo the slot scaling at the end. The resulting
  factor is at most
  $(1-m)^{-(j+2k'+12V_t)/2}=1+o(1)$ in both ranges.
  Mixed derivatives of the bare matrix are $(1-m)$
  times those at zero. Use the original free row $G_R$
  at $R=\lceil y^{1/32}\rceil$ in Bonds §§3–4.
  As in [Links §2](../mass_gap_d01_vanishing_sea_mass_20261229/links.md),
  the residual row gains $-mG_R(1-D)$ of absolute
  row sum at most $C m R$. The beyond-box tail is
  exponentially bounded by locality. Off diagonal the
  two-equation contact uses $D_m C^{-1}$. The free
  internal trace still vanishes by the traceless
  color generator. Hits on the retained list cost
  at most $C_l R a^{9/5}$ by the wedge calculation
  of Moving §3, with no factor counting the output
  slots. The sign rules are the same ordered contact
  rules with $D_m$.
* Use the nonsparse price for joined or long tails,
  with the additional $\exp(-cH)$, $H=\lfloor a^{-1/100}\rfloor$
  or $H=\lceil\sqrt y\rceil$ respectively. These are
  absorbed as in Moving (3) and Fourier §1, since
  $1/2000<1/100$ and $S_y^2=y^{o(1)}$. Each remaining
  disjoint box uses the separated groups above.
  The new price $C y^{2\varepsilon}mR$ leaves the strict
  powers $\alpha/32-2\varepsilon>1/16$ and
  $1/2-3/32-2\varepsilon>1/16$ of Bonds §5
  unchanged after delay. Apply the one paired estimate
  on all the groups and take the complementary square
  roots. This gives (6).

In particular [Conditional §3](../overlap_adjoint_20261205/overlap_division_conditional_dec25.md)
holds for the massive vector. The conditional measures
of selected bonds are the original gauge probabilities
with their auxiliary likelihoods. The sea insertion was
kept in the polynomial estimated in (6). With the same
$M=\lceil C_1\beta_{\rm bare}\log\beta_{\rm bare}\rceil$
selected bonds on a segment the sum of contraction,
one derivative and failure costs at most
$$
           (1-c_l/\beta_{\rm bare})^M+C_l y^{-1/16}
                       +C_l M e^{-c S_y^2}\le y^{-1/32}.
$$
For $1\le j\le a^{-1/10^6}$ a coordinate-monotone
single-use stretch of $D_*$ steps, with the separation
from the word and the other multipliers of Conditional §3,
therefore gives the signed bound $K_t a^{8j}$ before
restoring the endpoint weights. Indeed
$\lceil400j\log(1/a)/\log y\rceil$ segments with gaps
$\lceil300 a^{-1/100}\rceil$ fit and the power pays
the original slot price in (6). A complete-line
evaluation costs $2^{3V_t}$ once.

In the bounded-probe range the convolution contraction
and reserved Haar estimates of Fourier §§2–4 act on
the same gauge probabilities. In (5) there use (6)
for the first alternative and its bounded number of
derivatives for the reserved smooth bonds. Thus the
single and several-product estimates Fourier (3),(6)
hold at the same length
$h_*=\lceil y(\log y)^{3/2}\rceil$ with price $K_t$,
for arbitrary prescribed inverse powers of $y$.
Use them on the unscaled vector, on $p_m$ by the
empty entry and on $\nu_m$ by the complete-line
evaluation, absorbing the last norm in $K_t$.
The norm of the vector is bounded **by** this last
reading. We use no Fourier estimate on the norm
obtained by linearity.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
