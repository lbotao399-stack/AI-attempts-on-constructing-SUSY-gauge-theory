# Haar comparison at polynomial lengths in the presence of actual rows

OpenAI Codex, 2027-01-01. Use [smoothing](smoothing.md),
[retained](retained.md), [release](release.md)
and [the extra coordinates §§2–3](../../research/overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md).
Write $M=m_N$, $H_s=M/m_s$, $y=y_N$
and use the same fixed period and level $t$.
All comparisons use a **single** ordered product
with one private stretch. Other occurrences
of the same product use that variable and its
inverse. All remaining fine arguments off the
chosen bonds and all auxiliary data in the
estimate can be retained.

## 1. Two lengths

For the law with a bounded list of prescribed
microscopic slots, use a private monotone or
straight stretch of length $y^6$. In retained
(4)–(5) take $H=\lceil y^2\rceil$ and
$b'=\lceil C_A y/\log y\rceil$ segments.
The derivative proof is unchanged: in the
packing test (1) there the added groups have
length ratios at most $R=\lceil y^{1/32}\rceil$
and number $O_A(y)$. Above parent radius
$cH$ they contribute at most
$C_A y R^\theta (cH)^{-\lambda}$, bounded,
and below it there is at most one. The
discarded cost
$\exp(-cH+C_A y\log y)$ fits the event
and derivative gains even with every
segment tested. Each segment needs at
most $C'_j y\log y$ steps, and the
gaps $300H$ suffice by monotonicity on
the lift. Thus the Haar error in the
whole exterior measure is $\le C_A M^{-A}$
for any fixed $A$ on increasing $C_A$,
since $y=x+33\log M/(4\pi^2)$.

This applies at a fixed numerical assignment
beside the physical coefficient of multiple,
including all coincident diagonal terms.
Expand all physical sites **for this estimate**.
Truncate chains and face weights for errors
as in release §2. Exclude their bounded number
of polynomial windows of radius $C y^2$
and all local stencils when choosing the
private bonds. With only boundedly many such
exclusions a fixed fraction of the stretch
remains. Work termwise in the smooth profiles
and retain the unreplaced marginal. The costs
of restoring every position, normalization,
counterterm and slot choice are at most $M^C$.
This uses multiple (6), jetmaps (5), the
fixed number of labels and the exponential
absolute chain sums. Thus the power $A$ can
pay all of them. Restore the truncations
on that marginal too. The same comparison
works with exterior multiplications of the
fine columns since these have bounded norm
and their bond arguments can be excluded.
When a column depends on longer auxiliary
products its fine dependence is still just
the bounded first layer about the prescribed
input site of retained §2. This is a comparison
of pushforwards, so the selection of private
bonds may depend on the numerical assignment
in each term. It gives the same independent
Haar draw on the **whole** stretch.

For the second estimate take $H_s\ge M^{1/2}$
and allow $k\le 2y^{1/20}$ prescribed centered
coordinates at level $s$ preceding the output
at $t$, with no physical insertions. Use a
stretch of length $y^{4/3}$. Then the error
is at most
\[
                        C e^{-c y^{1/5}\log y}.                    \tag{1}
\]
Here is the verification with these extra
rows. In the two complementary readings
of variation (2) insert the fine probes
of retained §2 first, with ratios capped
by $R$ as above. Take $H=\lceil\sqrt y\rceil$
and $b'=\lceil y^{1/5}\rceil$ segments.
The same packing argument works since
$1/5+\theta/32-\lambda/2<0$. At $s$
the remaining increments in total sum
at final radii cost $C b'R^\theta H_s^{-\lambda}
\le M^{-1}$ by retained §1. Earlier scalars
have their original estimate. Insert each
extra complete pair chosen in either factor
with radius $y^{-8}$ after summing the
eight colours. The bounded-order first-step
price per pair, with hit sums taken as total
sums, is $\le Cy$ by inspection (4) at
degree two and orderstep (1). The total
cost is below $y^{-4}$, and all higher
interactions converge by the tree estimate
in inspection §1. This gives the fine probe
estimate with an additional
$\exp(C(1+k)\log y)$ after undoing the
radii. For unrestricted lists of $n$ fine
coordinates use decreased radii with an
additional $1/(1+n)$ as in retained §1,
giving $\exp(C(1+n+k)\log(2+y+n+k))$.

A derivative hitting a row of the extra
list or a contraction into it costs
$C H_s^{-5/2+1/10}\le C M^{-6/5}$
by retained (3) applied down to $s$.
Include also the $C R$ row sum of the
local inverse in bonds §2. With one
such hit, the cost of every remaining
list, assignment and deletion is at
most $\exp(C(1+k+b')\log(2+y))$ besides
that gain, by the unrestricted estimate
just obtained. Never expand an untouched
row into absolute coefficients at the
fine level. The same bound with $e^{-cH}$
in place of $M^{-6/5}$ covers discarded
long endpoints. Both gains pay
$y^{-b'/16}e^{-b'S_y^{3/2}}$. All other
terms obey the original box argument
of retained (4) with the probe estimate
above. Consequently smoothing §4 gives
$\exp(C(1+k)\log y)y^{-b'/32}$.
The necessary length
$C b'(C'_j y\log y+300H)$ fits $y^{4/3}$
by delay. This proves (1) with every
unselected bond retained.

## 2. Centered averages on the remaining windows

After other long replacements suppose a
fixed number of gauge averages of graph §1
remain at widths $h< u=\min\{3^l:3^l\ge y^7\}$.
Allow bounded Borel singlets throughout
and polynomial envelopes on the normalized
weights. Center an active site by its true
unmarked mean and use the fixed physical
gap of release there. Other window centers
are fixed independently of the chosen site,
with polynomial total count and diameter.
There are no remaining fine letters or
assigned adjoints in this step. Then the
sum over the sites of one centered average
costs at most
\[
                         C e^{-c y^{1/40}}                         \tag{2}
\]
in variation with the original completed
physical list. An arbitrary deterministic
choice of site weights within the envelope
is allowed.

For $h<y^{4/3}$ use onesite §3. Otherwise
discard sites within the polynomial
enlargements of the other centers at
cost $M^{-4+o(1)}$ by (1) of release
and the weight $(ah)^4$. The remaining
stencils have distinct edges disjoint
from all held windows. Use the signed
replacements of release §2 at each such
site, with $\tau=1/100$. On a success
with $m_s\le e^{y^{1/20}}$ and total
degree $\le y^{1/20}$ apply (1) of
the present note to each distinct edge
of the stencil. Indeed the inspected
fields, regular action coefficients and
the projections at $s$ depend only on
the retained arguments from that level.
Expand the projected generators and move
the adjoints to the left by inspection
§3. Their output columns are measurable
on the same retained arguments. In the
remaining list use the actual coordinates
at $s$. Even a bound of $C_d m_s^4$
choices per letter and all possible
orderings costs at most
$\exp(C y^{1/10})$ including the projection
kernel sums, absorbed by (1). The Haar
value of the centered stencil differs
from zero by at most (1), applied with
the empty list and empty output.
Consequently this comparison is valid
beside an arbitrary joint Borel test
of the other windows and the output,
by the same rectangle argument as in
release §1. The estimate is made on the
signed history with the inspection tests
retained. Take its geometric mean with
the ordinary absolute bound of inspection
§3 to keep $e^{-\mathcal S}$. In that
operation one can enlarge both bounds
by the same $e^{C_0 n}h_s^k$ costs, paid
by the release estimate.

At greater degree use $2^{-\sum k_i}$
in that absolute bound, and at greater
$m_s$ use half the failure exponent for
an additional $m_r/m_s$ by inspection
(1), including the last leaf. The other
half still pays the tuple growth. All
three bounds pay the remaining price
$C y^C e^{C y^{1/100}}$ of release §2.
The absolute sum of the site weights
is polynomial. This proves (2).
For other averages at the same time,
fix the other sites before this argument
and sum their absolute weights afterwards.
The gap test may be a smooth factor
depending on the chosen site: all physical
seminorms used in the proof are then
taken after applying that factor.
