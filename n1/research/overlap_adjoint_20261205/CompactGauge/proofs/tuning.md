# The common critical point

## Direct mass condition

Use [the separated matrix condition](separated.md), checked by
[the two measured traces](mass.md), with the same
four antiperiodic cuts, equal sides, component and correction sums,
and the same vacuum for all blocks. For each regulator in
[the schedule](history.md) and every real interior tuple of terminal
targets in [the fit](fit.md), use the real bare inverse coefficients
obtained there on each simple orbit, the prescribed [central
coupling](refit.md) and $m=0$. This gives **one** root rule for all
cutoffs and periods. The tuple can subsequently be restricted to
any common subset required by vacuum selection. No exceptional
set is needed for the mass rule.

The lattice side is $3^i n_0 H_N$ in the notation of the
scale schedule, hence at least 32, with $a_N^{-1}=n_0H_N$.
Here $N$ on a subscript denotes the cutoff depth as in the fit.
No pointwise trace bound on length-two axes enters tuning.

For clarity write $A_o,B_o$ for the undivided numerator and
denominator of the two trace rows on a positive dimensional block
$o$. With $Z$ the full physical partition,

$$
 A_o=m_o B_o,\qquad
 \frac{Z}{144}\le B_o\le Z
                   \quad (0\le m_{o'}\le1\text{ for every }o').
$$

This identity is pointwise before link integration on the
cleared physical polynomials, with the full local kinetic and
contact factors. Thus on the simultaneous holomorphic neighborhood
where $Z$ and $B_o$ are nonzero the ideal of the two undivided
rows is the unit ideal and the numerator alone generates $(m_o)$.
The only mass zero is simple. At a simultaneous zero of test
amplitudes in an individual bundle no division is made there.
In particular omitting a saturated coefficient on the basis of
that zero is not allowed. For common mass the normalized average
over any nonempty set of blocks with positive multiplicities also
has exactly this factorization. Independent copies multiply
their actual vacuum factors before removing them.

At the prescribed physical gauge and wave readings use
[the analytic refit](refit.md) independently on the orbit copies
with the same data on permuted ideals. Its mass derivative is
positive at zero. Intersect the finitely many image intervals
and take half their least radius, further restricting as in
[the physical comparison](refit.md). On the center the spin
mass variable is already $m$ and its gauge coordinate is fixed.
One quantitative choice avoids solving for the image radius.
On each orbit use a closed disk $|u|\le r$ inside the analytic
refit disk and put $b=b_N^{\,c}(0)$ and $B=a_N(4/3)^N$.
Then $|m(u)/u|\le B$ there. For $|u|\le r/2$ the Taylor
series of $m(u)/u$ gives
$$
 |m'(u)-b|
 \le B[(1-|u|/r)^{-2}-1]\le 8B|u|/r .
$$
Use the minimum of $br/(16B)$, the two explicit physical
radius constraints of refit and the smaller comparison
radius there, calling the result $r_o$. Then $m'(u)\ge b/2$
on $[-r_o,r_o]$ and the image contains
$[-b r_o/2,b r_o/2]$. The torus uses $m$ directly with its
physical radius. Take half the least of these positive radii.
For this definition the divisions use the common vacuum
including **all** orbits, with the radius taken for their joint
parameter increments. The signed interval uses the polynomial
continuation of the physical law. It requires no positivity
of the separate signed sectors.

At the two common endpoints $\pm m_*$ on this interval,

$$
 A_o(-m_*)\le-m_* Z_0(1/144-1/1000)<0,\qquad
 A_o(m_*)\ge m_* Z_0(1/144-1/1000)>0 .
$$

For the separated matrix readings form the numerator and
denominator after independent averaging. Their ratio is
the same measured coefficient since the entire Ward
numerator vector is $m_o$ times its clover vector. At the
fitted root their real denominator is at least
$4\sum_{\substack{L\\\mathrm{separations}}}d_L^2$.
On the signed interval choose the smaller finite
neighborhood of both measurements as in refit. The
undivided sum of squares on that interval is at least
$2 Z_0^2\sum_{\substack{L\\\mathrm{separations}}}d_L^2$
in the original units by the relative change estimate.
The corresponding signed numerator has the stated sign
with at least $m_*$ times that bound at either endpoint.
The physical root is simple even though the individual
values may be small. For the positive residual the exact
identity is used directly, without propagating an error
through a small separated determinant.

Both kinetic constraints hold throughout the simple-orbit
refit. These extra signs hold for both complete physical
measurements. The local mass is comparable to either with
the explicit cutoff factors of [the signed tangent](refit.md).
In particular the existence proof uses the value zero directly.
It does not require signs of a two-step Wilson-current pencil,
a Wronskian hypothesis, or any change of the clover source.
All clover, current and defect insertions remain those of the
[original Ward identity](ward.md). This is the direct alternative
in each of B08.3.1 through B08.3.6.

## Additive tuning on the full trajectory

The bare coefficient in $D_m=D+m(1-D)$ at that point is zero.
On the local output the exact changes preserve number modulo
$2h^\vee$, and graph normalizations preserve number. At every
order all contractions remove a pair of opposite types. Thus
the same-type local coefficient has **zero additive term** on
the reference fit, including all induced higher exterior degrees.
The full sign and two-sided response of the direction are
verified by the [held-line derivative and refit](refit.md).
This is a statement about the local coupling tested on the
untwisted reference. The physical source is the folded sum.
A nonzero charged correlation in a twisted bundle cannot be
interpreted as an independent bare mass. The same parameter
measures the explicit breaking in the summed microscopic
identity, since the test and its denominator were taken on that
sum.

For each cutoff the physical reading $2\widehat m/a_N$ vanishes
identically at this root. If a positive sequence is used instead,
its physical reading is **exactly** $2m_N/a_N$ on the whole
positive interval, even with the reference kinetic inputs held
fixed. In particular for $m_N=a_N\rho_N$, $\rho_N>0$ tending to
zero, the precision $\epsilon>0$ is met as soon as
$\rho_N<\epsilon/2$. No signed comparison radius restricts this
positive statement. The source estimates on such a sequence
and the vanishing of any kinetic displacement there need their
own proof. This mass-tuning step uses the exact root trajectory
and its simultaneous coupling fit.

If there are no simple ideals, only the free center test is
required. If $d=0$ there is no fermion coefficient, no mass
parameter and no condition to divide by a zero-dimensional
test. The fixed flat sum is unchanged by all these operations.
