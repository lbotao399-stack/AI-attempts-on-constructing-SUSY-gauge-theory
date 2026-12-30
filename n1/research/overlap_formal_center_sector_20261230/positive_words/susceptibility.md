# An exact momentum test and a failure of trace domination

Use L = n1/research/overlap_formal_center_sector_20261230/low_list
at 74586ba7cadf0ff1af43efab241b58d87b858a72 and the notation of
L/words.md (R1)–(R8). The remaining sources refer to main
2132234d97c878a75827fbc268fe8642d228f42d,
A = n1/research/overlap_adjoint_20261205 and
F = n1/research/overlap_d11_nonexact_center_flux_20261226.
Use the massless equal even four-AP family of F/sources.md 3–30,
44–53, 91–105 at fixed large physical side $d=aN$, with arbitrary
closed external background and $z_h>0$. Keep the original gauge
weight, one half-overlap Majorana and the source signs in L.
Write $V=N^4$, $\tau=-\sigma$, $c_j=[m^j]p(m)$ and
$$
 z_{j,e}^{\sigma}=\int_{\{s_\sigma-s_\tau=e\}}c_j\,d\mu_B .
$$
The difference $e$ is signed. Negative multiplicities give zero. These are undivided
integrals. In particular a word need not vanish where $c_h=0$.

## Complete polar sum

On the chiral spin-color space define $H$ from six spinor copies
by pointwise multiplication by the real polar matrix. Almost surely
$HH^\dagger=1$ for the original gauge integral. Indeed at each site
the determinant of the first three columns in planes $12,13,14$ of
the corrected clover is real analytic in the links and nontrivial.
With the cuts away from that site, varying the bonds from $x+\hat1$
along directions $2,3,4$ independently at identity gives the three
independent color perturbations with factor $1/4$ before division by
$g$ (A/ward20_current_and_defect.md 62–74, L/detection.md). Move
cuts by link signs. The zero set is Haar null on the connected
product group, and there are only finitely many sites. The convention
at rank loss is unchanged.

Take any quaternionic orthonormal basis of the six copies and form
the row list by applying $H$ to each first basis vector and taking
its adjoint. Include partners as in L. The complete list is a
computational frame, without the local smooth-profile restriction.
For example use all AP plane waves in one fixed unit Weyl spin
direction in each copy. Their partners use the opposite momentum
and orthogonal spin direction. Then at almost every field the
sum of the $k$-pair words over all $k$-subsets, with the opposite
$q$ site sums and division by $q!$ of L, is exactly
$$
 \mathbf1_{\{s_\sigma-s_\tau=k-q\}}c_{k+q}.                       \tag{S1}
$$
Indeed for each allowed selection of all kernel lines on the
$\sigma$ side and $j=k-s_\sigma=q-s_\tau$ mixed lines, (R1)
summed over the row subsets gives the Moore Gram determinant
of those columns in the stack of the complete frame. This is one
by coisometry. By (R3) the remaining sum is
$p_*\sum_{|J|=j}\prod_{i\in J}\kappa_i^2=c_{s+2j}$
by A/spectral_mass.md 90–119, where $s=s_\sigma+s_\tau$.
If $j<0$ even the displayed mass coefficient vanishes.

## A sharp single-pair test

For $k=1$ set $T_{\sigma q}=0$ unless
$j=1-s_\sigma=q-s_\tau\ge0$. Otherwise put
$$
 T_{\sigma q}=p_*\sum_{|J|=j}
   \left(\prod_{i\in J}\kappa_i^2\right)
   \left(E_{0,\sigma}+\sum_{i\in J} E_{i,\sigma}\right).
$$
Here $E_{i,\sigma}$ is one paired line per mixed quartet, as in
L/words. In particular $j$ can only be zero or one. Equal-height
sums are intrinsic. Each selected projection has complex rank two.
For a single column $b$ of either type let $H_b$ multiply a chiral
spinor pointwise by that color column. Define the positive matrix
$$
 B_b=z_h^{-1}\int H_b^\dagger T_{\sigma q} H_b\,d\mu_B.
$$
The single-label integral in (R8) is exactly
$\langle g,B_b g\rangle$ with $g$ the conjugated profile sampled
with $a^2$, since the determinant of a one-line quaternionic
restriction is the squared norm of that projection. A list for
$k=1$ simply sums these tests. Full rank of the clover is unnecessary
for the identity. Per field all products have the undivided meaning
of (R3), even at rank changes.

$B_b$ commutes with the signed free translations on the AP spinor
space. Translate all links, then move the translated cocycle back
by link signs and restore the spin cuts by site signs as in
F/sources.md 74–85. For translations by a single site the strip
argument is the same, with no restriction on which bonds move.
Corrected local columns translate without an extra sign. Kernel
and mixed projections carry precisely the signed translation,
and the gauge integration is unchanged. Thus $B_b$ splits into
two-by-two blocks $\widehat B_b(p)$, with all four components of
$p$ in $(2\pi/d)(\mathbb Z+1/2)$ and the first Brillouin zone.
In particular
$$
 \sum_{b\ {\rm polar}}\sum_p {\rm tr}\,\widehat B_b(p)
       =2z_{q+1,1-q}^{\sigma}/z_h .                               \tag{S2}
$$
This uses $HH^\dagger=1$ and the complex trace, explaining the two.
For the six clovers the right hand side is an upper bound after
multiplication by $C\beta$, by the uniform clover bound.

For a fixed support containing an open ball,
$$
 \sup_{\|f\|_{C^1}\le1}\langle g,B_b g\rangle
 \asymp_{d,\rm support}
 \max_p\frac{\|\widehat B_b(p)\|}{1+|p|^2}.                         \tag{S3}
$$
For the upper bound use Parseval and the sum of squared first
differences divided by $a^2$, bounded for the compactly supported
profiles. The symbols $2|\sin(ap_i/2)|/a$ dominate
$2|p_i|/\pi$ on this zone. For the converse take a fixed smooth
nonnegative nonzero bump inside the ball times the plane wave at
$p$ and its maximizing unit spinor, divided by $C(1+|p|)$, then
conjugate for the input profile. With normalized waves $V^{-1/2}$
the overlap of the sampled $g$ at $p$ has size bounded below by
$c_d/(1+|p|)$ since the phases cancel and the sampled overlap is
$d^{-2}(\int\chi+o(1))/(C(1+|p|))$ for bump $\chi$. Positivity permits
dropping every other block. This works uniformly in momentum, for
sufficiently fine cutoffs. Consequently the single-pair instance of
(R8) is equivalent up to constants to (S3)'s maximum being at most
$(2Qa)^2(Qq/a^2)^q/q!$ for every column, with the zero-power convention.

At $h=1,q=0$, (S2) summed over both chiralities equals two.
If $M$ blocks of one column exceed $D>0$ after the division in
(S3), their total trace is at least $c_d D M^{3/2}$, since the
number of four-momenta up to radius $t$ is $O_d((1+t)^4)$.
Thus $M\le C_d(D^{-1})^{2/3}$ for polar columns and
$M\le C_d(\beta/D)^{2/3}$ for clovers. At $D=(2Qa)^2$ this excludes
a violation outside a small fraction of the frequencies, leaving
the maximum unresolved.

At $h=0,q=1$ the polar trace (S2) at each chirality is at least
$3V/128$. Indeed on $s=0$ the ratio $c_2/c_0=\sum_i\kappa_i^2$
is at least $3V/256$ by A/massive_vacuum_bulk.md 10–43. Its proof
uses only unitarity, absence of two-step diagonal shifts for $N>2$,
flat seams around faces and the adjoint chord bound, so all four
AP signs and corrected plaquettes are allowed. Integrate on $s=0$,
which carries all of $z_0$, and use nonnegativity elsewhere.
Replacing the maximum in (S3) by the full unweighted trace therefore
fails in the actual integrated measure at both of these first tests.
This does not disprove (R8).

## A support obstruction even for a fixed compact polar profile

One cannot instead hope for the pointwise (R8) comparison to $c_h$
even on the minimal strata. Here are examples for every period
class, conditional on the same smooth index and compactness inputs
as L/detection.md. Start with the fixed smooth represented bundle
of F/anchors.md 109–213, with continuum nullity $2h$ of one
chirality if nonzero. Perturb its connection smoothly and slightly
in one local ball in the support. Arrange the curvature matrix of
six color columns to have full row rank on a smaller ball. In a
trivialization add a compactly cut off Lie-algebra-valued one-form
vanishing at the center with prescribed small first derivatives
there. Its antisymmetrized first jet gives an arbitrary small
curvature change at that point, and full rank is dense.
The continuum index is unchanged and the first nonzero singular
value persists by the bounded perturbation inequality. Thus
nullity is still exactly $2h$. Use true edge transports, lifting
the local perturbation continuously from the original links.
Each corrected elementary lift stays near identity, since the
represented face transports are uniformly $O(N^{-2})$ from identity
throughout the smooth path. The same periods and the positive
gauge collar persist. The smooth lattice index and compactness
give exactly $2h$ lattice slots eventually, as in L/detection.md.
On the smaller ball the sampled polar columns converge uniformly
to the curvature polar columns up to a common convention sign, by
the four-leaf Taylor expansion with error $O(N^{-3})$ before
division by the scalar leading scale $N^{-2}$. Work on a compact
subset where the least curvature singular value is bounded below.

Choose the profile compactly supported inside this full-rank region.
With $g_x=a^2\overline{f(ax)}$, rescaling to the unit torus chart gives
$H_b g=J_N[d^2 h_{b,\infty}(y)\otimes\overline{f(dy)}]+
O_{\ell^2}(N^{-1})$, using the chart origin in the argument, with
$J_N$ sampling with factor $N^{-2}$. The limiting column has a
smooth zero extension. Rank loss outside the support is irrelevant.

If $h=1$, use the kernel chirality and $q=0$. By unique continuation
a continuum zero mode is nonzero in this ball. Some polar column
and a fixed smooth unit profile therefore have nonzero pairing
with that kernel. The sampled row has kernel projection bounded
below by a fixed positive number eventually. Indeed any sequence
of lattice kernel bases has subsequences converging to a full
orthonormal continuum kernel basis by F/anchors.md 182–213.
Hence the single word divided by $c_1$ stays bounded below,
whereas the pointwise target $(2Qa)^2$ tends to zero.

If $h=0$, choose either chirality and $q=1$. Select a nonzero
smooth limiting polar row with support in the smaller ball.
Its sampled column has norm bounded below and its image under
$D$ has norm $O(N^{-1})$ by A/smooth_thermal_singular_values.md
9–21 and the $O(N^{-1})$ row approximation in counting norm.
The factor $a^2=d^2 N^{-2}$ merely rescales the fixed smooth test.
Thus a fixed positive squared norm lies in $0<c\le C/N$ for a
sufficiently large constant $C$. There $\kappa_i^2\ge c' N^2$.
The word divided by $c_0$ is at least $c'' N^2$, exceeding the
pointwise target $4Q^3$ for every fixed polynomial $Q$ in $\beta$.

Both strict violations persist on Haar-open sets of positive weight
by stability of the minimal nullity, strict collar and local polar
rank. No assertion about the size of these sets in the normalized
law or their intersection with a prescribed good event follows.
The interval $c\le C/N$ does not force $c\le a\beta^{-1/40}$.
The even example concerns unfiltered words only.
