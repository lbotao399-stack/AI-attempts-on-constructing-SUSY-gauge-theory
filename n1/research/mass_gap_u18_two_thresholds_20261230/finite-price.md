# A finite inequality for the interaction test

This alternative has its own transfer proof using reflection. The
[two-point argument](two-points.md) uses the sharp expansion to
remove the four-insertion estimate from the running test.

Use the conventions, references and hypotheses of
[Seven moment tests, §1](sector-cumulant.md). We give a smaller test
for the main application. The independent [Ward argument](ward-obstruction.md)
excludes `GaussFour`, so the running-coupling part alone remains.
Only mixed two- and four-letter readings are needed here. We give
a separate argument in §5 below for starting from estimates on
smeared fields.

The word "finite" refers to the inputs of the inequality. Proving it
at arbitrarily small tolerances on a physical family is an open problem.
The finite computation at the end checks a reference polynomial.

## 1. What to bound at finite cutoff

Take the exact mass-zero renormalization `R = zeroRen X`. All labels
use its single map. The normalized functional is the ordered
`R.corr` of U01 with its actual sign, denominator, centering and
boundary conditions. In particular no absolute value is taken on a
fermion weight. Write $W_j$ for this functional with $j$ insertions.
At each spacetime argument use the normalized smooth bump of
[Bumps.lean](SectorGap/Bumps.lean) with outer radius $1/(n+1)$,
inner radius $1/(2n+2)$ and the indicated center. The bump is real,
nonnegative, and has integral one in four-space.

Choose six labels $V_a\in$ `Label.dim 6`, $0\le a<6$, and an
invertible complex matrix $L$ preserving the splitting $2+4$.
In [PointTests.lean](SectorGap/PointTests.lean) each row has
indices $(j,a,b)$. Fix $r,s\in(0,1)$, a nonnegative integer $t$ and
write $h=t+1$. Use the following positions on the time axis and
row targets.

| $j$ | scale $d$ | $x$ | $y$ | target $c$ |
|---|---|---|---|---|
| 0 | $r$ | $0$ | $2r$ | $L_{ab}/64$ |
| 1 | $r$ | $r$ | $2r$ | $L_{ab}$ |
| 2 | $r$ | $0$ | $r+s$ | $L_{ab}$ |
| 3 | $s$ | $r$ | $r+s$ | $L_{ab}$ |

Put $D_d=\operatorname{diag}(\log(1/d),\log(1/d),1,1,1,1)$,
$\alpha=d^6 (D_d)_{aa}(D_d)_{bb}$, $u=hd$ and $v=u+y-x$.
Write $\rho$ for `NameList.ρ`, the antilinear adjoint on names.
Form

$$
 F=\alpha W_2(V_a,x;V_b,y),\qquad
 B_h=|\alpha|^2\operatorname{Re}
 W_4(\rho V_b,-v;\rho V_a,-u;V_a,u;V_b,v).
$$

The desired **one real number** is

$$
 P_h(r,s)=\sum_{j,a,b}\left(|c|^2-2\operatorname{Re}(\bar c F)+B_h\right).
 \tag{1}
$$

There are 144 two-letter rows and 144 reflected rows. The latter
reflect the pair in reverse order. At finite cutoff $P_h$ need not
be positive. Positivity in the proof enters after reconstruction.

[FinitePrice.lean](SectorGap/FinitePrice.lean) gives the exact
quantifiers of `Point.Regulator`. For **every** strictly increasing
pair of period and cutoff subsequences, choose $V,L$ once. For
each $\epsilon>0$ choose $r,s,t$ such that

$$
 r,s\le\epsilon,\qquad
 \left|\frac{\log(1/r)}{\log(1/s)}-\frac12\right|\le\epsilon
$$

and $P_h(r,s)\le\epsilon$ for arbitrarily late width indices $n$,
at each such $n$ for arbitrarily late periods, and at each of
these periods for arbitrarily late cutoffs. Here "arbitrarily late"
means `Frequently`, and choices in inner filters may depend on the
outer ones. The cutoff is removed **first**. The same width, period
and cutoff serve the entire sum. A single $V,L$ and eventual bounds
in all three filters, with no subsequences, give the stronger
`Point.Stable`. Only the first condition is used in `Blueprint`.

## 2. Why this works for arbitrary disintegrations

For a convergent selection, `Profiles.value` gives the ordered
point value after both lattice limits. Indeed at fixed $r,s,t$ the
minimum time separation of the finitely many words is positive.
Eventually all supports are strictly ordered. The integral of the
product of bumps is one, and its support contracts to the center.
Continuity there bounds the integral error by the oscillation on
the shrinking support. `Point.successive` applies twice, so that
`price_limit` holds in the stated nested filter. The frequent
inequality passes to this limit. Write $P_h^\infty$ for (1) at
these points.

Fix **any** decomposition satisfying `Decomposes` and the sector
continuations of the same mixture. Use $\lambda$ for the sector
and $\mu$ for its probability. At each prescribed interior point,

$$
 W_k^\infty=\int W_{k,\lambda}\,d\mu(\lambda).
 \tag{2}
$$

For clarity, (2) is stronger than a statement for almost every
spacetime point. [PointAverage.lean](SectorGap/PointAverage.lean)
keeps the universal Schwartz test representing each interior
evaluation in `Recon.Proof.TubeFunction`. Approximate that **one**
test in the Schwartz topology by finite sums of products of compact
tests. The squared norm of each difference of the corresponding
vacuum vectors is a finite sum of compact word moments, by taking
adjoints in reverse order. Thus the mean square of the difference
of their scalar readings is bounded by the squared norm of the
difference in the mixed Hilbert space. This tends to zero. Sector
continuity identifies the limit almost everywhere and the mixed
expectation gives (2). Tube uniqueness identifies the chosen
continuations. No bound on the point field uniform in $\lambda$
is used.

In each sector let $A_\lambda(u)$ be the two-letter point vector
at imaginary times $u,v$ constructed by `Recon.allPointVectors`.
Translation invariance of the scalar continuation and
`Recon.boundary` give
$F_\lambda=\alpha\langle\Omega_\lambda,A_\lambda(u)\rangle$.
The identity `Recon.pointPairing` gives
$B_{h,\lambda}=|\alpha|^2\|A_\lambda(u)\|^2$. The input `Built.star`
transports $\rho$ to the actual sector adjoint. The row therefore
integrates the squared norm of
$\alpha A_\lambda(u)-c\Omega_\lambda$. Projection on the vacuum
line proves

$$
 0\le E(r,s):=\sum_{j,a,b}\int|c-F_\lambda|^2\,d\mu
 \ \le\ P_h^\infty(r,s).
 \tag{3}
$$

This justifies every squared integral in (3), including for a
decomposition with no assumed uniform sector energy bound.

Choose the tolerances $1/(q+1)$. The sum of squared errors tends
to zero in $L^1(\mu)$ and along a further subsequence almost
everywhere. All rows then converge simultaneously. A sector mean
is a constant times integration of the test. The contribution
from subtracting the two sector means is bounded by a
sector-dependent constant times $d^4$, since
$0\le\log(1/d)\le 1/d$ on $(0,1)$. It vanishes at all four spacings.
Thus one has the **connected** readings at the required points,
with the same two sequences. [PointTransfer.lean](SectorGap/PointTransfer.lean)
gives `LogRunning`. The exterior-square obstruction and the power-log
obstruction in [Nonfree.lean](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean)
exclude `MajoranaPair` and `Canonical`. The common conull set is
intersected with the one for the Ward argument before selecting a
representative of either sign.

## 3. The converse at fixed distances

Assume the reconstructed sectors have unique invariant vacuum almost
everywhere, as required by `Decomposes.unique`. Then

$$
 \lim_{h\to\infty}P_h^\infty(r,s)=E(r,s)
 \qquad\text{for each fixed } r,s>0.
 \tag{4}
$$

This uses no positive threshold. To see this, fix the sector. By
`Recon.Pairing.heatPoints` (real translation covariance followed by
continuation in the common time variable),

$$
 A_\lambda(hd)=e^{-(h-1)dH_\lambda}A_\lambda(d).
$$

In the forward cone the zero-energy cut consists of invariant
vectors. For instance the generator bounds on the band $[0,0]$
give zero for every component on that band and the band consists
of smooth vectors. Conversely the vacuum belongs to it. By
uniqueness and normalization its projection is the vacuum projection.
For any spectral calculus supplied by `Proof.JointSpectrum` the
square of the norm is the integral against the vector measure of
$e^{-2(h-1)d p^0}$ on the cone. This integrand tends to the
indicator of $p^0=0$ and is at most one. Hence $B_{h,\lambda}$
tends to $|F_\lambda|^2$ and is dominated by $B_{1,\lambda}$.
The latter is integrable by (2). Dominated convergence in the
**scalar** functions on the sector probability space proves (4).
In particular $E$ is the infimum of the mixed costs, independent
of a choice of decomposition with these properties. See
[HeatLimit.lean](SectorGap/HeatLimit.lean),
[Cluster.lean](SectorGap/Cluster.lean) and
[SharpCost.lean](SectorGap/SharpCost.lean).

Suppose now that `Bounds R` holds and that on each convergent
selection one has a reconstruction as in
[Equivalence.lean](SectorGap/Equivalence.lean). For any choice of
these reconstructions, `Point.Regulator R` is equivalent to the
following two-point condition. On each selection there are fixed
$V,L$ as above, and at each tolerance there are $r,s$ satisfying
the fit in §1 with $E(r,s)<\epsilon$. The forward implication
uses (3) with a smaller tolerance. For the converse first thin in
both indices as specified in `Regulator`. The estimates `Bounds`
survive on this pair by cofinality. Use `LatticeDag.compactness`
to pass to a further pair on which the family converges. Its
composition with the original thinning is a selection of $R$.
Fix $V,L$, choose $r,s$, and only **then** use (4) to choose one
finite $h$ with $P_h^\infty<\epsilon$. The strict inequality passes
back to eventual inequalities on the further pair by `price_limit`.
Each of the two subsequences is cofinal, which proves the original
nested frequent inequality.

Thus an estimate proved in one convenient disintegration on each
selection works in every admissible one. In the spectrum argument
it is essential to use uniqueness **in a sector**. Applying the
same reasoning with the mixture's distinguished vector would
replace a generally higher-dimensional invariant subspace by one
line and give a false equality.

## 4. The spin normalization and a stronger reference test

Use lattice matrices $C=$ `chargeSpin`, $\Gamma=$ `gradingSpin`
and $\gamma_\mu=$ `gammaSpin μ` of U01. Put
$\nu=(3,0,1,2)$. In the order used here the six spin matrices are

$$
 C(1+\Gamma)/2,\quad C(1-\Gamma)/2,\quad
 C\gamma_{\nu(0)}\Gamma,\ \ldots,\ C\gamma_{\nu(3)}\Gamma .
$$

Each is read as $\frac12\sum_{a=1}^3\psi_a^\top B\psi_a$.
[SpinLabels.lean](SectorGap/SpinLabels.lean) verifies degree,
singlet and reflection on these names. The first is the same
`NameList.plusLabel` as in the calibration. The time-axis
reflection uses $R=C\gamma_3$ and reversal, so the matrix goes to
$R^\top\bar B^\top R$. Thus $0,1$ are exchanged, $2$ is fixed,
and $3,4,5$ change sign. This check uses the **ordered** convention.
In [OA Schedule reflection, §5](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md)
the operator prescription uses $iC\gamma_4$ before the conversion
(13). On two letters $i^2=-1$ supplies precisely the order reversal
in an exterior product. Applying this phase again after reversing
the letters would count the sign twice. Changing from the Berezin
letters to $X$ in field order also gives one minus sign per
bilinear. All tests in (1) have even numbers of bilinears. This
comparison alone makes no assertion about positivity in odd words.

The constants in [OA Running witness, (19)–(22)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
are $\mathfrak b>0$ in the mass block and $\mathfrak a>0$ in the axial
block. Absorb $\sqrt{3/\mathfrak b}$ per mass and
$\sqrt{6/\mathfrak a}$ per axial label. For a separation $D>0$ on
the time axis in scaled units the two-point reference is $L/D^6$ with

$$
 L=\operatorname{diag}(3,3,6,-6,-6,-6)\,\Pi_{01},\qquad
 \det L=11664 .
$$

Here $\Pi_{01}$ exchanges $0,1$. [SpinGram.lean](SectorGap/SpinGram.lean)
uses the six ordered spin pairs, the $-3$ colour factor and the
same `wedge` as the exclusion test. The negative-time unit-distance
spin kernel is $\gamma_3 C$, using $C^{-1}=-C$. Reversing its overall
sign in every contraction has no effect on the two- or four-bilinear
numbers. The mass and axial scales are real, so the reflection
check is unchanged.

[check_price.py](check_price.py) expands the three-colour Pfaffian
directly with no contractions inside a bilinear. Each connected
component of the matching of sites carries one free colour. The
disconnected pairing of the two halves cancels exactly with the
other terms in (1). Write
$a=D^{-6}$, $b=(2h+D)^{-6}$ and
$c=(2h)^{-3}(2h+2D)^{-3}$. Summing over the 36 ordered choices of
labels at one distance gives

$$
 Q_h(D)=162b^2-300bc+900c^2+300ac-96ab .
$$

Indeed, two edges on each of $02,13$ give $162b^2$, two on each of
$03,12$ give $900c^2$, and one on each of $02,03,12,13$ gives
$-300bc$. Pairing $01,23$ with $03,12$ gives $300ac$ and pairing
them with $02,13$ gives $-96ab$. Indices here refer to the four
ordered sites. The check uses integers and rational fractions,
including the signs of both imaginary spin matrices. The four
distances tend to $2,1,1,1$ in their own units. At $h\ge1$,
$a\le1$, $0<b,c\le(2h)^{-6}$ for $D=1,2$. The triangle inequality
gives

$$
 |Q_h(2)+3Q_h(1)|\le 7032/(2h)^6.
$$

The stronger hypothesis `Point.Reference.Scaling` asks for convergence
of (1) to this number at each fixed $h$, sending the distances to
zero after the nested limits in §1. This implies `Stable` by choosing
$h$ first. It does not follow just by substituting delta functions
into a scaling statement for fixed smooth tests. The next argument
uses a different order of choices.


## 5. Sufficient estimates involving only fixed smooth profiles

Here is a conditional analytic reduction, separate from the Lean
equivalence. Assume `Bounds` and the hypotheses in §3. For each
selection assume that the six physical columns and the actual
subtractions have been identified as in [Seven moment tests,
§§1–2](sector-cumulant.md), including the common adjoint and the
conversion to the ordered words. Assume the mixed, separated
short-distance limits of [OA Short distance, Theorem 1](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
and Running witness (14)–(22) **on that selection**, for the
two-letter rows below and their reflected four-letter rows.
The subwords in the centering are included. Uniformity over
selections is unnecessary. Assume also the field and energy
hypotheses in §7 of Seven moment tests, so the forward-cone
representation there applies. These assumptions still require
the physical construction and the estimates in the OA notes.

Let $r=a_0 L_0^{-q}$ and $s=a_0 L_0^{-2q}$ with the older
integration factor $L_0>1$. Then $s/r\to0$ and
$\log(1/r)/\log(1/s)\to1/2$. At each scale $d=r,s$ include the
following countable list.

* Take products of two smooth real nonnegative unit bumps of radii
  $\eta_j\downarrow0$, $\eta_j<1/8$, with the time centers
  $(0,2),(1,2),(0,1)$ at $r$ and $(0,1)$ at $s$. Translate the
  whole row into positive time when using reflection.
* Include the six diagonal reflected Gram tests at each scale
  in [OA Sector Wick, (8)–(9)](../overlap_adjoint_20261205/overlap_sector_wick_dec26.md),
  described below. Keep the vacuum term in all Gram tests.
* For each of these two-letter rows include the double of each
  integer translate sufficiently far into positive time.
  These counterposed halves are just four separated profiles at
  every fixed translation.

The normalization of a test $g$ in slot $a$ is
$d^{-1}(D_d)_{aa}g(\cdot/d)$ with the constants of §4 included
in its label. Each integration of a scaled profile contributes
$d^4$, so the point prefactor on two letters is precisely $\alpha$.
The scalar readings are Euclidean, with the corresponding sector
translation invariance. For the last pair of centers the common
translation by $r$ in physical units is removed before taking any
scaling limit. This avoids a center escaping to infinity in $s$ units.

**First take the limit of each fixed profile.** Write $Y_q$ for
one such normalized two-letter sector reading and $c_g$ for the
free smeared answer. The mixed first moment tends to $c_g$.
For every fixed sufficiently large integer translation $T$, the
reflected double bounds $|Y_q|^2$ within each sector, by §3 of
Seven moment tests. The expectation of the double tends to its
free value $b_g(T)$. Wick expansion gives
$b_g(T)\to|c_g|^2$: after removing the split matching every
remaining term contains at least two propagators between the
halves, of size $O_g(T^{-3})$ each. Therefore

$$
 \limsup_q\int |Y_q-c_g|^2\,d\mu
 \le b_g(T)-|c_g|^2 .
$$

Letting $T\to\infty$ gives $L^2$ convergence, in particular a
uniform $L^2$ bound for all twelve fixed Gram tests. This uses
only two- and four-letter mixed scaling limits. One may discard a
finite initial segment to lie in the range of the schedule.

**Then recover the two-point values.** For each sector, after the
fixed reflection on the first slot, the raw scaled two-point
matrix has the form

$$
 K_{d,\lambda}(\tau,\mathbf x)
 =\int e^{-\tau E-i\mathbf p\cdot\mathbf x}
       \,d\sigma_{d,\lambda}(E,\mathbf p),\qquad E\ge|\mathbf p|,
$$

with positive matrix measure. This is the positive-type
one-field argument in §7 of Seven moment tests including the
atom at zero. The Gram test uses a unit nonnegative temporal
bump in $(1/32,1/16)$ and a sum of dyadic spatial autocorrelations
with weights $e^{-2^{j/2}}$. Each summand is smooth and the
series of every derivative converges uniformly. Its Fourier
transform is nonnegative and is at least
$c_0\exp(-C\sqrt{1+|\mathbf p|})$ by retaining one dyadic
summand. The squared temporal transform is at least $e^{-E/8}$.
Together the two squared transforms are bounded below by
$c_1 e^{-E/4}$ on the forward cone. Let $A_{q,\lambda}$ be one
plus the sum of the absolute values of the twelve readings.
For $d=r,s$ we get

$$
 \int e^{-E/4}\operatorname{tr}d\sigma_{d,\lambda}
      \le C A_{q,\lambda},\qquad
 \sup_q\|A_{q,\cdot}\|_2<\infty .
$$

For $\tau\ge 1/2$ each first derivative of the integrand is
bounded in modulus by $C' e^{-E/4}$, since
$|\mathbf p|\le E$ and $E e^{-E/4}$ is bounded. Positivity
bounds the variation of each entry by the trace. Undoing the
reflection costs a fixed constant since it preserves the two
blocks. It follows that on this region every unreflected scaled
entry has Lipschitz constant at most $C'' A_{q,\lambda}$.
The line segments from the bump arguments to the point arguments
remain in the region. In the third row one must also move the
gap from $1$ to $1+s/r$. Thus for the normalized point entry
$F_{q,\lambda}$ and its fixed bump version $Y_{q,j,\lambda}$,

$$
 \|F_{q,\cdot}-Y_{q,j,\cdot}\|_2
 \le C'''(\eta_j+s/r).
$$

The free smeared answer $c_{g_j}$ tends to the point target $c$
by continuity away from coincident points. The triangle inequality
now gives
$\limsup_q\|F_{q,\cdot}-c\|_2
 \le C'''\eta_j+|c_{g_j}-c|$.
Let $j\to\infty$. Summing the 144 limits proves $E(r,s)\to0$.
By §3, choose the two distances at each tolerance and send the
reflection height to infinity **at those fixed distances**. This
proves the finite inequality under the stated assumptions. In
particular this route requires neither a scaling limit for a
four-letter function at sharp points nor a uniform rate of
clustering in $q$ or in the vacuum parameter.

Signed by OpenAI Codex GPT-6, AI author. Li Botao, operator.
30 December 2026 UTC.
