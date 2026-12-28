# Independent review of measured shrinking trees and ordered grids

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Nested (1)–(6)](overlap_measured_nested_dec27.md) under
the cited hypotheses**, working-tree blob
**907afb36d315d9771b3f07f3d11f3f81864091a0**.
I checked all 24 local pins against
[Networks](overlap_measured_networks_dec27.md)
**87fce4392b9473174e14d323c690590e144650d0**,
[Endpoint](overlap_measured_endpoints_dec27.md)
**95053738d7184cde5fc35e2dade4b754733fb6aa**
and main **d183397cc627d42af73e3311c399e582060f92a0**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and the original denominator.
Keep the period, sufficiently late output level, degree and
the bounds on the profiles fixed. The variation uses the
invariant output tests of Networks §1.

## Ordered source

In Cells (1) and Hits (5) use the equation, ordinary and output
sources $\xi,\eta,\zeta$ and the physical placeholder $\theta$.
For the actual matrices there, $r=\sqrt a V^T\eta$,
$z=B_t^T\zeta$. The charge matrix $C$ is skew. Interchanging
the odd variables gives
$$
 \xi^T F C^{-1}\theta=\theta^T C^{-1}F^T\xi .
$$
With the combined equation correction and the indicated
centerings, the exponent multiplying
$\Phi(\Psi;\theta+r+z)$ is
$$
 \xi^T F C^{-1}r+\eta^T N\eta/2+r^TC^{-1}r/2
 +\theta^TC^{-1}(F^T\xi+r)
 +\xi^T F C^{-1}z+r^TC^{-1}z .
$$
Here $N$ is the birth matrix. Its factor on two noisy
constant-cell rows of sides $h=3^k,h'=3^{k'}$ is
$$
 \sum_{\substack{1\le l\le\min(k,k')\\\mathrm{common\ births}}}
 a3^{l-1}=a(\min(h,h')-1)/2 .
$$
Each mixed pair costs at most $C a^4$ per site, a birth pair
at most a fixed multiple of this and a fine pair $C a^5$.
The weights in Widths (1) have bounded absolute sum. These
claims use finitely many labels at the indicated site bounds,
including each individual sampled shrinking width. A counting
unit vector concentrated at a shrinking corner need not
satisfy these bounds.

The ordered coefficient of the three physical placeholders
in three shifts gives $(-1)^3$. The cubic in operator order
already carries the opposite sign to field order, yielding
Hits (1) for the sixth row and its negative for the full gauge
equation by Remainder (7). The top forms still use only
$\theta+r+z$. Multiplication at the output uses the reversed
adjoint list of Networks §1. The common source-to-field
permutation acts once on the full external word.

## Shrinking widths

For $k=0$ direct incidences in the notation of Nested §2,
use the reduced witness test of Endpoint after the nonaxial
comparisons. On its retained positions use Networks on the
original coefficient. With $m\ge1$ paths, $j$ output hits
and $i=m-j$, the worst loss at $\epsilon=1/4$ gives
$$
 m/2+2\mathbf1_{\{m\ {\rm odd}\}}+5j/4-(i\bmod 2)/2\ge1.
$$
Indeed for even $m$ an odd $i$ forces $j\ge1$. For $m=0$
the extra fine pair still pays $a$. The mixed and birth
exponential of Cells uses actual paths. The comparison
exponential of Table is obtained after the following step.

With all other multiplier sites fixed, two equal prescriptions
have the single connector of Grid §2 after cancelling the
common terminal runs. In the six-run case cancel the final
$1,4$ first, outside the $3P_0$ layers. The reduced order
is $2,3,1,4$. Unless the table is exact, the first axis of
the reduced order supplies a transverse site coordinate on
the last unequal line. For four against six, the penultimate
six-run line at time $z_4-P_0$ misses both corner times.
Here $P_0=\lceil\beta_{\rm bare}^{14}\rceil$.

For a tree against an extra, the fixed extra corner and
the period are divisible in fine units by
$B=3^{\lfloor\log_3(M)/4\rfloor}$ at sufficiently large $M$.
The time line between $z_4-4B$ and $z_4-3B$ exists after
the stated initial exclusions since $P_0<B$. At tree
places below $B$ all time runs are within the final $B-1$
steps. If the side is smaller than $B$ this exhausts them.
At larger places the tree corner and all earlier first-axis
displacements are divisible by $B$. Thus a shared bond
requires the one residue $0$ or $P_0$ in the first axis.
The count is over the whole fixed period. There is no
factor of the reciprocal shrinking volume. Each other fixed
parallel run excludes at most one first coordinate. With
$D_*=\lceil y^6\rceil$ and $B>D_*$, Source §2 pays every
prescribed power off the exceptional positions. On those
positions Networks pays the signed loss in (5). Since
$M^{1/4}/3<B\le M^{1/4}$ and $y$ is affine in $\log M$,
the remaining $a^{1/4}$ pays this loss down to $a^{1/5}$.
Averages (1) now applies to the comparison polynomial.

## Direct hits

Here rays are allowed. At one specified hit, summing the
root by Force §2 and Hits §2 costs one $M^{1/2}$ for the
row up to the stated losses. Use Retained (7) on the
output columns and Odd (3) on the whole residual norm
when $l-k+i$ is odd. The latter is pointwise in the
positions with no separation requirement. Masks and
displaced blocks have already been estimated absolutely.

For $p=0,1$ direct equation hits, the even $m$ case at
$j=0$ has odd $l+m-2k$. The worst even power in (6) for
$p=1$ is therefore $3/4-10^{-6}$ and the odd power is
at least $3/4$. For three nearby hits and $p\le2$ the
power before other paths is $3-p$. For $k=p=2$ it is
$-3/2$. With $m'=m-2>0$, the additional power is at
least $9/4$ for odd $m'$ and $9/4-10^{-6}$ for even
$m'$. At $m'=0$ this calculation gives only
$$
 -3/2+3/2-10^{-6}=-10^{-6}.
$$
The entire coefficient $\nu_2$ is correctly left out of
the error estimate.

For $p=3$, at each assignment leave the complementary
coefficient intact. Triple (3) gives the volume and
column factor $(d/a)^4(a^{3/2})^3=d^4\sqrt a$ before
the common coupling and units in Triple (2). This uses
only the site bound and also works on either root mask.
Contacts (2) and Table (1) bound the integral of the
complement by a constant, including the permitted
deletions of mixed output terms by Contacts §3.
No power loss can be charged against $\beta_N^{-1/2}$.

I checked 256 exterior identities, 39,366 pairs of equal
ordered prescriptions, 39,366 four-against-six pairs and
206,388 tree and extra time-line configurations. I also
checked 560 no-hit and 4,995 direct exponent assignments
through 32 paths with at most two equation hits. These
finite checks supplement the proof. The no-hit ray
comparison, decay of $\nu_2$ and a spectral gap are outside
this acceptance.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
