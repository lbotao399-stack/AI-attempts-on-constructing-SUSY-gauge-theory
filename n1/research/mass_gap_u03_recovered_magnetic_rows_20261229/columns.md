# Comparing the original periodic columns

The two estimates below use a common vacuum normalization at each fine
stage. The first gives a ratio through relative errors. The second,
independent, keeps the absolute pressure costs of the reference route.
Neither asserts that the microscopic renormalization group realizes
the comparison. The exact scope of the stationary input is in
[history.md](history.md).

## 1. Fields, source sums and ordered determinants

Fix terminal data satisfying `Simultaneous`. Write $n=S.n$,
$D_*=\max\{\operatorname{markPrice}(p.s),4\}$,
$P=\operatorname{patch}(A_*,n^{-4})$ and
$F=\operatorname{patch}(1,n^{-2})$, where $A_*$ is the chosen magnetic
reference. Put $\mu=\operatorname{linkMeasure}(n)$. The comparisons use
the fine `Micro S` from
[HeldLower](../overlap_adjoint_20261205/MagneticSource/HeldLower.lean) and the
literal signed paths. A vacuum column and a marked column share
$e^{-L.u}$. A normalized chain preserves every compensated integral.

The stationary bounds supply a magnetic and flat Band on the indicated
patches for any common truncation width $k$. [Frames](Frames.lean)
and [Direction](Direction.lean) keep the ordered frames and oriented
determinants of the pinned overlap construction. They select a
normalized quaternionic pair and the corresponding four source columns.

* [Strip](Strip.lean) defines `Mark` using the original normalized short
  stencil, mass bound, source increments and `NormalTerms` at this
  Band and these two probes. For **every** truncation $j$ its real
  weighted reading is at least
  $A=S.\mathrm{weight}\,S.\mathrm{reduced}/64>0$. The source order
  and the factor $S.\mathrm{weight}$ are part of the definition.
* `Plain` requires the actual vacuum word cost at the flat Band to
  be at most $Wn^4\,\mathrm{unitGrowth}(S.x)/S.x$. The late terminal
  scale makes this at most $1/4$. The real empty readings, also for
  every $j$, are at least $L_0=\mathrm{flatVolume}(n)/2>0$ and at
  most $H=(3/2)\exp(3B_0^2/4)$ for the calibrated flat Band price
  $B_0$.
* The reverse comparison can price a general nonnegative original
  column. Its comparison word is charged at the actual magnetic
  radius. [FullCost](FullCost.lean) requires
  $\mathrm{wordCost}\le M(n^4)^2$ with $M\ge0$. The four zero-mode
  factors give $n^{-8}$. Its upper price is
  $H_1=S.\mathrm{weight}\exp(3B_1^2/4)(1+Z_*M)$ with
  $Z_*=\mathrm{zeroCost}(p.D,B_1,\mathrm{projectionPrice}^4)$.
  Here $B_1$ is the magnetic terminal price. In the transfer to a
  single pair this comparison is used for exactly the original
  marked reading.

The exponent in both upper estimates is independent of the dimension
of the determinant. In [Shear](Shear.lean) the graph displacement is
orthogonal to the original projected column. Its squared norm costs
$1+b^2$. [Volume](Volume.lean) uses the ordered determinant estimate
with at most $6n^4$ columns and $2b\le B/n^2$. Thus

$$
 |\det|\le (1+b^2)^{m/2}
 \le \exp(m b^2/2)\le \exp(3B^2/4).
$$

The formal proof uses the squared norm and exponential estimate directly.
A bound linear in $b$ inside each norm would lose an extensive factor.
[Roof](Roof.lean) incorporates the vacuum word series.

## 2. One log difference

For the relative route let $V=\tau U=A_*^{-1}U$ link by link.
[Translate](Translate.lean) proves that $\tau$ preserves product Haar
and maps $P$ into $F$. No equality of the two patches or their volumes
is used. There is no change of signs in the original seam.

For a common field-dependent `Motion`, let $R(U)$ be its real scalar
action. The gauge part uses the actual twisted density and the vacuum
subtraction of six faces per site,

$$
 g_\beta(U)=\log\operatorname{twistedGauge}(\beta,U)-6n^4\beta,\qquad
 \ell(U)=g_\beta(U)+w(U)-\Re R(U).
$$

Here $\beta\ge0$ is the terminal comparison parameter. The original
fine bare coupling is still the one in `Micro`. The collar estimate
$D_*n^{-2}\le1/960$ and [Wilson](Wilson.lean) give positivity and

$$
 6n^4\log(\mathrm{capPrice})-3\beta D_*^2\le g_\beta\le0
$$

on both patches. From [Oscillation](Oscillation.lean) and
[Reverse](Reverse.lean) the cost of comparing the logarithms is

$$
 Q=C+3\beta D_*^2-6n^4\log(\mathrm{capPrice})+
        B_s(\mathrm{markPrice}(p.s)^2+16).
$$

If $w(V)\le w(U)+C$, then $\ell(V)\le\ell(U)+Q$. The opposite
one-sided hypothesis gives the reverse inequality with the roles
interchanged. A common additive constant cancels. The rest function
must obey the stipulated inequality on the comparison set. A shift
of the physical normalization in only one column would change the
problem.

In the forward direction the sample is
$y=e^{\ell(U)}\mathrm{Mark.amount}(i)$,
$z=e^{\ell(V)}\mathrm{Plain.amount}(j)$. In the reverse direction
use the empty reading at $V$ and the priced word at $U$.
[Ratio](Ratio.lean) and [Reverse](Reverse.lean) give, respectively,

$$
 c z\le y,\qquad
 c_+=\frac A{e^Q H},\qquad c_-=\frac{L_0}{e^Q H_1}.
$$

Each inequality uses its own $c$. They allow different word
truncations. There is no assumed bound on the absolute pressure
of either geometry in this argument.

## 3. What is being compared

Write $f,v$ for the original nonnegative *terminal densities* in the
direction under test. In the forward direction $f$ is the held
pair, $v$ is the held vacuum pulled back by $\tau$. In reverse,
$f$ is the pulled vacuum and $v$ is the held marked column. They
are formed at the **same** `Micro` and through the same chain in each
test. Their integrals are exactly the compensated microscopic ones.
The content of [Coupling](Coupling.lean) is easiest to audit in
integrated form. For every $\epsilon>0$ the test supplies

1. a measurable $G\subseteq P$ with $\mu G\ge r\mu P$,
2. an integrable real $h$ on $G$ such that almost everywhere there
   are genuine readings as above with
   $y-f+c(v-z)\le h$,
3. $\int_G h\le\theta\int_G v+\epsilon$, where $\theta<c$.

The sample indices can vary with the point and the accuracy. We
integrate only the measurable majorant and the actual columns.
Replacing the signed excess by its positive part would strengthen
the condition. The finite example in [test_terminal.py](test_terminal.py)
shows strict loss from doing so.

The conclusion follows by integrating $cv-f\le h$. If almost
everywhere on $P$ the density $v$ is at least $\lambda\int v$
with $\lambda>0$, then

$$
 (c-\theta)\,r\,\mu(P)\lambda\int v\le\int f.
$$

Indeed restrict to $G$, use nonnegativity of $f$ off $G$, then let
$\epsilon$ decrease to zero. This proof works when the subsets vary.
It also shows exactly how strong the input is. A price for the
samples alone cannot control the actual signed excess.

[Kernel](Kernel.lean) and [Pullback](Pullback.lean) derive the floor
from the final normalized bond by Fubini. In the forward direction
the bond must have this lower bound on $F$, in reverse on $P$.
[Tilt](Tilt.lean), [Positive](Positive.lean) and
[Smoothing](Smoothing.lean) give a concrete admissible final bond.
Given a measurable coarse map $T$, normalize

$$
 \exp\left(-\alpha\sum_e\|V_e-T(U)_e\|^2\right)
$$

against terminal Haar, using the fundamental matrices. There are
$4n^4$ links and each chord is at most $2$, so
$\lambda=e^{-16\alpha n^4}$ works for $\alpha\ge0$. This proves
minorization for this choice. The two error estimates still need to
be paid for *the chosen chain*. Replacing the last bond of an
existing comparison need not preserve its errors.

## 4. Prices, limits and stronger uncut information

For the fixed pair with original vacuum $V_L>0$, the two tests give

$$
 L_+=(c_+-\theta)\rho\mu(P)\lambda
 \le\frac{\int\mathrm{pair}}{V_L},\qquad
 \frac{\int\mathrm{pair}}{V_L}\le
 U_-=\frac1{(c_--\eta)\sigma\mu(P)\lambda}.
$$

The first is [Matched](Matched.lean), the second is
[Control](Control.lean) with [Return](Return.lean). Every factor
is positive by the stated strict inequalities. The common
compensation cancels *after* integrating. `SamePair` ties the
two tests to the same dressed field family, width, rest, chain
and final bond. More generally `Receipts` allows different successful
subsets of the same selection for the two inequalities. Its local
translation requirement applies on the reverse subset. The upper
bound there suffices to prove convergence on the full selection
by [the separated argument](separated.md). A frequent forward
success then passes to the limit. See [Valuation](Valuation.lean).

There is also a stronger test `TestAt` in [Local](Local.lean) with
the reverse comparison on the full, uncut four-slot column. It
includes every contact and both mass factors by [Total](Total.lean).
The finite cap excludes the vacuum-zero branch of the original
sector compactification by [Often](Often.lean).
Let $\nu$ be the resulting normalized uncut pair probability. For
the two fixed probes $h=f_K\otimes g_K$,
$\int h\,d\nu\ge L_+/U_-$. It follows that positive mass is off
contact. More quantitatively, write $C,S$ for the first-coordinate
cosine and sine of frequency one. [Harmonic](Harmonic.lean) and
[Gates](Gates.lean) prove

$$
 h(x,y)+h(y,x)\le
   4K^2\{(C(x)-C(y))^2+(S(x)-S(y))^2\}.
$$

The profiles are bounded by one. If either order is nonzero the
cosines at frequency $K$ differ by more than $1/2$, and the other
order vanishes. The sine multiple-angle inequality then removes
the winding. By exchange symmetry one of the two modes, fixed once,
has limiting mean squared difference at least
$L_+/(4K^2 U_-)$. The original normalized variance of this mode is
eventually at least $L_+/(32K^2 U_-)$ by
[Fluctuation](Fluctuation.lean). This stronger conclusion uses the
uncut upper bound. It is separate from the contact-free argument.

## 5. Absolute version

[Action](Action.lean) and [Lower](Lower.lean) also record the
absolute log estimate with
$\mathrm{bulk}=(1+S.x)n^4$,
$\beta\le B\,\mathrm{bulk}$ and $w\ge-B\,\mathrm{bulk}$.
It uses $S.C\ge6|\log\mathrm{capPrice}|+(3B+B_s)D_*^2+B$.
The resulting positive marked and flat estimates may be used on
fractions of their own patches with separate signed integrated
losses. [Conclusion](Conclusion.lean) gives a finite ratio with
the explicit denominator ceiling
$e^{-L.u}\exp(L.\beta)^{6L.\mathrm{side}^4}$, and a uniform lower
bound $(\rho-\theta)\,\mathrm{quotientBound}(S)$ if the compensated
vacuum is bounded by $S.\mathrm{upper}$. [Upper](Upper.lean)
allows an integrated tag bound for the latter step.
The explicit elementary ceiling can grow with the fine cutoff.

These statements retain the normalization of
[MarkedHistory](../overlap_adjoint_20261205/MagneticSource/MarkedHistory.lean),
[TwistDensity](../overlap_adjoint_20261205/MagneticSource/TwistDensity.lean)
and [HeldUpper](../overlap_adjoint_20261205/MagneticTest/HeldUpper.lean).
They give sufficient, conditional tests on the original columns.
No claimed supplier can pass by specifying a terminal sample and
omitting its comparison with the fine integrals.
