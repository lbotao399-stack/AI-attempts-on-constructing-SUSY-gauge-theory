# Calibration with three fixed readings and one further test

[Construction](CONSTRUCTION.md) · [One-field proof](ONEFIELD.md) · [Current anomaly](ANOMALY.md) · [Normalization](CALIBRATION.md) · [Verification](VERIFY.md)

All declarations below belong to `ChargeLimit.Stability`.
The full signed construction and the quantitative estimate are
separate results. An error bound conditional on a true sector
cannot certify that such a sector exists.

## Two formulations of the construction

[`criterion`](ChargeLimit/AnchorTarget.lean) is an equivalence with
`Paper.SuperYangMills`. Use the signed all-order limit against
canonical Euclidean transforms, local moments, ergodicity and the
running two-point condition as in [the six-entry version](ONEFIELD.md).
On almost every component choose three fixed entries with the four
nonzero signals specified below. For **each** further entry $c$ of
the same countable list and **each** tolerance $\eta>0$, require
one triple in $\mathbb Q(i)^3$ that makes the absolute values of all
four readings less than $\eta$. The three fixed entries may depend
on the component. The trial may also depend on $c$ and $\eta$.
The test requires no a priori bound on a trial and allows a zero
response coordinate.

[`measured_criterion`](ChargeLimit/AnchorMeasured.lean) is for
one common triple across the law. Given `Before g`, $\int g\ne0$
and `SeparatedSD L.table g`, it is equivalent to the existence
of some `WardLimit B L z y w`. [`Measured.construct`](ChargeLimit/AnchorMeasured.lean)
then gives the article target. The inputs to `Measured` are

* [`Sampled`](RECONSTRUCTION.md), local moment identities and
  [vacuum compression bounds](ChargeLimit/VacuumBounds.lean) on
  the decoded all-order list,
* a fixed choice of the three entries, with a positive lower margin
  on the four signals at arbitrarily late stages,
* for each $c,\eta$ as above, at arbitrarily late stages a rational
  trial passing all four entries at that stage.

Here a stage consists of a resolution and a regulator index. The
quantifier is "at arbitrarily high resolutions, at arbitrarily large
indices for that resolution", the dual of the nested eventual
filter. It is insufficient to follow a single unspecified diagonal.
The cofinal sets can differ between the margin, entries and
tolerances. The rational trial is chosen **inside** the stage
quantifier. Each number uses a finite sum of signed lattice readings
on an open patch at each relevant order via
[`Screen.panel`](ChargeLimit/ScreenPanel.lean). The three fixed
entries and the four signals use orders 2, 3, 4 only. The further
test may also use order 6. The two formulations derive the full
forward spectrum.

## Selection and the four signals

Choose a compact divergence test in the countable library and an
upper bilinear test with its spin and radius. This pair is
[`Port`](ChargeLimit/AnchorPort.lean). Denote the three functions of
$x=(z,y,w)$ by $D(x),A(x),E(x)$. On a local list, their GNS
representatives are the following, with $d_S,d_T$ the two vacuum
divergences, $a_S,a_T$ the two left actions on the upper bilinear,
$b$ its unit response and $r_S,r_T$ the two right actions.

$$
\begin{aligned}
 D(x)&=\|z d_S+y d_T\|^2,\\
 A(x)&=\|z a_S+y a_T-w b\|^2,\\
 E(x)&=\|z a_S+y a_T\|^2+
       \|\bar z r_S+\bar y r_T\|^2-H.
\end{aligned}
$$

$H$ is the diagonal Pauli derivative of the same upper bilinear.
See [`divergence`, `variation` and `diagonal`](ChargeLimit/AnchorRows.lean)
for the exact sign and order conventions. These are original
entries of the Ward list. At a finite cutoff the numbers are
evaluated by the word formulas. They may be indefinite.

Let $e_y=(0,1,0)$, $e_w=(0,0,1)$ and set

$$
    s=-\frac{\langle d_T,d_S\rangle}{\langle d_T,d_T\rangle},
    \qquad v=(1,s,0).
$$

The [four signals](ChargeLimit/AnchorSignal.lean) required to be
nonzero are $D(e_y)$, $A(e_w)$, $E(0)$ and $E(v)-E(0)$.
The slope uses the actual two-letter Gram reading. The first signal
makes its denominator nonzero. [`Port.guard_iff`](ChargeLimit/AnchorMargin.lean)
proves that these four nonvanishings at the limit are equivalent
to a single strictly positive lower margin on their moduli at
arbitrarily late stages. The proof establishes continuity of the
quotient only after verifying the denominator.

Why can these tests always be selected in a successful construction?
The [pure second current cannot be conserved](ANOMALY.md) in an
interacting charged sector. The countable two-point test therefore
detects a nonzero $d_T$. The mixed law and a connected bilinear
witness give a nonzero $b$ in the countable family.
[`visible_sector`](ChargeLimit/AnchorWitness.lean) makes these choices.
For a common triple they can be made directly on the aggregate by
[`visible_mean`](ChargeLimit/AnchorAverage.lean). A zero mean square
would vanish almost everywhere and the library is countable. At
a true solution $u$, the leading coefficient is nonzero, the
response is nonzero, and $H$ is a positive squared norm sum.
The other two signals follow by scaling on the current line.

## Why four simultaneous entries suffice

The proof of [`Port.solution`](ChargeLimit/AnchorTrials.lean) does
not assume the existence of a true fit. Each fixed reading $F$ obeys

$$
    F(r x)-F(0)=r^2(F(x)-F(0))\qquad(r\in\mathbb R)
$$

even for the approximating panels. This is
[`Port.dilation`](ChargeLimit/AnchorGrowth.lean). A unit direction
along an escaping fit would solve the three homogeneous equations
at the limiting list. The divergence then gives $y=sz$.
The last signal forces $z=0$, hence $y=0$. The response signal
forces $w=0$, contradicting the unit norm.
[`Port.compact`](ChargeLimit/AnchorCompact.lean) implements this
argument for a general filter using a convergent refinement.
For each extra entry one obtains an exact solution of its four
equations at the limit.

The zeros of the first three entries form a single phase orbit
whenever nonempty. This follows from the estimate in the next
section even when the response of a potential fit is zero. The
[zero set of every further entry](ChargeLimit/AnchorCircle.lean)
is invariant under common phase. Thus the separate four-entry fits
yield one exact zero of the entire list. The
[one-field theorem](ONEFIELD.md) gives the spectrum and allows
the response to be proved nonzero under the remaining construction
hypotheses. The reasoning never assumes that a chosen batch
certifies the untested entries on its own.

## Explicit conditioning

Suppose $u$ is a zero of the three readings and all four signals
are nonzero on a local list. Put

$$
 d=\sqrt{|D(e_y)|},\quad b_0=\sqrt{|A(e_w)|},\quad
 a=\sqrt{|A(e_y)|},\quad k=\sqrt{|E(e_y)-E(0)|},\quad
 h=\sqrt{|E(0)|}.
$$

The following numbers need only the scalar readings.

$$
 Z=\frac{h}{\sqrt{|E(v)-E(0)|}},\qquad
 W=\frac{Z\sqrt{|A(v)|}}{b_0},\qquad
 U=\max(Z,Z|s|,W).
$$

They are respectively $|u_0|,|u_2|,\|u\|_\infty$ by
[`AnchorSize`](ChargeLimit/AnchorSize.lean). The condition number
from [`Port.numerical`](ChargeLimit/AnchorCondition.lean) is

$$
 C=\frac1d+\frac{a/d+1}{b_0}+\frac{k/d+1}{h}\,U .
$$

If $\max(|D(x)|,|A(x)|,|E(x)|)\leq\eta$ then for some $|t|=1$,

$$
                       \|x-tu\|_\infty\leq C\sqrt{\eta}.
$$

To see this, project $x$ onto the line through $u$ with multiplier
$\lambda=x_0/u_0$. The divergence controls the error in the second
coordinate by $\sqrt\eta/d$. Substitution into the variation
controls the third by $(a/d+1)\sqrt\eta/b_0$. In the Hilbert
direct sum of the two actions the norm scales by $|\lambda|$,
including the conjugate right action. The reverse triangle
inequality controls $||\lambda|-1|$ by $(k/d+1)\sqrt\eta/h$.
The [radial argument](ChargeLimit/AnchorRadial.lean) includes
$\lambda=0$. The [combined estimate](ChargeLimit/AnchorBound.lean)
has no small-trial or local-neighborhood restriction.

## Perturbed measurements

For each of the three readings, compare the true list and a trial
list at the ten Gaussian rational substitutions

$$
 0,\quad e_i,\quad e_i+e_j,\quad e_i+\mathrm i e_j
                 \qquad(0\leq i<j<3\ \text{for pairs}).
$$

The ten points include all three coordinate vectors.
If all 30 complex discrepancies have modulus at most $\delta^2$,
[`grid_estimate`](ChargeLimit/AnchorGridBound.lean) bounds each
discrepancy at arbitrary $x$ by
$\delta^2(1+36\|x\|_\infty^2)$. The [polarization](ChargeLimit/AnchorGrid.lean)
uses both orders of each off-diagonal coefficient, so the second
list need not be Hermitian. [`Port.compare`](ChargeLimit/AnchorMeasured.lean)
allows comparison to the limit via the same upper bounds at
arbitrarily late comparison stages.

If all three trial readings at $x$ have modulus at most
$\varepsilon^2$, $12 C\delta\leq 1$, and $\delta,\varepsilon\geq0$,
[`Port.perturb`](ChargeLimit/AnchorPerturb.lean) bounds the distance
to the true phase orbit by

$$
      R=2C\{\varepsilon+\delta(1+6U)\}.
$$

For $R<W$, the trial response is nonzero. Writing
$N(x)=\overline{x_2}x/|x_2|$, [`Port.certified`](ChargeLimit/AnchorCondition.lean)
gives $\|N(x)-N(u)\|_\infty\leq (1+2U/W)R$.
[`stable_measurements`](ChargeLimit/AnchorSigned.lean) proves
eventual nonvanishing and convergence of every such fitting rule
with vanishing residuals, for the original nested limit on any
choice of patches. The constants depend on the sector or the
aggregate. There is no uniform lower bound over all possible laws,
no cutoff rate in this result, and no finite stopping test for
the full construction.
