# Volume bounds for the interacting overlap measures

The side is $n$, the site count is $V=n^4$, and the number of ordered slots is $12V$. Use the original product Haar measure, smooth collar and Berezin orientation in both boundary conditions. Write $Z_{\rm A}(0)$ for the four-antiperiodic denominator and $Z_{\rm P}(0)$ for the magnetic vacuum. For $0\le\beta\le n^2$ put $R=\sqrt{\beta+1}$.

## The comparisons

[GaugeCost](GaugeCost.lean), [MagneticVacuum](MagneticVacuum.lean) and [PairRatio](PairRatio.lean) prove the following inequalities with positive constants independent of the coupling and side.

* For every allowed geometry,
  $$\max\left\{\int\mathrm{gaugeDensity}\,dU,\int\mathrm{Magnetic.gaugeDensity}\,dU\right\}\le C^{V}|Z_{\rm A}(0)|.$$
  The A comparison also holds for each fixed $K\ge1$ under $R\le K^n$, with $C$ depending on $K$.
* For all sufficiently large allowed sides, the same left side is at most $C^V\operatorname{Re} Z_{\rm P}(0)$.
* For each fixed nonzero nonnegative separated pair the same left side is at most $C^V$ times the unscaled undivided integral [total](Density.lean). The constant can be chosen **before** the programme, auxiliary data and tests. The cutoff threshold can depend on them. At each late cutoff the estimate holds simultaneously for every period covering twice the test box and satisfying the coupling bound. The physical numerator still carries $(Za)^2$.

## The antiperiodic reference

At the identity configuration twice the flat difference in a single direction is an invertible integer matrix. Invertibility uses the antiperiodic seam and the even side. [IntegerShift](IntegerShift.lean) and [KineticAnchor](KineticAnchor.lean) give

$$
1\le |\det(2\,\mathrm{diff}_0)|,\qquad
2^{-12V}\le|\det\mathrm{diff}_0|\le|\det\mathrm{kinetic}|.
$$

The second comparison uses the positive Gram contributions of the other three directions. The inverse of the binomial matrix is a contraction. With $D$ the actual overlap at the identity, [FlatAnchor](FlatAnchor.lean) uses the flat skew identity and normality to obtain

$$
2^{-12V}\le 16^{12V}|\det(D-D^\dagger)|
\le 32^{12V}|\det D|,\qquad
|\det D|\ge 64^{-12V}.
$$

## Passing to an integral

For a direction $u$ on one link, the real displacement multiplying the reference on the left is

$$
\frac{(1-t)1+tu}{\sqrt{1-t(1-t)\|1-u\|^2}},\qquad 1/4\le t\le1 .
$$

[LinkChord](LinkChord.lean) proves the determinant and norm identities. [ChordColour](ChordColour.lean) continues the adjoint matrix by rational functions. Backward transport uses the transpose. [FramePath](FramePath.lean) identifies the real Hamiltonians, including the seam factors. For a fixed sufficiently small direction radius and $|z|<2$, [SlackDisc](SlackDisc.lean) and [SeriesMeasure](SeriesMeasure.lean) give

$$
\|H(z)\|\le14,\qquad \|\mathrm{slack}(H(z))\|\le2047/2048,\qquad \|D(z)\|\le897 .
$$

For any subset of rows, replace those rows of $D$ by rows of $1-D$. [SwitchAnalytic](SwitchAnalytic.lean) writes the result as
$\tfrac12 1+\mathrm{rowSigns}\,(D-\tfrac12 1)$.
Its determinant is holomorphic and bounded by $898^{12V}$. This includes the empty subset.

Average the determinant over the direction patch. The value at zero is independent of the direction. [IntegralDisk](IntegralDisk.lean) justifies holomorphy after integration. To see the transfer, divide the integral by the positive patch volume and call the result $F$. Suppose $|F(0)|\ge a^V$, $|F(z)|\le B^V$. Choose an integer $k$ with $B2^{-k}<a$. On $1\le|w|\le6$ use

$$
z=\frac{10-3(w+w^{-1})}{16},\qquad F(z)(3/w)^{kV}.
$$

At $w=3$ the modulus is at least $a^V$. On $|w|=6$ it is smaller. On $|w|=1$ the parameter belongs to $[1/4,1]$. The maximum principle gives one common real $t$ with $|F(t)|\ge(a/3^k)^V$.
See [Annulus](Annulus.lean) and [Transfer](Transfer.lean).

In the fundamental operator chord, [ChordPrice](ChordPrice.lean) bounds the inverse Lipschitz constant by $8$ and the forward constant by $3$. The preimage of a radius-$\delta$ ball inside the patch fits in a radius-$16\delta$ ball if nonempty. A small-ball average in the two orders of integration gives [ChordHaar](ChordHaar.lean), with loss at most $(128^3\cdot5832)^{4V}$. This step requires only a continuous nonnegative physical density.

Let $r=\rho/R$ with $\rho>0$ fixed and sufficiently small. The one-link Haar fraction satisfies $r^3/46656\le\mathrm{linkFraction}(r)\le(8r)^3$ for $0<r\le1$. There are $4V$ links. The invariant integral on a patch of radius $4r$ is at most $\mathrm{linkFraction}(4r)^{V-1}$ times the full integral. [APTree](APTree.lean) uses a Haar-preserving change of links and [APSymmetry](APSymmetry.lean) to keep the antiperiodic spin factors unchanged. [TreeTransfer](TreeTransfer.lean) leaves precisely

$$3(4V-(V-1))=9V+3$$

powers of the radius. The lower gauge weight on every real slice is at least $e^{6\beta V}$ times a positive constant to the power $V$. For P the curvature of the reference adds a term bounded by $\mathrm{chartPrice}/n^2$ to the chord estimate. See [APRadius](APRadius.lean) and [ChartPrice](ChartPrice.lean).

On gauge support, the norm of each relevant determinant is bounded by one. Its square-root magnitude therefore dominates its norm. [APWeight](APWeight.lean) proves the exact integrated sign on A. On P, [MagneticVacuum](MagneticVacuum.lean) uses the flat magnetic anchor. [ReferenceColumn](ReferenceColumn.lean) uses the four-mode estimate at the curved reference. The largest nonnegative weighted term pays for the reference sum up to the square of the number of marks, bounded by $36^V$. The proof transports its one determinant while applying gauge invariance to the **entire** column. See [ColumnFloor](ColumnFloor.lean). All three lower bounds have the form

$$e^{6\beta V}c^V R^{-(9V+3)}.$$

## The pure gauge upper bound

For one Haar link, [FaceIntegral](FaceIntegral.lean) estimates the integral $I(R)$ of $\exp(-R^2\|1-u\|^2/2)$. Splitting at $4/R$ gives

$$
I(R)\le (32/R)^3+I(R/2)/16,\qquad I(R)\le 65536 R^{-3}.
$$

Retain the three time plaquettes per site away from the final time slice. Integrate the far spatial link at the latest remaining time first. [TimeLinks](TimeLinks.lean) proves that the other retained factors are unchanged. [TimeAverage](TimeAverage.lean) gives the exact integral $I(R)^{3(n-1)n^3}$. [MagneticStrip](MagneticStrip.lean) checks the central sign on P and uses the Haar-preserving seam map. Both pure gauge masses are bounded by

$$
(e^\beta e^2)^{6V}(65536 R^{-3})^{3(n-1)n^3}.
$$

The difference in radius exponents is $9n^3+3$. Under $R\le K^n$ it costs at most $K^{12V}$. This proves the comparisons.

## The positive-mass interval

[SlotSlope](SlotSlope.lean) expands the two centred marks into four signed slot words. The empty word costs at most $12eV$ per unit mass change and their combination costs at most $48eV$. [IntegratedSlope](IntegratedSlope.lean) retains the gauge density before integrating. For the prescribed normalized pair, [PhysicalSlope](PhysicalSlope.lean) gives a universal $D\ge1$ and

$$
|\mathrm{massivePair}(m)-\mathrm{pair}|
\le 2D^V m\,\operatorname{Re}\mathrm{pair},\qquad 0\le m\le1.
$$

[ExponentialMass](ExponentialMass.lean) gives relative error at most $2q^V$ on $0\le m\le(q/D)^V$ for each $0<q\le1$, including null tests by exact equality. [SimultaneousTests](SimultaneousTests.lean) preserves the selectable signal, the prescribed pair test and the upper test for all complex separated pairs for every mass choice in one such interval. The cutoff quantifier in the error estimate is uniform in the eligible periods. The three equivalences use the original selection and iterated limits.

The volume factor remains exponential. These estimates alone give neither a uniform positive continuum signal nor the fixed-power vacuum disk.
