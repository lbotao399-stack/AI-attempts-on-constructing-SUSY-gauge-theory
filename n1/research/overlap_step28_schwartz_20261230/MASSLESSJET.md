# All-order control of the massless logarithm

[Common nonvanishing disk](MASSPOSITIVE.md) · [Joint signed theorem](FULLRATE.md) · [Changing periods](GROWING.md) · [Verification](VERIFY.md)

Let $L=\sqrt{\sum_{a,i,x} A_{aix}^2}$, $V(t)=\mathrm{Tree.lift}(A,t)$,
and $P$ be the oriented real massless factor at a fixed cut. There is
a common $r>0$ for every period, cut and real angular field.
On $L|t|<r$ the log increment $J(t)=\log P(V(t))-\log P(1)$
is the restriction of a holomorphic function bounded by 1.
[`Massless.uniform`](ChargeLimit/DiskJetPhysical.lean) constructs
this disk by applying the principal logarithm to the normalized
**determinant** and dividing by two.

With $b_j$ the successive divided differences at zero, one has

$$
 |b_j|\le (2L/r)^j,\qquad
 \left|J(t)-\sum_{j<n} b_j t^j\right|\le (2L|t|/r)^n .
$$

The [Taylor estimates](ChargeLimit/DiskJetTaylor.lean) iterate
Schwarz's lemma on the same disk. The proof treats $L=0$ by
Liouville's theorem. On $L|t|<r/2$ the series is absolutely
convergent [with sum exactly the physical increment](ChargeLimit/DiskJetUniform.lean).
All coefficients here concern a one-parameter curve in the
ordered chart.

## Matching the Hessian

The [fixed-period secant](ChargeLimit/VacuumSecant.lean) and
[global color stationarity](ChargeLimit/VacuumRotation.lean)
identify the first three coefficients by
[uniqueness of the limit on the real axis](ChargeLimit/DiskJetMatch.lean).
[`Massless.leading`](ChargeLimit/DiskJetSecond.lean) gives
$b_0=b_1=0$ and $b_2=J''(0)/2$, with the same derivative used in
`Thermal.Vacuum.curvature`. The proof uses the article's existence
of a smooth cutoff to invoke the stationarity lemma. No choice of
cutoff occurs in the conclusion.

In particular, $|J''(0)/2|\le (2/r)^2L^2$. For $t\ne0$ and $L|t|<r$,

$$
 \left|J(t)/t^2-J''(0)/2\right|\le (2/r)^3 |t| L^3 .
$$

[`Massless.rate`](ChargeLimit/DiskJetSecant.lean) and
[`Massless.varying`](ChargeLimit/DiskJetVarying.lean) consequently
allow simultaneous changes in $N$ and $A$ when $L$ stays bounded
and $t\to0$. The curvature on the right can still depend on the
period and on the direction.
