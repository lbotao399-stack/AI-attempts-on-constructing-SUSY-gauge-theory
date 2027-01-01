# The actual finite-temperature coefficient at arbitrarily small probes

[Coefficient convergence](MATCHING.md) · [Finite-coupling bound](FULLRATE.md) · [Fixed-period exchange](EXCHANGE.md) · [Uniform minimizing section](CUBIC.md) · [Verification](VERIFY.md)

Fix an article cutoff $c$. At coarse period $N$ put $m=45N^4$,
$L=\sqrt{\mathrm{mass}(A)}$, $V(t)=\mathrm{Tree.lift}(A,t)$. Let
$R_\beta$ be the integrated Wilson cost in units $4/\beta$ and
$S_*$ the global constrained minimum. Define

$$
 F_\beta(A,t)=\frac{\beta}{4t^2}\big(R_\beta(V(t))-S_*(V(t))\big),
 \qquad
 D_\beta(A)=\frac{\beta}{4}\left(
   C_\beta(A)-\frac{\mathrm{Tree.effective}(A)}4\right),
$$

where $C_\beta(A)$ is the coefficient of $t^2$ in the true
integrated rate. These are `Fluctuation.rateShift` and
`Fluctuation.shift`.

[`Laplace.Probe.coefficient`](ChargeLimit/ProbeCoefficient.lean)
gives $a,r,K>0$ and a threshold for $\beta$, depending only on $c$.
Above that threshold, for every period with $m\le a\beta$,
$t\ne0$ and $mL|t|<r$,

$$
 |F_\beta(A,t)-D_\beta(A)|\le K(mL)^3 |t| .
$$

Both signs of $t$ are allowed. There is no lower bound on $|t|$.
[`uniform`](ChargeLimit/ProbeUniform.lean) gives the two-probe
version with $|t|+|u|$. The factor $m^3$ is explicit. This
estimate alone does not give the large-$\beta$ value of $D_\beta$.

## Why the power of $\beta$ disappears from the derivative bound

Translate the free group coordinates by the true minimizing links.
Write $X$ for the fine background angles, $Y$ for the remaining
independent group links and $\sigma(Y)=\sum_e\|Y_e-I\|^2$. For the
translation of each fine link use the polynomial

$$
 T(M)=I+\frac{M-M^*}{2}-\frac{M^*M}{2}.
$$

1. [`restore_group` and `restore_tangent`](ChargeLimit/ProbeLift.lean)
   give $T(Y-I)=Y$ everywhere on the group. Its linear part in that
   direction is an actual traceless antihermitian velocity. Subtract
   the constant and linear parts of each translated plaquette energy
   in these displacements. At a centred field the linear terms
   [sum to zero](ChargeLimit/ProbeStation.lean) by minimality along
   [genuine free-link curves](ChargeLimit/ProbeArcs.lean). Thus the
   resulting phase is the exact action increment at every background
   at which it will be integrated.
2. Horizontal differentiation [preserves both zeros](ChargeLimit/ProbeFlat.lean)
   of the residual on the transverse axis. Two mean value bounds on a
   fixed compact set give [quadratic decay](ChargeLimit/ProbeQuadratic.lean)
   in the transverse coordinate. The [six-face count](ChargeLimit/ProbeStamp.lean)
   then bounds each of the first three background derivatives of the
   [summed phase](ChargeLimit/ProbeEnergy.lean) by $C\sigma(Y)$ in
   the operator norm induced by the sup norm.
3. At the origin $\sigma(Y)\le128\,\mathrm{phase}(Y,0)$.
   On $\beta\sigma\le C_0 m$, the full cutoff product and the
   exponential on a ball of radius $1/(C_1m)$ are controlled by
   their actual vacuum values. On the complement use the
   [crude product bound](ChargeLimit/ProbeProduct.lean) and
   [Gaussian suppression](ChargeLimit/ProbeDamping.lean). This
   permits the cutoff to vanish. The [Gaussian integral](ChargeLimit/ProbeMajor.lean)
   assigned to that region is bounded by the vacuum partition via
   the one-link Gaussian-to-ball estimate and the [physical lower
   bound](ChargeLimit/ProbeVacuum.lean).
4. [`Constants.tame`](ChargeLimit/ProbeTame.lean) bounds derivative
   $k=0,1,2,3$ of the auxiliary integrand by
   $B(Y)(C_1m)^k$, where
   $\int B\,d\mu\le12e^2\,Z_\beta(1)$ in the normalization of
   `Laplace.partition`. All constants are chosen before $N,\beta,A$.

## Returning to the integral

The [minimizing branch](ChargeLimit/ProbeBranch.lean) has sup norm
$O(|t|L)$ and differs from its linear tangent by $O(t^2L^2)$.
[Four exact conjugations](ChargeLimit/ProbeSpin.lean) act by signs
on that chart, sum to zero on the angle space, and
[preserve the actual integral](ChargeLimit/ProbeIntegral.lean).
Their average therefore cancels the entire linear term pointwise.
Compare two quadratic secants before integration, so the common
second-order term cancels too. Only undifferentiated, measurable
physical quantities are integrated. The [logarithm estimate](ChargeLimit/ProbeLogCompare.lean)
is applied after division by the vacuum mass. Finally let the second
probe go to zero using the [fixed-coupling theorem](ChargeLimit/JetGaugeLimit.lean).
The proof requires no exchange of a differentiated integrand with a
varying-dimensional measure.
