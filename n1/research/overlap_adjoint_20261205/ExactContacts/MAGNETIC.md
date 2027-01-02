# Coupling dependence of the magnetic pair

## Original integrals

At a fixed period and cutoff use the auxiliary side $n$ in lattice units. Retain the physical spacing $a$, the scalar $Z$ from A, the nonnegative separated profiles $f,g$ and the bare coupling $\beta=4/g^2$ of the trajectory. The profiles do not vanish identically. As in [the two-temperature estimate](THERMAL.md), $D$ is the deficit $6n^4-\mathrm{action}$.

For the numerator the undivided source is the occupied Gaussian of the magnetic overlap against the ordered product of the two [weighted insertions](MarkSmear.lean). [marked_undivided](MarkedLaw.lean) identifies the weight with the magnetic gauge density times that source, for every real coupling. For complex argument the gauge density uses the original plaquette product [complexGauge](ComplexWeight.lean). The quotient in [magneticPair](ShiftedSource.lean) takes the form

$$
(Za)^2
\frac{\displaystyle\int \mathrm{complexGauge}(\mathrm{P},\beta+z,U)
             \,\mathrm{source}(f,g,U)\,dU}
     {\displaystyle\mathrm{partition}(\mathrm{P},n,\beta+z)} .
$$

The integration is over the product Haar measure on the original links. The scalar and the spacing are held fixed. [original_source](SourceCoupling.lean) identifies the value at $z=0$ with the physical pair. No ratio of the two integrands occurs. The laws need not be mutually absolutely continuous.

## The real interval

For each of the two integrals write $W(\beta)$ for the nonnegative weight, $Z(\beta)$ for its integral and $m(\beta)$ for the expectation of $D$, as in [TiltLaw](TiltLaw.lean). The scalar $Z$ without argument in $(Za)^2$ is unchanged. [common_cost](CommonCost.lean) gives one $C>1$ before the programme, profiles and period are chosen. For every period whose side covers twice the auxiliary box, eventually in the cutoff both integrals are positive and

$$
\int e^{\beta D/2} W(\beta)\,dU\le C^{n^4}Z(\beta).
$$

The threshold can depend on the profiles and period. These strict inequalities on the integrals eliminate the auxiliary vacuum case in [marked](MarkedWarm.lean).

For $0\le h\le\beta/2$, the tangent at $\beta-h$ and the same bound at the endpoint give

$$
\begin{aligned}
0 &\le \log\frac{e^{6hn^4} Z(\beta-h)}{Z(\beta)} \le h\,m(\beta-h),\\
\log\frac{e^{6hn^4} Z(\beta-h)}{Z(\beta)}
   +(\beta/2-h)m(\beta-h) &\le n^4\log C .
\end{aligned}
$$

Multiply the first upper bound by $\beta/2-h$ and the second by $h$. For a positive increment use $m(\beta)\le 2n^4\log C/\beta$. [warm_secant](WarmTangent.lean) gives, for $\beta>0$ and $t\ge-\beta/2$,

$$
-2n^4\log C\max(t,0)\le
\beta\log\frac{e^{-6tn^4}Z(\beta+t)}{Z(\beta)}
\le 2n^4\log C\max(-t,0).
$$

Both corrections lie in the same interval. Subtracting cancels the extensive terms. For $|t|n^4\le K\beta$ with fixed $K\ge0$, the change of the logarithm of the positive pair is at most $2K\log C$ in absolute value, eventually at each such period. [bounded_shift](BoundedShift.lean) includes the case of a zero profile by direct evaluation.

## A disk at the prescribed coupling

For a complex increment $z$, [the exponential series](WilsonTail.lean) yields

$$
|e^{-zD}-1|\le e^{|z|D}-1.
$$

Integrate and use the negative real increment $-|z|$. For $|z|\le\beta/2$,

$$
\left|\frac{\int e^{-zD}W(\beta)\,dU}{Z(\beta)}-1\right|
 \le \exp\left(\frac{2n^4 |z|\log C}{\beta}\right)-1.
$$

Fix $0<\varepsilon\le1/2$. On the closed disk

$$
|z|n^4\le \beta\min\left(\frac12,\frac{\log(1+\varepsilon)}{2\log C}\right)
$$

the right hand side is at most $\varepsilon$. Both normalized integrals have modulus at least $1-\varepsilon$. Their quotient differs from one by at most $2\varepsilon/(1-\varepsilon)\le4\varepsilon$. [pair_quotient](MagneticRatio.lean) cancels the common nonzero exponential, and [magnetic_disk](MagneticDisk.lean) gives nonvanishing of the two original complex integrals and the same relative bound for the physical pair. There is no exceptional set of couplings here. When $|z|n^4/\beta$ tends to zero at fixed period, [unchanged_limit](RelativeLimit.lean) gives equivalence of convergence to each finite complex limit.

[The real test](ShiftTests.lean) for every fixed $K$ and [the complex test](ComplexTests.lean) for $\varepsilon=1/8$ preserve all three [physical conditions](SimultaneousTests.lean), using the real part after displacement. Detection retains one increasing period sequence with arbitrarily late common cutoffs for each finite prefix. The prescribed lower bound and the separated upper estimates retain eventual period followed by eventual cutoff. None of these equivalences supplies a positive uniform margin.

## Almost every shifted centre

For each fixed pair and any prescribed cofinal cutoff sequence, [pair_disk](PairDisk.lean) applies the [centred estimates](THERMAL.md) to both laws at $\beta+x$ for almost every $x$ in a fixed bounded interval starting at zero. One full-measure set works for all eligible periods. For nonnegative $u_j\le1/4$ eventually and square summable over the cutoff index $j$, the complex radius is $u_j\sqrt{\beta}/(2n^2)$. Here the two expectations used for centring are different. The almost-everywhere result alone gives no estimate at the specific centre $x=0$.
