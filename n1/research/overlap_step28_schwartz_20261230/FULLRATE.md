# Integrated signed response with a period-independent error bound

[Arbitrarily small probes](MATCHING.md) · [Gauge normalization](RATIO.md) · [Strict positivity](MASSPOSITIVE.md) · [All massless orders](MASSLESSJET.md) · [Transverse forms](TRANSVERSE.md) · [Verification](VERIFY.md)

Take an admissible smooth cutoff $c$. At coarse period $N$, set
$m=45N^4$, $w=\sqrt{(m+\log\beta)/\beta}$, $L=\sqrt{\mathrm{mass}(A)}$
and $V(t)=\mathrm{Tree.lift}(A,t)$. Write $S_*$ for the global
constrained Wilson minimum. The massless signed density is the
physical constrained integral times $P(V)$ at the prescribed cut,
and $R_\beta^f$ is $4/\beta$ times its log ratio of the trivial field
to the input field. Write $G^f_{N,c}$ for `Fluctuation.signedForm`.

There are positive constants $\delta,r,K,C$ and a threshold for
$\beta$, depending only on the cutoff. Above the threshold, if
$t\ne0$, $t^2L^2<\delta$ and $w\le r$, the Pfaffian and signed
density at $V(t)$ are strictly positive and

$$
 \left|\frac{\beta}{4t^2}
   \big(R_\beta^f(V(t))-S_*(V(t))\big)
    -\frac12 G^f_{N,c}(A,A)\right|
 \le K\frac{mw}{t^2}+C\,|t|L^3 .
$$

[`Saddle.full_rate`](ChargeLimit/SignedRates.lean) keeps the
nonlinear minimum in the subtraction. The first error comes from
the fine-link integral. The second is the sum of the gauge and
massless logarithmic remainders. No nonvanishing hypothesis on
the moving field is needed.

## Exact connections

* [`full_estimate`](ChargeLimit/SignedWindow.lean) uses the total
  squared chord neighborhood. Both the Wilson and signed remainders
  have size at most $Kmw$ and are exactly equal. The Pfaffian is
  constant within the constrained fiber.
* [`signed_cubic` and `signed_ray`](ChargeLimit/SignedCubic.lean)
  control the actual logarithmic prefactor
  $B^f(V)=\tfrac12\log\det H_V-\log q_V(1)-\log P(V)$.
  In particular the error after subtracting its quadratic term
  at $t=1$ is at most $CL^3$ for small $L$.
* [`fermion_eq`, `fermion_bound` and `signed_bound`](ChargeLimit/SignedOperator.lean)
  identify the diagonal of the difference $G-G^f$ with
  $(\log P(V(t)))''|_{t=0}$. Polarization gives bilinear bounds
  $C L(A)L(B)$ for the difference and the full signed form.
  The former constant is independent of the cutoff.

## Joint limits

[`full_growth` and `full_joint`](ChargeLimit/SignedGrowth.lean)
give both density estimates together in the [changing-period
regimes](GROWING.md). For $\beta_i\to\infty$, $t_i\to0$ eventually
nonzero, bounded $L(A_i)$, and $m_i w_i/t_i^2\to0$, the discrepancy
in the display tends to zero even if $N_i$ varies. This permits the
target form to change with $i$. Neither an infinite-volume limit
of that form nor the multiscale return of the article follows from
this comparison. It is one integration with prescribed two-link
products and the corresponding coarse massless factor.
