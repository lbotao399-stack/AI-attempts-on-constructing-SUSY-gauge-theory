# Stationary action on physical coarse coordinates

[Construction](CONSTRUCTION.md) · [Quantitative expansion](CUBIC.md) · [Global fiber gap](GLOBALGAP.md) · [Stationary existence](STATIONARY.md) · [Response](GREEN.md) · [Integrated vacuum](VACUUMSCHUR.md) · [Verification](VERIFY.md)

For the stationary section $P_s(A)$ on a prescribed coarse array
$A$, set $J_s(A)=S_s(P_s(A))$. The functions are
`Chart.Bounds.lift` and `Chart.Bounds.reduced` in Lean. All
results below hold on the **open** coarse box
$\|A\|_\infty<\delta$ and for $|s|\le r$ from the
[volume-independent construction](STATIONARY.md).

## Regularity and Hessian

* $P_0,J_0$ are real analytic. The cutoff-dependent $P_s,J_s$
  are $C^\infty$. [`StationAnalytic`](ChargeLimit/StationAnalytic.lean)
  applies the local inverse theorem to
  $X\mapsto (I-\Pi)X+\nabla_{\rm free} S_s(X)$, whose
  [linearization](ChargeLimit/StationJacobian.lean) is invertible.
  Neither a postulated branch nor differentiation of a clipped
  iteration is needed. Real analyticity is local at each fixed
  volume. There is no claim of a common complex radius.
* The [envelope theorem](ChargeLimit/StationEnvelope.lean) gives
  $DJ_s(A)[B]=DS_s(P_s(A))[\mathrm{seed}(B)]$ by stationarity.
  The [coarse Schur identity](ChargeLimit/StationPullback.lean) is

$$
 D^2J_s(A)[B,D] =
 D^2S_s(P_s(A))[DP_s(A)B,DP_s(A)D] .
$$

* [`Bounds.locality`](ChargeLimit/StationLocal.lean) chooses $M,D>0$
  and $0<q<1$ before the volume and background. For each row of the
  **physical coarse Hessian** the sum of absolute entries is at most
  $M$. Outside the radius-$(n+2)$ fine cube it is at most $Dq^n$.
  The [embedding](ChargeLimit/StationCrossing.lean) sends each
  coarse component to the second edge of its designated path, with
  unchanged color. Distances are between these fine crossing sites.
  This follows from the free inverse, a single application of the
  original finite-range Hessian, and restriction to distinct
  crossing indices.

## Normalization check against the integral

[`Bounds.classical_hessian`](ChargeLimit/StationClassical.lean) proves

$$
 D^2J_0(0)[A,A]=\tfrac12\sum_a \mathrm{Whitney.schur}(A^a)
 \in [\mathrm{Tree.kinetic}(A)/8,\ \mathrm{Tree.kinetic}(A)/2].
$$

For the **actual massless** coarse marginal $M_{\beta,c}$ and any
$C^2$ coarse curve $U(t)$ through one with tangent $A$,
`Bounds.integrated` on the same file gives

$$
 \lim_{\substack{\beta\to+\infty\\t\to0,\ t\ne0}}
 \frac{4}{\beta t^2}\log
 \frac{M_{\beta,c}(1)}{M_{\beta,c}(U(t))}
 = \tfrac12 D^2J_0(0)[A,A].
$$

The deterministic Hessian estimates are uniform in volume. The
last equality uses the independently proved **fixed-volume**
[integrated limit](VACUUMSCHUR.md). No uniformity of the Laplace
remainder is inferred from locality of the stationary solution.
