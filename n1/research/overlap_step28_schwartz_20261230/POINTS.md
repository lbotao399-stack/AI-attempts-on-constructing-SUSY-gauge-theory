# Removing the spatial smearing at positive heat

[Heat.Smeared.bound and limit](ChargeLimit/HeatPoint.lean) give an
operator-norm construction of the heat-sandwiched point row in the
article's reconstruction from smeared fields. It uses a local change
of smearing radius. No unsmoothed point operator or domain for
commutators with powers of momentum is required.

## What enters

Fix one label. Write $K$ for the [holomorphic contraction semigroup](ChargeLimit/HeatFlow.lean)
on the open forward tube. Put $D(t,x)=K(x+i t e_3)$ for a spatial
vector $x$. A [smeared row](ChargeLimit/HeatLocalForms.lean)
$R_e(f)$ takes a compact smooth spatial profile to a bounded operator
for $0<e\leq1$. The hypotheses are linearity on compact profiles, a
local estimate on each fixed ball and heat translation covariance

$$
 \|R_e(f)\|\leq C e^{-N}\max_{0\le n\le j}\sup_x\|D^n f(x)\|,\qquad
 R_{e+s}(f(\cdot-x))=D(s,x)R_e(f)D(s,-x).
$$

Here $e^{-N}$ denotes the inverse power of the heat parameter.
The second formula is only used for $e,s>0$ and $e+s\leq1$.
The estimates on the ball of radius one alone determine the order
of the point bound. The estimate on larger balls lets us integrate
mutual translates of any pair of compact profiles. The auxiliary
continuous linear extension on Schwartz space is made separately
on each ball by a smooth cutoff.

## How to obtain a uniform point estimate

Take the [fixed nonnegative spatial profile](ChargeLimit/SpatialMollifier.lean)
$\rho$ of mass one supported in the unit ball. Set
$\rho_r(x)=r^{-3}\rho(x/r)$ and $B(e,r)=R_e(\rho_r)$.
The initial estimate gives

$$
 \|B(e,r)\|\le C_0 e^{-N} r^{-J},\qquad J=3+j,\quad 0<r\le1 .
$$

* On a complex line in a spatial direction the contraction bound and
  the Schwarz lemma give $\|D(t,x)-D(t,0)\|\le2\|x\|/t$.
  Consequently [varying both factors](ChargeLimit/HeatSandwich.lean)
  at heat $e/2$ costs at most $8\|x\|/e$ times the middle operator norm.
* Average $R_e(\rho_r(\cdot-x))$ against $\rho_s(x)$, calling the
  result $M(e,r,s)$. The [Schwartz integral](ChargeLimit/SpatialBalance.lean)
  and [local extension](ChargeLimit/HeatExchange.lean) give
  $M(e,r,s)=M(e,s,r)$. Its distance from $B(e,r)$ is at most
  $(8s/e)\|B(e/2,r)\|$. Its norm after the interchange is at most
  $\|B(e/2,s)\|$.

Combining the two facts gives the estimate

$$
 \|B(e,r)\|\le \|B(e/2,s)\|+(8s/e)\|B(e/2,r)\|.
$$

Let $q=N+J$, $\kappa=(16\cdot2^q)^{-1}$ and
$A=C_0 2^N\kappa^{-J}$. Take $s=\kappa e$. The first term is bounded by
$A e^{-q}$. If $\|B(e/2,r)\|\le2A (e/2)^{-q}$, then the second term
is also bounded by $A e^{-q}$. For $e\le r$ the initial estimate suffices.
[Finite induction](ChargeLimit/HeatBootstrap.lean) on any $m$ with
$e\le2^m r$ proves the bound $2A e^{-q}$ for **all** radii.

The distances from the two probes to their common average now give

$$
 \|B(e,r)-B(e,s)\|\le \frac{8(r+s)}{e}\,2A(e/2)^{-q}.
$$

Thus the [norm limit](ChargeLimit/HeatPointLimit.lean) $P_e$ exists
and satisfies the same power bound. Taking $s$ to zero gives the
explicit error of a finite probe. In particular the argument has no
choice of a subsequence depending on a state vector.

## Checking that it is the same field

For any split $e=t+s$ with both parts positive the point at $x$ equals
$D(s,x)P_t D(s,-x)$. This follows by passing to the norm limit in the
covariance formula. [Resmearing](ChargeLimit/HeatResmear.lean)
recovers $R_e(f)$ **exactly** on every compact test. To prove this,
exchange $f$ with $\rho_r$, apply the approximate identity on one side
and use continuity of the integrated sandwich in its middle operator
on the other. Any continuous point representative with that smeared
read must give $P_e$ at the origin.

These statements are conditional on the heat estimate for the smeared
forms and the translation action on one carrier. They require neither
rotation identities nor a vacuum uniqueness assumption.
