# Passing the internal centered equations to separated tests

[Guide](README.md) · [Finite centered identity](CENTERED.md) · [Scalar moments](SCALAR.md) · [Two-point calibration](MIXING.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

This addresses one error in the comparison in Step 25. Dropping the
terms that contract a centered equation with distant letters changes
the signed reading. We give a finite error bound and a sufficient
growth test for its disappearance. The [last theorem](ChargeLimit/ShellOrders.lean)
makes the two-point test of the **internal** centered breaking
equivalent to the calibrated all-orders assertion, with the hypotheses
listed below. It leaves the size of that breaking to be proved.

## Finite cutoff

Use the [same notation for the two roots](CROSS.md). Put
$B=B_1(Z,l)$, let $C_q$ be the [massless scalar cost](SCALAR.md),
and take $d(x,y_j)\ge m\ge 1$ in the periodic sup distance. For an
ordered product $A$ of $k$ actual mixed letters let $X=W_{-1}A$.
Write $\Omega$ for the normalized centered integral and $L_\alpha$
and $S_\alpha$ for the internal link and spin equations. Then

\[
\begin{aligned}
 |\Omega(XL_\alpha)|&\le
   C_{k+1}\,C^L_\alpha(2k+2k^2)\,B\,e^{-\eta m/4},\\
 |\Omega(XS_\alpha)|&\le
   C_k\,C^S_\alpha\,2k|\beta|\,B\,e^{-\eta m/4}.
\end{aligned}
\]

[The proof](ChargeLimit/ShellFinite.lean) allows repeated external
sites. Before taking the expectation, the
[unit-price estimate](ChargeLimit/ShellPrice.lean) costs at most
$t^{-2k}$ on the word and another $t^{-2}$ on the link row.
Apply the scalar coefficient estimate to the resulting
[marked polynomials](ChargeLimit/ShellMarked.lean), retaining
integrability from the exact centered identities. This eliminates
the variable comparison mass including its vacuum price.

### Both projected charges

Either line also holds with the internal equation $Y$ replaced by
$P_u Y=(Y-\zeta_u RY)/2$, where $R$ is the centered quarter turn
and $\zeta_u=\pm i$. For this version require distinct external sites
and the [index window](ChargeLimit/IndexWindow.lean). The external
matrix can mix chiralities. Indeed, at the weighted integrand,
$R^2Y=-Y$ and rotation invariance give

\[
  \Omega(X P_uY)=\tfrac12 \Omega(XY)
       +\tfrac{\zeta_u}2\Omega((RX)Y).
\]

By [disjointness and the column action](ChargeLimit/ShellTurn.lean),
$RX$ comes from replacing each $Z_{lm}$ by
$Z_{lm}\operatorname{phase}(m)$. This leaves $B$ unchanged.
Both terms are [integrable and have the same bound](ChargeLimit/ShellRotate.lean).
The [result](ChargeLimit/ShellCharged.lean) needs no eigenvector
condition. For definite rows there is also the stronger
[exact projection or zero identity](ChargeLimit/CenterCharged.lean).

## Joint tests and the Ward normalization

For a fixed $k$, distinguish any slot $r$ of a joint Schwartz
test $g$ of $k+1$ variables. Delete slot $r$ to obtain the ordered
external sites and take its site as the root. The insertion always
multiplies the external word **on the right**. The slot specifies the
arguments of $g$. Use the [joint sum](ChargeLimit/ShellSmear.lean)
with factor $a^{4(k+1)}$, followed by $4/(\beta a)$. Denote the
result for $uL_\alpha+vS_\alpha$ by $E_n(g)$, allowing a common
projector on the two equations.

Suppose all the tests lie in a bounded Schwartz set supported in a
common compact $K$ inside the strict time chamber. There is a
[positive lower time gap](ChargeLimit/ShellGap.lean) $\delta$.
Once $Na>4R$ with all time coordinates of $K$ in $[-R,R]$, the
[mesh distance](ChargeLimit/ShellDistance.lean) is at least
$\lceil\delta/a\rceil$ in every pair sampled on $K$.
For $0<a\le1$ and $\beta\ge1$ we obtain

\[
 |E_n(g)|\le
 C_{\rm test}\,\frac{4B}{a}\left(
  |u| C_{k+1}C^L_\alpha(2k+2k^2)
   +|v| C_k C^S_\alpha 2k\right)
   e^{-\eta\delta/(4a)}.
\]

The joint summation costs one Schwartz seminorm times a constant
depending only on the order. There is no count of lattice sites
from smearing. The [spin factor cancels](ChargeLimit/ShellBudget.lean)
against the normalization and the link estimate uses $1/\beta\le1$.

Write [`Slow`](ChargeLimit/ShellGrowth.lean) for sequences $f_n$
such that $f_n\exp(-\epsilon/a_n)\to0$ for every $\epsilon>0$.
On a scaling sequence the following [finite list of inputs](ChargeLimit/ShellInputs.lean)
is sufficient.

* The massless scalar moments $M_j$ for $0\le j\le k+2$ are slow.
* The cost $B$ is slow. It suffices that the norms of the finitely
  many entries of the external rows are slow.
* $|u|$ and $|v|$ are slow. In the projected case use the index
  window eventually.

Then [`uniform`](ChargeLimit/ShellUniform.lean) and
[`vanish`](ChargeLimit/ShellZero.lean) give $E_n\to0$ uniformly on
the above sets and in particular at every fixed ordered test.
There is also a joint price version, which only needs the
[combined bound](ChargeLimit/ShellReserve.lean) to be slow.
These conditions concern a single sequence. The moments include
sums over the full volume and all collisions.

## The centered breaking

Take a tame current $J$ satisfying [`Local`](ChargeLimit/ShellLocal.lean).
This condition on Wick conversion holds for every clover combination
including fitted coefficients depending on output chirality. Use
the internal insertion

\[
  uP L_\alpha+vP S_\alpha-\tfrac{\beta}{4}\nabla^*J_\alpha,
  \qquad P\in\{1,P_+,P_-\}.
\]

The projection applies to the equations alone. Once the external
sites are at least two lattice spacings from the root, the two
current insertions in the [backward difference](ChargeLimit/ShellDivergence.lean)
have no cross contractions. The [finite comparison](ChargeLimit/ShellBreaking.lean)
and [exact grid identity](ChargeLimit/ShellMeasure.lean) give

\[
 \text{centered breaking reading}
    = E_n(g)+\text{raw auxiliary breaking reading}.
\]

This holds [eventually for every test on the same compact](ChargeLimit/ShellEventual.lean)
because $a<\delta$ suffices. Hence on the growth hypotheses
the two readings [have vanishing difference](ChargeLimit/ShellTransfer.lean).
With fixed-test calibration the centered reading converges to
`LatticeWard.divergenceAt`.

For the fitted current, choose $u=-\mathrm{scale}\,q/2$ and
$v=-4\,\mathrm{scale}$ in the [units of the coarse equation](PUSHDOWN.md).
The [response sign](ADAPTER.md) is included before taking norms.
In a valid transport schedule the first ordered coefficient tends to
$1/2$ and $q\to1$. Thus [only the first column scale](ChargeLimit/ShellScale.lean)
needs a slow bound. At order two the moment condition stops at
$j=3$. On the eventual index window [one scalar test](SUSCEPTIBILITY.md)
is equivalent to all four growth conditions.
For these probes the [zero-index bound](NEUTRAL.md) even permits
testing only the opposite-chirality pair and using relative
normalization throughout. The [new price](CURVATURE.md) grows as
the square root of one plus that pair. With those inputs for each external probe,
[`Separated.test_iff`](ChargeLimit/ShellFitted.lean) identifies the
centered test with `Push.Estimate`. The divisor $1+|r|$ is at
least one, even for an unbounded mixing ratio. With calibration,
a bounded signed limit, transport validity, the common ratio
comparison, an active probe and the stated coefficient convergence,
[`Separated.orders`](ChargeLimit/ShellOrders.lean) proves equivalence
to the intrinsic slope limit and restoration at all separated orders.

This analysis does not establish transport on the altered return,
calibration, slow growth of the actual lattice readings or vanishing
of the internal centered breaking. In particular suppression of
the cross contractions alone gives no conservation law.
