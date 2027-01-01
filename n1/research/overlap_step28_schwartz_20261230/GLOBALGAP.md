# A global gap on the full two-link fiber

[Construction](CONSTRUCTION.md) · [Conditional Haar fluctuations](GIBBS.md) · [Stationary action](STATIONVALUE.md) · [Rooted control](FOREST.md) · [Extremal limits](OPTIMUM.md) · [Verification](VERIFY.md)

## The theorem

Let $d(U,R)=\sum_e\|U_e-R_e\|_{\rm op}^2$ and
$M(V)=d(V,1)$. Both sums are **unnormalized**. For a fixed
article cutoff, [`Chart.Coordinates.global_extrema`](ChargeLimit/CoordinateTheorem.lean)
chooses $\varepsilon,D,b>0$ before choosing the period. Suppose
$M(V)<\varepsilon$. Let $\widehat U$ denote the actual anchored
tree reduction of any fine field whose two-link product is $V$.

* There is a rooted global minimizer $R_0$ of the classical cost
  $S(U)=4\,\mathrm{Force.action}(U)$, with

$$
 d(\widehat U,R_0)\le D\bigl(S(U)-S(R_0)\bigr).
$$

* For every $\beta\ge b$, there is a rooted global maximizer $R_\beta$
  of the original cutoff Wilson weight $w_\beta$ with
  $w_\beta(R_\beta)>0$, and

$$
 w_\beta(U)\le w_\beta(R_\beta)\,
   \exp\!\left(-\frac{\beta}{4D}d(\widehat U,R_\beta)\right).
$$

In either case equality **of the extremal values** holds exactly
when the rooted representative agrees with the indicated one. The
exponential estimate also holds on zero-weight configurations. The
competitor $U$ is unrestricted within the fiber. The condition on
the coarse field is stronger than smallness of each link on a large
torus. These statements are for the **gauge** factor at prescribed
coarse field.

## Identification and proof

1. [The group chart](ChargeLimit/CoordinateLog.lean) has a real
   analytic inverse readout in a neighborhood of one. The real
   entries used by `probe` determine a special unitary matrix on
   the identity hemisphere. The Pauli axes have identity derivative
   in this readout. [Product estimates](ChargeLimit/CoordinateField.lean)
   control the unnormalized square sum of coordinates by $M(V)$
   with no volume factor.
2. Write $A=\mathrm{data}(V)$ for those coordinates. The representatives
   are the actual group fields of the [stationary lifts](STATIONARY.md)
   $P_0(A)$ and $P_{4/\beta}(A)$. [`Control.profile_zero`](ChargeLimit/CoordinatePeak.lean)
   and [`Control.profile`](ChargeLimit/CoordinateSuppression.lean) give
   $\mathrm{minimum}(V)=J_0(A)$ and
   $\mathrm{profile}_\beta(V)=J_{4/\beta}(A)-J_{4/\beta}(0)$,
   with the constant term in Lean written at the zero fine array.
3. [The trial estimate](ChargeLimit/CoordinateEnergy.lean) at the
   crossing seed gives an upper bound $C M(V)$ on either candidate
   cost. Here the thermal cost is $4/\beta$ times the log ratio to
   the unit field, on positive support. The earlier
   [large-$\beta$ reserve](ChargeLimit/OptReserve.lean) controls
   $S(U)$ by twice this cost.
4. [`Control.gap`](ChargeLimit/CoordinateGlobal.lean) splits on the
   total squared chord of $\widehat U$. In the inner region, measure
   all links in the common chart and use the strict quadratic
   remainder. In the outer region the nonlinear relative tree
   estimate gives
   $M(\widehat U)\le128\,\Delta+\mathrm{factor}\,M(V)$
   for the cost excess $\Delta$. The choice of threshold absorbs
   the second term. A triangle bound gives
   $d(\widehat U,R)\le1024\,\Delta$ there.

The theorem supplies a pointwise bound with one constant for all
periods. A bound on a normalized integral also requires a lower bound
on its partition function.
