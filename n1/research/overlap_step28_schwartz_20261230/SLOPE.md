# The translated integral computes the physical slope

[Classical section](ABELIAN.md) · [Quartic estimate](QUARTIC.md) · [Finite-coupling Hessian](ACTUAL.md)

Let \(V(t)=\mathrm{Tree.lift}(A,t)\), let \(P_\beta(V)\) be the
Wilson Haar fiber partition integral with the admissible cutoff, and
write \(m(V)\) for the global constrained minimum of \(4S_W\).
The reference density is positive. Set
\[
 R_\beta(t)=e^{\beta m(V(t))/4}P_\beta(V(t))/P_\beta(1),\quad
 G_\beta(t)=-t^{-2}\log R_\beta(t)\quad(t\ne0).
\]
At zero use the actual finite-coupling Taylor coefficient after
subtracting the classical Schur term, as in
[`wilsonAt`](ChargeLimit/MatchContinuous.lean).

### Exact normalizations

The [stationarity identity](ChargeLimit/TraceStationary.lean)
removes \(DS_W(X)[Eu]\) on the nonlinear section, where \(E\)
inserts the free coordinates. The Haar continuation agrees with the
physical Jacobian throughout the integration cube. The same constant
relates the cube integral and the Haar partition at the displaced
field and at zero. [`Setup.normalize`](ChargeLimit/TracePhysical.lean)
cancels this constant and the reference cube mass. The factor \(1/4\)
converts the global minimum back to the conventional Wilson units.
[`Setup.normalized_ball`](ChargeLimit/TraceBall.lean) gives, uniformly
in volume and \(\beta\ge1\), for \(\mathrm{mass}(tA)\) small,
\[
 R_\beta(t)=Z(X(tA))/Z(0).
\]
The [global minimum comparison](ChargeLimit/TraceMinimum.lean)
uses the same data reconstruction and the earlier small-mass
localization. No assumption that the absolute minimum stays
in a preferred chart enters the new estimates.

### One uniform amplitude range

[`SmallProbe`](ChargeLimit/TraceRate.lean) requires color index
\(2\), componentwise sup norm at most one, and total squared mass
at most \(N^4\). For every setup there are \(C,\delta,B>0\)
such that for all these probes, \(N\ge2,\ \beta\ge C\log N\),
and \(|t|N^2\le\delta\),
\[
 R_\beta(t)\ge\tfrac12,\qquad
 |G_\beta(t)-G_\beta(0)|\le B N^8 t^2 .
\]
[`Setup.slope`](ChargeLimit/TraceSlope.lean) also identifies the
bilinear coefficient of the translated layer evaluated on the linear
Schur lift with half the actual coarse Hessian correction.

The [transfer step](ChargeLimit/TraceSection.lean) uses the cubic
sup-norm error of the section and the diagonal bound on the reversed
subspace. Thus the comparison of quadratic forms costs only
\(O(N^4 t^4)\) before division by \(t^2\). The larger
\(O(N^8 t^4)\) error comes from the integrated Taylor estimate.
At fixed period and coupling, uniqueness of the punctured limit and
[`Setup.variation`](ChargeLimit/HarvestPath.lean) identify the
coefficient. There is no interchange of the infinite-volume and
small-amplitude limits in this argument.
