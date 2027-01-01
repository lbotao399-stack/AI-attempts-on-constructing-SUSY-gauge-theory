# The summable half-integer correction

[Massless overlap response](SCREENING.md) · [AP cells](ANNULUS.md) · [Verification](VERIFY.md)

The bounded remainder in the screening theorem can be separated into
a part at fixed half-integer coordinates and a part at fixed physical
momenta. To handle the first part, let \(h=2\pi/N\), \(X\) be an
actual AP center, \(\rho=|X|\), \(u=X/\rho\), \(t=1/\rho\) and
\(r=h\rho\). Use \(F_{ij}\) from [IRCoefficient](ChargeLimit/IRCoefficient.lean)
and \(q_{ij}(r,u)=\partial_s^2 F_{ij}(r,u,0)/2\). Write
\(q=q_{ij}-q_{ii}\) and use the same difference in \(F\).

The exact mode contribution to \(h^2\mathcal L\) is
\(t^2\Delta_t F(r,u,\cdot)\), where
\(\Delta_t f=(f(t)+f(-t))/2-f(0)\).
[FSVariation](ChargeLimit/FSVariation.lean) subtracts the actual
curvature at radius \(r\). For
\[
  D(r,X)=t^2\Delta_t F(r,u,\cdot)-t^4[q(r,u)-q(0,u)]
\]
[`summable_bound`](ChargeLimit/FSDifference.lean) gives
\(\left|D(r,X)-H_{ij}(X)\right|\le C/\rho^5\).
The leading angular term \(H_{ij}(X)=t^4 q(0,u)\) is the one in
[the annulus proof](ANNULUS.md).

On the unit cell containing \(x\), put \(X(x)=\lfloor x\rfloor+1/2\)
coordinatewise. The [finite correction](ChargeLimit/FSSoft.lean)
has integrand
\[
   D(h|X(x)|,X(x))-\mathbf1_{|x|\ge1}H_{ij}(x)
\]
on the AP boxes and zero outside. The midpoint estimate preserves
integrable fifth-power decay. Every fixed point is covered eventually,
and [FSFixed](ChargeLimit/FSFixed.lean) controls both shifts even at
the nearest centers. [`low_convergence`](ChargeLimit/FSLowLimit.lean)
proves convergence of its integral to the same expression with \(h=0\)
on all of \(\mathbb R^4\).
[`soft_int`](ChargeLimit/FSLowPart.lean) proves absolute convergence.
The contribution from \(t^4[q(r,u)-q(0,u)]\) and the outer boundary
is separate.
