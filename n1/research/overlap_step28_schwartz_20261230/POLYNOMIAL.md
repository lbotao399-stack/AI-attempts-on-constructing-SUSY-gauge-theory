# A power law for the small-amplitude experiment

[Observables](SECANT.md) · [Regulator](REGULATOR.md) · [Finite parts](HOLONOMY.md) · [Actual signed densities](DIRECT.md) · [Replay](VERIFY.md)

## Quantitative theorem

Use the actual finite logarithms $E,\log P$ and Wilson action $A$ in
[the two readings](ChargeLimit/GSCost.lean). Set $q=2\pi/N$,
$\mu=qm$, $\lambda=4\sin^2(\pi/N)$ and $C_N=N^4\lambda/8$.
Let $W=[t^2]E$ and $V=[t^2]\log P$, with the signed convention of
[the AP response](ChargeLimit/APReal.lean). Define

$$
 X_g=E/A,\quad X_*=(E-\log P)/A,\qquad
 Y_g=W/C_N,\quad Y_*=(W-V)/C_N.
$$

For every fixed $m>0$ there are $\delta,K>0$ such that for
**every** period $N\ge4$, all twelve $i\ne j$ and both signs of
$t$ with $0<|t|N^2<\delta$,

$$
 |X_g(t)-Y_g|,\quad |X_*(t)-Y_*|
      \ \le\ K (|t|N^3)^2.
$$

[WindowBound.polynomial](ChargeLimit/Periodic/Polynomial.lean) also
proves [regularity](ChargeLimit/GSWindow.lean) at these points.
Both periodic determinants are nonzero at $0,t$ for every colour
and phase. The three AP Pfaffian factors, their ratio $P$ and the
denominator $A(t)$ are strictly positive. The constants here are
existential and independent of the chosen accuracy. No optimality
of either power of $N$ is claimed.

In particular **any** eventually nonzero $t_N=o(N^{-3})$ gives
the finite parts of both readings, with the holonomy contribution
retained. Write $H_{ij}(m)$ for `Holonomy.constant` and $f_{ij}$
for `FiniteScreen.finitePart`. Then

$$
\begin{aligned}
 X_g(t_N)&=-\frac{11}{3\pi^2}\log N+H_{ij}(m)+o(1),\\
 X_*(t_N)&=-\frac{3}{\pi^2}\log N+H_{ij}(m)+f_{ij}+o(1).
\end{aligned}
$$

[Simultaneous limits](ChargeLimit/Periodic/Limit.lean) work along
arbitrary filters. [The step theorem](ChargeLimit/Periodic/EndPoint.lean)
allows independent schedules at the two periods when their ratio
tends to $a>0$. The changes converge to the respective slopes
times $\log a$. In the same file `explicit` takes $t_N=N^{-4}$.
For this schedule the two errors relative to $Y_g,Y_*$ are at most
$K/N^2$ eventually. That rate only measures the amplitude error.

## A disk for the full vector and ghost operators

At momentum $k$ put $\omega_k=(\widehat k^2+\mu^2)^{1/2}$ with
$\widehat k^2=\sum_a|e^{ik_a}-1|^2$. Apply the diagonal weight
$D_{kk}=\omega_k^{-1}$ in scalar and vector space. It costs at
most $N/(2\pi m)$, also at zero. [At the origin](ChargeLimit/Periodic/Free.lean)
$DG(0)D=1$ and $DQ(0)D$ has a right inverse $J$ with $\|J\|\le256$.
All operator norms below use the Hilbert space norm.

* The finite Fourier maps have norm product one.
  [Local multipliers](ChargeLimit/Periodic/FaceOperator.lean)
  and a sum over the fixed set of faces bound the Wilson Hessian
  on the complex unit disk without a factor of the volume. The
  reversed gradient is the adjoint at the conjugate amplitude.
* Two unconstrained weights would lose $N^2$ on the linear term.
  [Splitting the actual derivative](ChargeLimit/Periodic/Variation.lean)
  yields two momentum shifts. For incoming $k$, outgoing $k'$,
  and either external momentum $w=\pm q e_j$, each
  [first face vertex](ChargeLimit/Periodic/Vertex.lean) has modulus
  at most $64\omega_{k'}+64\omega_k+32q$. The first two terms
  carry an internal curl. The last comes from the ordered legs and
  carries the external curl. [Routing](ChargeLimit/Periodic/Curl.lean)
  uses equality of the phases at the wrapped momentum. After
  division by $\omega_k\omega_{k'}$ only one inverse mesh remains.
  The [permutation block](ChargeLimit/Periodic/Shift.lean) preserves
  this bound, up to a fixed polarization factor.
* [Schwarz estimates](ChargeLimit/Periodic/Quadratic.lean) on the
  second remainder now cost $O_m(N^2 |z|^2)$. The preconditioned
  gradient and ghost inverse, the full finite sum of powers of
  $T=\mu^2G^{-1}$ and the last mass term are controlled in
  [Gradient](ChargeLimit/Periodic/Gradient.lean),
  [Ghost](ChargeLimit/Periodic/Ghost.lean),
  [Completion](ChargeLimit/Periodic/Completion.lean) and
  [Vector](ChargeLimit/Periodic/Vector.lean). On $|z|<c(m)/N$ both
  $DG(z)D$ and $DQ(z)DJ$ are within $1/2$ of one.

Consequently [zero_free](ChargeLimit/Periodic/Disk.lean) gives
zero-free relative determinants on this whole disk with moduli at
most $\exp(N^4)$ and $\exp(4N^4)$. The proof constructs a
[holomorphic logarithm](ChargeLimit/Periodic/Log.lean) by integrating
$f'/f$ from zero. A principal complex logarithm could jump even for
a nonsingular matrix. Borel–Carathéodory on the half disk and the
fourth Taylor estimate cost $O_m(N^4 N^4)$. The exact Weyl symmetry
cancels odd terms after summing the roots. [Uniqueness of the
quadratic limit](ChargeLimit/Periodic/Recover.lean) gives
[the real bound](ChargeLimit/Periodic/Taylor.lean)
$|E(t)-t^2 W|\le C(m)N^8t^4$ on the half disk.

## The two other factors

[Antiperiodic positivity and the fourth-order estimate](ChargeLimit/Periodic/Fermion.lean)
use the separate massless chart with total angular length at most
$N^2$ on each unit profile. The [joint numerator](ChargeLimit/Periodic/Numerator.lean)
has the same fourth-order bound for $|t|N^2$ sufficiently small.

For the real plaquette circulation $u$, the four-link product has
energy $1-\cos(ut/2)$ and $u^2\le\lambda$. Thus for $|t|\le1$

$$
 |A(t)-t^2 C_N| \le \frac{t^2\lambda}{32}\,t^2 C_N.
$$

This [relative estimate](ChargeLimit/Periodic/Cost.lean) avoids
an absolute volume estimate on a small denominator. Use $C_N\ge N^2$
for $N\ge4$. [Division](ChargeLimit/Periodic/Finite.lean) first yields
$2(K_0(|t|N^3)^2+t^2\lambda |Y|/32)$ for either reading.
The [proved finite parts](ChargeLimit/Periodic/Growth.lean) give
$|Y|\le M(m)N$ on the entire sequence. Maximizing over the finite
set of [transverse pairs](ChargeLimit/Periodic/Axes.lean) proves the
common bound above.

This theorem concerns the specified periodic background-field
reference and the AP gluino integral at a fixed background. The
reference mass and its gauge completion remain part of the definition.
The nonlinear gauge integral over a fiber has a different Schur
normalization. Equating those gauge terms, iterating the full
decimation and controlling all signed source correlations remain open.
