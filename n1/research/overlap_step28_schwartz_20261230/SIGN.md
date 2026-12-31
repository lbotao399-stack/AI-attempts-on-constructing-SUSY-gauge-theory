# A local sign test before the spectrum condition

[Guide](README.md) · [Selection from current measurements](MEASURED.md) · [Scalar vacuum selection](DISK.md)

## Statement

[`VacuumSign.Tested.outward` and `energy`](ChargeLimit/FluxSign.lean)
give $\Phi\ge0$ and, for $\Phi=2ae$ with $a>0$, $e\ge0$.
The sign proof uses only real separated readings. It requires no
Hamiltonian, continuous rotations, vacuum uniqueness or supersymmetry
on an operator domain. The following are its precise hypotheses.

* A fixed continuous spatial cutoff $\zeta$ takes values in $[0,1]$,
  equals one for $|z|\le1/2$ and vanishes for $|z|\ge1$.
  A continuous compact window $\chi$ satisfies
  $|\chi(z)-1|\le B|z|^2$. Put $\chi_R(z)=\chi(z/R)$.
* The real time component $j(t,z)$ is continuous in space at each
  positive time and is assigned value zero at $t=0$. Assume
  \[
      |j(t,z)|\le C\,\min(2,t+|z|)^{-8}\qquad (t>0).
  \]
  This follows at once, with a change of constant, from a degree
  $7+\epsilon$ bound for any one $0<\epsilon\le1$ and boundedness
  away from zero. Only for $|z|\ge1/2$ is an order-$n$ time jet
  on $[0,n]$ needed, with $n\ge5$ and $|\partial_t^n j|\le D$.
  The point assignment at zero is then a genuine far-field trace.
  For an inversion-odd kernel one can take the time-odd part
  $(g_4(t,z)-g_4(-t,z))/2$ and even spatial tests.
* At each $R\ge1$ write $A_R(t)=\int\chi_R j(t)$. For any finite
  family of positive dates $u_i$, require the real matrix
  $[A_R(u_i+u_j)]$ to be positive semidefinite. One spatial
  shape and all its dilates suffice.
* The only flux tests use $\zeta$. Write $f(t)=\int\zeta j(t)$,
  continuous on $t>0$. Take a continuous side term $P$ and the
  smooth transition $\theta_{ab}(t)$ falling from one to zero over
  $[a,b]$, $0<a<b$, defined in [FluxSwitch](ChargeLimit/FluxSwitch.lean).
  Require the weak reading
  \[
    2\left(\int_a^b f\,\theta_{ab}'+
             \int_0^b P\,\theta_{ab}\right)=-\Phi .
  \]
  In the current identity, $P$ is the spatial current paired with
  $\nabla\zeta$, after taking its time-even part. The even time
  cutoff is $\theta_{ab}(t)\theta_{ab}(-t)$. Its compact support,
  smoothness and constant value near zero are checked in Lean.
  With the convention $\int g\cdot df=2m$, one has
  $\Phi=-2m$ and $e=-m/a$ for the positive current normalization
  $a$. This $a$ is independent of the band endpoints.

[FluxHalf](ChargeLimit/FluxHalf.lean) proves from the last test that
$f(t)=H(t)=\Phi/2+\int_0^tP$ on $t>0$. Indeed $H$ has the stated
pairing by the product rule. The edge integrals determine the
continuous slice by [FluxEdges](ChargeLimit/FluxEdges.lean). Thus the
trace used at zero is $H(0)=\Phi/2$, even though $f(0)=0$ with the
point convention above.

## Proof and rate

Let $\Delta_h f(t)=f(t)-f(t+h)$ and
$E_n(f)=f(0)-\Delta_h^n f(0)$. A
[stencil identity](ChargeLimit/TimeStencil.lean) gives
$E_n(f)=\sum_{k=0}^{n-1}\Delta_h^k f(h)$. Hence it samples only
$h,\ldots,nh$, with total absolute coefficient at most $2^n-1$.

The [Hankel argument](ChargeLimit/TimeHankel.lean) gives
$A_R\ge0$ and midpoint convexity. Boundedness above on $[1,\infty)$
rules out any positive increment by doubling the interval.
Subtracting a time translate of every row gives Hankel positivity
for $\Delta_h^2 A_R$, with the same type of tail bound. Iteration
proves [all finite differences nonnegative](ChargeLimit/TimePositive.lean)
on the open half-line. In particular $0\le A_R(t)\le E_n(A_R)$
for $t\ge h>0$. No contact value of $A_R$ enters this inequality.

At positive times split $A_R=H+F_R+D_R$, where
$F_R=\int (1-\zeta)\chi_R j$ and $D_R=\int\zeta(\chi_R-1)j$.
For $0<h\le1$ the proof gives
\[
 \begin{aligned}
 |D_R(t)|&\le M R^{-2}h^{-3}\qquad(t\ge h),&
 M&=BC\int_{\mathbb R^3}(1+|z|)^{-6}\,dz,\\
 F_R(0)&=0,\qquad |\Delta_h^n F_R(0)|\le L R^3h^n,&
 L&=D\int_{\mathbb R^3}|\chi|.
 \end{aligned}
\]
The [near estimate](ChargeLimit/CurrentNear.lean) absorbs the
quadratic factor and scales $z=hw$. The
[far estimate](ChargeLimit/CurrentFar.lean) interchanges a finite
difference and integration and uses the [iterated mean value
bound](ChargeLimit/TimeSmooth.lean) pointwise. These arguments use
no differentiated spatial integrals and no flux test with growing
support.

Take $R=s^{n+3}$ and $h=s^{-5}$ for $s\ge1$. Both errors are
bounded by constants times $s^{9-2n}$. Since
[$E_n(H)\to H(0)$](ChargeLimit/TimeTrace.lean) by one-sided
continuity, $0\le\Phi/2$. If $P$ also has an order-$(n-1)$ jet
on $[0,n]$ with last derivative bounded by $J$, then
[`Tested.rate`](ChargeLimit/FluxSign.lean) gives, for $t,R\ge1$,
\[
   0\le A_R(t)\le\Phi/2+
       \frac{J+L+(2^n-1)M}{R^{\,2-15/(n+3)}}.
\]
For instance $n=12$ gives a full inverse power. Arbitrarily high
finite orders give every exponent below two, with no uniformity in
the constants. No endpoint estimate of order $R^{-2}$ is claimed.

## Relationship to the construction

The flux sign and conventions come from the
[25 December sign note, sections 4–5](../overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md).
The [31 December fixed-cell note, section 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/28cf33f0645d5dea7a336dcec5fc312a821a4e65/n1/research/native_referee_source_packet236_20261231/actual-bounded-deficit-fixed-cell-RP-sign.md)
already gives a midpoint proof of monotonicity before the spectrum
condition. The argument here iterates on translated row differences
and extrapolates directly from positive time. This changes the
regularity tradeoff and improves the rate with additional derivatives.

The result concerns a separated limiting current. One must still
supply the estimates, reflection inequalities, weak current identity
and normalization for limits of the same signed sequence as the
scalar energy. Neither raw finite-spacing reflection positivity nor
transfer between different regulator families follows from this lemma.
