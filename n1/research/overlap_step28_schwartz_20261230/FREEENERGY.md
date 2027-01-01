# The limiting relative pressure and its massless endpoint

[Guide](README.md) · [Massless sampling](NEARRAY.md) · [Interacting estimate](FLATPRESSURE.md) · [Bulk pressure](BULK.md) · [Verification](VERIFY.md)

Use the original fine Wilson integral $Z_W$ and its coarse Pfaffian
tilt $Z_m$ from [the finite comparison](FLATPRESSURE.md).
For every article cutoff there exist $K>0,\beta_0\ge1$ such that
for $N\ge1,\beta\ge\beta_0$, with $V=N^4$, $h=N^{-1}+\beta^{-1/3}$,

\[
\begin{aligned}
 I_N(\beta,m)&=\frac{\log Z_m-\log Z_W}{V},\\
 I_N(\beta,m)-P(m)&\le Kh &&(0\le m\le1),\\
 |I_N(\beta,m)-P(m)|&\le(2+4|\log m|)Kh &&(0<m\le1).
\end{aligned}
\]

See [`Brillouin.comparison`](ChargeLimit/Brillouin/Law.lean) and
[the quantified inequalities](ChargeLimit/Brillouin/Intensive.lean).
For $x\in Q=[-1/2,1/2)^4$ put $\theta_i=2\pi x_i$ and
\[
  M=-1+\sum_i(1-\cos\theta_i),\qquad
  R=\sqrt{M^2+\sum_i\sin^2\theta_i},\qquad
  \lambda=\frac{1+M/R}{2},\qquad F_m=m^2+(1-m^2)\lambda .
\]
Then the limiting function is
\[
  P(m)=3\int_Q \log F_m(x)\,d^4x .
\]
It satisfies $P(1)=0$. For $0\le s\le m\le1$,
\[
  \frac3{98}(m^2-s^2)\le P(m)-P(s)\le C(m^2-s^2).
\]
The [lower estimate](ChargeLimit/Brillouin/Gap.lean) passes the
finite vacuum gap to the limit. The [upper estimate](ChargeLimit/Brillouin/Integrate.lean)
uses an integrable majorant independent of mass.

## Which limits are proved here

* For every fixed $0<m\le1$, $I_N(\beta,m)\to P(m)$ jointly as
  $N,\beta\to\infty$. Hence $\lim_{m\downarrow0}\lim_{N,\beta\to\infty}
  I_N(\beta,m)=P(0)$. A [single joint limit](ChargeLimit/Brillouin/Limit.lean)
  also holds with $m\to0$ through positive values provided
  $|\log m|h\to0$.
* For the [actual massless law](ChargeLimit/Brillouin/Endpoint.lean)
  every $\varepsilon>0$ eventually gives
  $V^{-1}\log(Z_W/Z_0)\ge-P(0)-\varepsilon$, with $-P(0)\ge 3/98$.
  This argument leaves the reverse bound open. At fixed volume the
  regulator can be removed, but $|\log m|$ diverges in the estimate.
  A pressure estimate alone also gives no convergence of normalized
  field insertions.

## Why the log singularity is under control

1. [Diagonalize](ChargeLimit/Brillouin/Diagonal.lean) the free massive
   Gram matrix by the article's antiperiodic Fourier basis. With
   $\ell_i$ the representatives in
   $[-\lfloor N/2\rfloor,N-\lfloor N/2\rfloor)$ and
   $x_k=(\ell+\mathbf{1}/2)/N$, the squared singular value
   $F_m(x_k)$ occurs twelve times per label in the product.
   The Gram determinant equals the fourth power of the free
   Pfaffian norm $\rho_N(m)$. Thus [the multiplicity in the log](ChargeLimit/Brillouin/Product.lean)
   is exactly three, independently of the cuts.
2. [Place the cells](ChargeLimit/Brillouin/Tile.lean) by mapping $x$
   to $Nx+(N/2-\lfloor N/2\rfloor)\mathbf{1}$ and using the
   half-open unit boxes with lower corners $\ell$. The sample $q(x)$
   is the corresponding $x_k$. This also handles the positive
   endpoint $1/2$ in an odd period. Integration of $f(q(x))$ gives
   [the exact average](ChargeLimit/Brillouin/Integral.lean)
   $V^{-1}\sum_k f(x_k)$.
3. On the closed cube, $R\ge1$ and the smooth symbol satisfies
   [$4|x|^2/9\le\lambda(x)\le1$](ChargeLimit/Brillouin/Zone.lean).
   The pointwise bound $|\log F_m(x)|\le3/|x|^3$ off the origin proves
   absolute integrability. The [rounding bounds](ChargeLimit/Brillouin/Error.lean)
   $|q-x|\le2/N$, $|q|\ge1/N$ imply $|x|\le3|q|$.
   Both $F_m(q)$ and $F_s(x)$ are at least $|x|^3/27$.
   Hence [off the origin](ChargeLimit/Brillouin/Integrand.lean)
   \[
      |\log F_m(q)-\log F_s(x)|
       \le (C'/N+|m^2-s^2|)\frac{27}{|x|^3}.
   \]
   The [uniform quadrature theorem](ChargeLimit/Brillouin/Quadrature.lean)
   follows by integration with $s=m$. In particular
   $|V^{-1}\log\rho_N(0)-P(0)|\le C''/N$ even before introducing any
   positive mass. The obstruction at the endpoint arises in the
   interacting determinant estimate.
