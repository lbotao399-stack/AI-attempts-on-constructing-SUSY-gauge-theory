# Signed density and smooth low filters

Use the assumptions and conclusions of
[Spatial](spatial.md), including the two distinguished
profiles. These are consequences on the **same** positive
sea, without an assumption on the rank of a low spectral
subspace. We also use the translation invariance of the
physical bare law. The antiperiodic seam is implemented
by a flat sign. Under a translation, the change of its
representative is a diagonal unitary and cancels out of
the diagonal spin-color trace.

## 1. A signed measure in physical coordinates

At fixed period $d$ let
$$
 \mathcal A_m=\sum_x \operatorname{tr}
       \left[\Gamma\,m^2 KK^*(x,x)\right]\delta_x
       =2m\sum_x d_x\delta_x .
$$
Here $x$ is the physical site and the trace includes
spin and color. This finite real signed measure has total
mass $\nu$. Its Fourier coefficient at $k\in\mathbb Z^4$
uses the phase $\exp(2\pi i k\cdot x/d)$. For any
$0<\epsilon<1$ as in (58),
$$
 \mathbb E|\widehat{\mathcal A}_m(k)|^2
   \le C_{\epsilon,d}(\beta\rho)^2
          \frac{(1+|k|)^2}{\log(e+|k|)^{1-\epsilon}}.         \tag{64}
$$
Indeed take the representative of $k$ modulo the number
of sites on each axis with least absolute coordinates,
denoted by $k'$. If $k'=0$, use the second moment in
[Spatial §1](spatial.md). Otherwise $\mathbb E d_x$ is
independent of $x$ so the mean of this Fourier
coefficient is zero. The real and imaginary parts use
exactly the two variances on the left of (59) with
$\ell=d/|k'|$. Here $1\le|k'|\le d/a$ in four dimensions.
The derivative bounds for (63) hold in all directions,
including for this non-axial wave. Thus (59) multiplied
by $4m^2/a^2$ gives (64) with $k'$. The right side is
nondecreasing as a function of $|k|$, so this proves
the bound at every frequency.

In particular fix $\tau>0$ with the profile margins
for some $0<\epsilon<\min(\tau,1)$. Define the following
logarithmically weighted norm using physical torus modes,
$$
 \|T\|_{-3,\tau}^2=
 \sum_{k\in\mathbb Z^4}
 \frac{|\widehat T(k)|^2}
      {(1+|k|^2)^3\log(e+|k|)^\tau}.
$$
A shell $2^j\le|k|<2^{j+1}$ has $O(2^{4j})$ elements.
Its expected contribution after (64) is at most
$C(\beta\rho)^2(1+j)^{-1-\tau+\epsilon}$. Consequently
$$
 \mathbb E\|\mathcal A_m\|_{-3,\tau}^2
        \le C_{\tau,\epsilon,d}(\beta\rho)^2.                  \tag{65}
$$
This sum is over all modes, with no ultraviolet
restriction. Thus if $\beta\rho\to0$ the signed measure
tends to zero in mean square in each such norm. In
particular it does so in $H^{-3-\delta}$ for every
$\delta>0$. This conclusion keeps arbitrary continuous
linear probes of the indicated normed space. A total
variation bound on $\mathcal A_m$ would be stronger.

## 2. A filter estimate without a rank factor

The overlap operator in these conventions is normal,
with $D+D^*=2D^*D$. Hence $K$ is normal. For an
eigenvalue $\lambda\ne1$ of $D$,
$\lambda/(1-\lambda)=i t$ is purely imaginary with
$t$ real. The corresponding eigenvalue of $K$ is
$1/(m+i t)$. At $\lambda=1$ take eigenvalue zero
for $K$. In particular the spectrum of $mK$ lies
in the closed unit disk. These assertions include
exact kernel modes.

Let $g$ on the spectrum of $K$ be any scalar Lipschitz
function with constant $q$ in Euclidean distance in
the complex plane. In the orthonormal eigenbasis of
$K$, for any matrix $B$,
$$
 \|[B,g(K)]\|_{\rm HS}^2
   =\sum_{u,v}|B_{uv}|^2 |g(\kappa_u)-g(\kappa_v)|^2
   \le q^2\|[B,K]\|_{\rm HS}^2 .
$$
Here $\kappa_u$ are the eigenvalues of $K$. Use $B$
equal to multiplication by a unit phase from
[Spatial §2](spatial.md). In position coordinates
the commutator square is twice the corresponding
weighted sum, since $|e^{it}-e^{is}|^2=2(1-\cos(t-s))$.
Average before using the lower weight bound. Equations
(59) and (63) therefore give
$$
 \mathbb E\sum_{x,y} w_\ell(x,y)\|g(K)(x,y)\|_{\rm HS}^2
  \le C_{\epsilon,d}\left(\frac{\beta q}{a}\right)^2
            \ell^{-2} X_\ell^{-1+\epsilon}.                   \tag{66}
$$
This is a bound on the **whole matrix**, without
dividing by the volume. If the function is chosen
after seeing the configuration, the same bound holds
provided the matrix is measurable and the Lipschitz
constant has this deterministic upper bound. All
comparisons before expectation were pointwise.

Examples include

* $g(K)=mK$ with $q=m$ and $g(K)=m^2 KK^*$ with $q=2m$
  by the unit disk bound. The latter is exactly the
  filter $m^2/(m^2+t^2)$ entering (65).
* For $b\ge m$, the positive operator
  $g(K)=b^2 KK^*(1+b^2 KK^*)^{-1}$ has multiplier
  $b^2/(m^2+t^2+b^2)$. It takes value at least $1/3$
  on $|t|\le b$ and vanishes on $D=1$. Its Lipschitz
  constant is at most $b$: differentiate
  $v^2/(1+v^2)$ for $v=b|\kappa|$.

In particular (66) tends to zero for the last filter
whenever $\beta b/(a\ell)\to0$, also for shrinking
physical $\ell$. On the sequence $m=a\rho$ with
$\beta\rho\to0$, one may for instance take $b=m$
and $\ell=\sqrt{\beta\rho}$ when this is between
$a$ and $d$. Any compression between locations
separated by at least $\ell$ is controlled in the
same Hilbert–Schmidt norm. For a scalar test bounded
by one with Lipschitz constant at most $1/\ell$ the
commutator square costs at most four times the left
side of (66), pointwise before averaging.

## 3. Scope

This controls spatial spread and a signed chiral
density, including the charges of zero modes. It
allows large rank carried by locally balanced modes.
For example a diagonal projection onto equally many
slots of each chirality at each site has zero off-site
cost and zero signed density. This example illustrates
a limitation of the estimates alone. It is not claimed
as a physical Wilson field. A sharp jump of the
spectral filter has no uniform Lipschitz constant
across a vanishing gap. The full near-diagonal
Schatten estimate, critical-height absolute control
and the physical generation hypotheses are still
required for those uses.
