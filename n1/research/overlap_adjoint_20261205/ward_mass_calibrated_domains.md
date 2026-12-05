# An absolute Ward determinant bound on one common massless family

Issue #305. Li Botao (operator), OpenAI Codex. Use the [two unrestricted nonidentity theorems at every $6\mid N$](ward_mass_compact_residue.md) and the [original physical prescription and finite responses](ward_mass_response.md). All cutoffs $N=6,12,18,\ldots$ are included. Here is an effective choice of a single $K_0$ and a positive rational absolute scale at each cutoff. The computation defining that scale can grow without a supplied complexity bound.

## Selecting the coupling and its absolute anchor

In this note a hat denotes the original undivided integral **with its common scalar $e^{6\beta N^4}$ removed**. Thus $\widehat Z\le1$ at zero mass, $\widehat c_i=\widehat Zc_i$ and $\widehat\tau_i=\widehat Z\tau_i$. The original normalized determinant is the polynomial numerator $\widehat\delta=\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1$ divided by $\widehat Z^2$. Each factor has its own complete integral. At $m=0$ the numerator is $-\widehat c_2\widehat\tau_1$.

Start with the rational coupling interval $[1,2]$. At stage $j=N/6$ work inside the preceding closed interval with positive width. Enumerate its interior rational points and precision requests by dovetailing, testing the three shifted zero-mass integrals $\widehat Z,\widehat c_2,\widehat\tau_1$ at $\beta=4\log N/K$. Use the absolute-error cubature below. Stop at the first certified triple whose three intervals all exclude zero. Fix the enumeration by increasing sum of the positive numerator, denominator and precision index, breaking ties lexicographically and using reduced fractions. Select the largest inverse power of two $\eta_N=2^{-h}$, $h\ge2$ an integer, strictly less than half the least certified distance of those intervals from zero. Every search terminates: the two entire functions have at most isolated positive zeros, the original vacuum is positive, and rational points in the remaining open set admit a finite absolute-error certificate. This defines $\eta_N$ by finite computations on known integrands; it requires neither the unknown determinant nor a zero set as input.

Write $K$ for the selected rational point. The integration variable $S_W/4$ lies between zero and $N^4/4800$. Differentiating $\exp[-(4\log N/K)S_W/4]$ shows that each of the three absolute $K$ derivatives on $[1,2]$ is at most $4N(1+N^3)(1+N^4)$, using the [two total-variation bounds](ward_mass_equal_action.md), the vacuum bound one, and $\log N<N$. Choose the closed subinterval centered at $K$ with radius equal to the smallest of half its distance to the preceding boundary, $2^{-j-2}$ and $\eta_N/[8N(1+N^3)(1+N^4)]$. Every point in it satisfies all three absolute lower bounds $\eta_N$. The nested rational intervals have one common computable point $K_0$. In particular at $\beta_N=4\log N/K_0$ the **original normalized** determinant obeys
$$
 |\delta_N(0)|\ge\eta_N^2,\qquad N=6,12,18,\ldots .
$$
The numerator identity singled out the tuning mass $m=0$ before any coupling intervals were chosen. The bound measures both actual readings at this very mass, including their cancellations.

## Absolute cubature at a rational coupling

The calculation uses the massless raw Pfaffian or an original ordered two-row complementary minor, with the original independent Haar links, the exponential above and the plaquette collars. Expand each $w(U_p)$ as its defining Haar integral $f(V)f(U_p^{-1}V)$ with one independent $V$ per plaquette. Parametrize each copy of $SU(2)$ by the unit quaternion $(\cos\theta,\sin\theta\,\boldsymbol n)$ with polar angles $\phi,\psi$ for $\boldsymbol n$. Its normalized Haar density in these coordinates is $\sin^2\theta\sin\phi/(2\pi^2)$ for $0\le\theta,\phi\le\pi$, $0\le\psi\le2\pi$. Rescale these ranges to unit intervals, including their Jacobians. This gives finite compact cubes and continuous integrands. The collar bump as a function of its argument $u=1-240^2(2-\operatorname{Tr}U)$ is zero for $u\le0$ and is $\exp(-1/u)$ for $u>0$. It has convergent interval extensions at its boundary, for example by monotonicity.

For the operator use the globally defined continuous extension $\mathrm{polarity}(H)=Hq(H^2)$ **on the support**, where $q(x)=1/\sqrt{\max(x,1/2)}$ for $0\le x\le169$. The kernel satisfies $\|H\|\le13$ everywhere and $H^2\ge1/2$ throughout that support. This extension changes no weighted integral. For a wholly polynomial evaluation of the extension, take the degree-$l$ Bernstein polynomial of $q(169u)$ in $0\le u\le1$. Its uniform error is at most $169\sqrt2/(2\sqrt l)$: the Lipschitz constant of $q$ is $\sqrt2$, and the binomial variable divided by $l$ has variance $u(1-u)/l$. The finite-dimensional spectral theorem propagates the same bound to matrix norm; multiplication by $\|H\|/2$ bounds each resulting overlap entry error. Use rational enclosures for the scalar Bernstein coefficients. All endpoint and thermal-seam matrices are retained. [Overlap kernel and collar](gauge_weight.md)

One explicit cubature performs these operations for increasing polynomial degrees, uniform dyadic subdivisions of all cube coordinates and rational working precisions. On each box enclose the integrand by interval arithmetic, multiply by its exact box volume and add all boxes. Enclose Pfaffians and two-row coefficients by the finite Grassmann polynomial, including through singular matrices. The phase and $\pi,\log N$ admit elementary certified interval evaluations. Dovetail the three refinement indices. For any target error, sufficiently large degree and precision approximate the true matrix entries uniformly. Coefficients are finite polynomials on a bounded matrix-entry set. For each fixed degree the box widths of all continuous scalar interval extensions tend uniformly to zero as the mesh and arithmetic errors tend to zero. This gives an enclosure of arbitrarily small width. Its cost is immaterial to termination. No values of $\eta_N$ have been computed in this work; the certified bounds defining them are algorithmic.

## A complex neighborhood at the actual mass

Set $n=6N^4$, half the Grassmann dimension, and $M_N=2^{2n+2}(1+N^3)^2$. At $\beta_N$ and complex $|m|\le1/2$, the original $D_m=D+m(1-D)$ has norm at most $3/2$, since both $D$ and $1-D$ have norm at most one. An undivided $2k$-row coefficient is bounded in magnitude by $2^{n-k}$ times the product of its row norms. Indeed, rotate the row span by a unitary basis change, extract its Gram volume, and bound the complementary Pfaffian by the square root of the determinant bound for the compressed matrix. Dependent rows give zero. Gauge-dependent rows are evaluated before integration. Thus $M_N$ bounds $\widehat Z$, all six hatted readings and $\widehat\delta$ on the disk, using the clover row norms and fixed sheet sums above. Every additional bounded ordered word has the corresponding finite product bound; its normalized coefficients all divide by the same $\widehat Z$.

Cauchy's formula bounds the first derivatives of $\widehat Z,\widehat\delta$ by $4M_N$ on $|m|\le1/4$. For
$$
 r_N=\min(1/4,\eta_N^2/(8M_N)),\qquad |m|\le r_N ,
$$
the full analytic continuations satisfy
$$
 |\widehat Z(m)|\ge\eta_N/2,\qquad
 |\widehat\delta(m)|\ge\eta_N^2/2,\qquad
 |\delta_N(m)|\ge\eta_N^2/(2M_N^2),\qquad
 \left|\frac{\partial_m\delta_N(m)}{\delta_N(m)}\right|
 \le\frac{8M_N}{\eta_N^2}+\frac{16M_N}{\eta_N}.
$$
The physical real interval is $[0,r_N]$. These estimates also hold throughout the coupling interval chosen at stage $N/6$. The covariance derivative, all source contacts and the derivative of each independent factor in the Ward fit are exactly those in the original response theorem. All these losses are finite at each regulator. For the exact critical mass the undivided residual is identically zero, so multiplying it by any of the finite inverse-determinant costs still gives zero, for every $N$ and every physical side $\ell$. This meets the original bare-coupling Ward tuning condition on one and the same interacting family. It leaves the full critical physical-source bounds and renormalized local mass identification of B08.5 open.
