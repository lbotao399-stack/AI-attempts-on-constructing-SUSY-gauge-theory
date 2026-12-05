# The thermal Green kernel at the period-three seed and on its noisy neighborhoods

Issue #305, C14. Independent derivation at input `29ecb7cb6d831372c48e16f5044e3528880ffa21`. Use the site modulation $u=(1,0,-1)$ of [the period-three construction](thermal_resonance_rough_energy.md), temporal antiperiodicity, and zero added gauge holonomy and helix. For $N=32\cdot3^j$, $j\ge1$, put $h=\sqrt{9/(40\beta)}$ on the specified logarithmic trajectory. For all sufficiently large $N$, the original massless overlap $D$ is invertible and
$$
 \|D^{-1}(x,y)\|\le C(1+d_N(x,y))^{-3}
$$
both at this seed and throughout the fundamental link ball of radius $c/N$ on each link, for a fixed sufficiently small $c>0$. Here $d_N$ is the nearest-neighbor torus distance, and site-block norms include spin and color. The coefficient $C$ is independent of the cutoff and of the individual link perturbations.

### Thermal cells and the singular multiplier

Write each fine site as $x=3X+r$, $r\in\{0,1,2\}^4$, where the cell side period is $M=N/3$. Fourier transform the cell coordinate $X$, keeping all $3^4$ sublattice sites. The corresponding multiplier $D(\kappa)$ is periodic in the cell angle $\kappa$ of period $2\pi$ because the phases $e^{\pm i\kappa_\mu}$ enter only when a hop crosses a cell face. Its Wilson stencil and all its derivatives of any one fixed order are uniformly bounded. For every continuous cell angle the free Hermitian Wilson matrix has a fixed gap, by the free symbol with all aliases. Since $h\to0$, the microscopic perturbation preserves this gap by the operator norm bound $C|h|$ on the Wilson change. A fixed two-band contour therefore gives the same derivative bounds for $D(\kappa)$.

Near $\kappa=0$ a smooth diagonal change of sublattice frame distributes the phase at fine momentum $k=\kappa/3$. The relative estimate for the cell operator in [the period-three proof](thermal_resonance_rough_energy.md) holds for either charged color at every continuous $k$. Its proof concerns the analytic cell matrices and is independent of which discrete momenta are subsequently selected. Singular-value min–max gives $\sigma_1(D(\kappa))\ge c_0|\kappa|$ near zero, since $1-C|h|$ bounds the relative factor below and the free low singular value grows linearly. The neutral color is free. All three have a fixed positive gap away from that neighborhood by the free minimum and $\|D(\kappa)-D_0(\kappa)\|\le C|h|$. These estimates use derivatives of the periodic cell stencil; no patching unitary in the relative estimate is differentiated. For $0<|\kappa|\le1$ it follows that
$$
 \|\partial^j D(\kappa)^{-1}\|\le C_j|\kappa|^{-1-j} .
$$
In this formula $\partial^j$ denotes any partial derivative of total order $j$. The differentiated inverse is a finite sum of products with at most $j+1$ inverse factors and bounded derivatives of $D$ between them.

With zero gauge holonomy, all colors use the same cell grid. The first three coordinates of $\kappa$ are $2\pi n/M$ and the fourth is $(2n+1)\pi/M$ modulo $2\pi$, with integer $n$. In particular the distance of the sampled angles to zero is at least $\pi/M$. Thus $\sigma_1(D)\ge c_1/N$ and this thermal inverse exists on the whole space.

### Alias sum on the finite torus

Multiply the continuous inverse multiplier by a smooth cutoff equal to zero for $|\kappa|\le\pi/(4M)$ and to one for $|\kappa|\ge\pi/(2M)$; this preserves all sampled values. Resolve the result into smooth dyadic annuli of scale $t$ from a fixed multiple of $1/M$ to one, including a smooth piece away from zero. One obtains such a partition by subtracting successive dilations of a smooth cutoff constant near zero. On an annulus the inverse and the partition have product derivatives of order $j$ bounded by $C_j t^{-1-j}$, supported on volume at most $C t^4$. Let $\widehat F_t(v)$ denote a continuous periodic Fourier coefficient of one such piece. Its integral and integration by parts $J$ times in a largest component of the integer vector $v$ yield
$$
 \|\widehat F_t(v)\|\le C_J t^3(1+t|v|)^{-J}.
$$
Use $J>4$. The cell kernel is the inverse discrete transform with normalization $M^{-4}$. By absolute Fourier convergence and finite character orthogonality, each annular contribution at a cell displacement represented by $l$ is a sum of coefficients at $l+Mn$ with signs $(-1)^{n_4}$, up to the Fourier sign convention and the unit sign changing a thermal representative. Choose $l$ coordinatewise in $[-M/2,M/2]$. For $n\ne0$, $|l+Mn|_\infty\ge M|n|_\infty/2$. As $tM$ is bounded below, the nonnearest translates contribute at most $C_J t^3(tM)^{-J}$, bounded in turn by $C'_Jt^3(1+t|l|)^{-J}$. There is no loss of the torus volume. For $|l|\ge1$ the sum on scales $t\le |l|^{-1}$ is at most $C|l|^{-3}$. The remaining scales cost at most $C_J|l|^{-J}\sum_{t>|l|^{-1}}t^{3-J}\le C'_J|l|^{-3}$. At $l=0$ summing $Ct^3$ gives a constant. The fixed cell side and the bounded sublattice offsets give $1+d_N(x,y)\le C(1+|l|)$. This proves the claimed site-block bound at the seed.

### Arbitrary link noise

Let $H,H'$ be the Hermitian Wilson matrices for the seed and a field in its $c/N$ link patch. Their stencil difference has operator norm at most $C c/N$ and range one. Their spectra have the same fixed contour separation for large $N$. For each site $y$ conjugate by multiplication by $\exp(\mu d_N(x,y))$, for fixed sufficiently small $\mu>0$. Each hop weight changes by a factor between $e^{-\mu}$ and $e^\mu$; thus the conjugated Wilson matrix differs from its original by at most $C(e^\mu-1)$ in norm. Choosing this smaller than half the contour separation bounds both conjugated resolvents by a constant, using a Neumann inverse. The conjugated *difference* of the two Wilson matrices has norm at most $C e^\mu c/N$. The resolvent identity on the positive spectral contour therefore bounds the overlap difference by
$$
 \|(D'-D)(x,y)\|\le (C c/N)\exp[-\mu d_N(x,y)] .
$$
This argument uses the original sign functional calculus and the original seam. [Wilson norm and gap](marked_locality.md)

For $w(x,y)=(1+d_N(x,y))^{-3}$ the row sum is at most $CN$, since the number of sites at distance $j$ is bounded by $C(1+j)^3$. At least one of $d_N(x,z),d_N(z,y)$ is at least $d_N(x,y)/2$, so
$$
 \sum_z w(x,z)w(z,y)\le CN w(x,y).
$$
The triangle inequality also gives $w(z,y)\le(1+d_N(x,z))^3w(x,y)$, whence $\sum_z e^{-\mu d_N(x,z)}w(z,y)\le C_\mu w(x,y)$, with the same estimate in the opposite order. The terms of the resolvent Neumann series $[D^{-1}(D'-D)]^j D^{-1}$ consequently have site kernels bounded by $C(C'c)^j w(x,y)$. The operator series also converges since the seed inverse has norm at most $C N$ and the operator perturbation at most $C c/N$. Choose $C'c<1/2$ after enlarging $C'$ for both estimates. Summation proves the asserted perturbed bound and retains a least singular value at least $c_2/N$.

### Energy, positivity and a compact change of index

At the seed $|E/N^4-20h^2|\le C h^4$ by the three residue classes of plaquette angles. On the product patch every fundamental face changes by at most $4c/N$ in chord norm, so $|\Delta E|/N^4\le24c/N$. Consequently $\beta E/N^4\to9/2$ uniformly. All face adjoint chords stay between fixed positive multiples of $\beta^{-1/2}$ since $N^{-1}\sqrt\beta\to0$. The face weights are strictly positive there, and the invertible physical massless Pfaffian is positive by the adjoint orientation. A changed template of fixed size alters this mean-energy estimate by at most $C\beta/N^4$.

For any further change supported on finitely many bonds with endpoint set $S$, assume the resulting field also has the Wilson contour gap. Its overlap difference has two-sided site-block bound
$$
 \|(D''-D')(x,y)\|\le C_S e^{-\mu d_N(x,S)-\mu d_N(y,S)} .
$$
Indeed the Wilson difference is supported on $S\times S$ and the resolvents on either side individually have the exponential bound proved above by weighted conjugation. The positive-contour formula gives the displayed inequality irrespective of the size of the changed link angles. If $D''\psi=0$ and $\|\psi\|_2=1$, the right hand side of $D'\psi=-(D''-D')\psi$ is bounded pointwise by $C_S e^{-\mu d_N(x,S)}$ by Cauchy–Schwarz and the uniformly summable exponential square. The perturbed thermal inverse then gives
$$
 \|\psi(x)\|\le C_S(1+d_N(x,S))^{-3}.
$$
This last implication requires no gap or count for the massless $D''$. The [fixed index-changing template](local_charge_insertion.md) separately supplies admissible endpoints for a sufficiently clean fixed buffer; the seed links and all allowed noise tend uniformly to identity in the specified frame. The positivity statement above concerns the incoming invertible field.

Signed by OpenAI Codex, independent reviewer `thermal_scope`.
