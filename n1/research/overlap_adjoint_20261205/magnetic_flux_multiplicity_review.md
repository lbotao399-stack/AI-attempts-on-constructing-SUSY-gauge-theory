# Magnetic flux multiplicity at the physical thermal gap

Issue #305, C14. The fine overlap is $D=(1+W(W^*W)^{-1/2})/2$, with $W$ the donor Wilson matrix at negative dimensionless mass one. I use the original antiperiodic time direction. Let $N=32\cdot3^j$ be the fine side, $\beta=4\log N/K_0$ the running inverse coupling, $V=N^4$ the site count, and $E=S_W/4$ the Wilson plaquette deficit.

### A two-dimensional index on each charged color

Take $n$ to be the first $2\cdot3^k$ at least $(2\pi^2\beta)^{1/4}$. Eventually $n\mid N$ and $2\pi^2\beta\le n^4<162\pi^2\beta$. With $s,t$ the integer cell coordinates from $0$ to $n-1$, put $\phi=2\pi/n^2$. Write $\sigma_3=\operatorname{diag}(1,-1)$. The periodic cell links are
$$
 U_2(s,t)=e^{i\phi s\sigma_3},\qquad
 U_1(n-1,t)=e^{-2\pi i t\sigma_3/n},\qquad U_1(s,t)=1\quad(s<n-1).
$$
The oriented $12$ plaquette is $e^{i\phi\sigma_3}$ on every face. At the $s$ seam the two direction-one links contribute $e^{2\pi i\sigma_3/n}$ and the direction-two links contribute $e^{-i(n-1)\phi\sigma_3}$, also at the corner since $e^{2\pi i\sigma_3}=1$. The first color line consists of the edge transports of the smooth connection $2\pi i x\,dy$ on the unit square, with the $x$ seam factor $e^{-2\pi i y}$. The two charged complexified adjoint lines have weights $q=2,-2$ and curvature $2\pi i q\,dx\wedge dy$ in these frames. The flat-torus Dirac index on each has absolute value
$$
 \left|\int_{T^2}\frac{2\pi i q}{2\pi i}\,dx\,dy\right|=2 .
$$

For lattice spacing $a=1/n$, denote the Wilson Dirac operator before adding mass by $D_{W,a}$ and the two-spin Hermitian chirality by $\Gamma=i\gamma_1\gamma_2$. For a fixed physical $M>0$ the absolute index is $|\operatorname{Tr}\operatorname{sign}[\Gamma(aD_{W,a}-aM)]|/2$ for all sufficiently large $n$. The theorem takes nearest-neighbor transports of the fixed smooth line connection and applies in dimension two. The orientation choice for $\Gamma$ leaves the absolute index unchanged. [Aoki, Fukaya, Furuta, Matsuo, Onogi and Yamaguchi, Definition 3.3, Lemma 3.4 and Theorem 3.8](https://link.springer.com/article/10.1007/s11005-026-02080-w#FPar68)

The mass-one squared Wilson gap is at least $1-120\pi/n^2$. Indeed the charged plaquette chord is at most $4\pi/n^2$ and the donor gap costs at most 30 times the maximum chord. Set the two spectator shifts equal to identity in the four-spin inequality, then restrict to either irreducible two-spin copy. As $\Gamma(aD_{W,a}-s')$ is Hermitian at real dimensionless mass $s'$, its squared norm operator equals $(aD_{W,a}-s')^*(aD_{W,a}-s')$. For $aM\le s'\le1$ the least absolute eigenvalue is at least
$$
 \sqrt{1-120\pi/n^2}-(1-s')\ \ge\ M/n-120\pi/n^2>0 .
$$
Thus the mass-one index has the same absolute value two. Indeed if $D_2$ is the half-normalized two-spin overlap then $\operatorname{Tr}\Gamma(1-D_2)=-\operatorname{Tr}\operatorname{sign}[\Gamma(aD_{W,a}-1)]/2$. Normality and $\Gamma D_2\Gamma=D_2^*$ imply that $\Gamma$ exchanges the orthogonal eigenspaces of each nonreal conjugate pair. The real eigenspaces occur at zero and one; the latter contributes zero to this trace. The former therefore contains at least two zero modes. The two signed indices live on different color lines. [Mass homotopy](smooth_index_bridge.md)

### Exact Wilson energy and magnetic multiplicity

At even $n$ multiply $U_2(s,t)$ by $\exp[i(-1)^s\theta\sigma_3]$. The two plaquette angles are $\phi\pm2\theta$, each occurring $V/2$ times on the tiled four-torus with identity direction-three and temporal links. Choose
$$
 2\theta=\arccos\frac{1-9/(2\beta)}{\cos\phi},\qquad
 \frac{\beta E}{V}=\beta(1-\cos\phi\cos(2\theta))=\frac92 .
$$
Eventually the argument lies in $(0,1)$ since $1-\cos\phi\le 2\pi^2/n^4\le1/\beta$. In particular $\theta\to0$. Along the real path from zero to this $\theta$ the charged plaquette chords are at most $2(|\phi|+2\theta)\to0$. The mass-one Wilson gap stays at least $1/\sqrt2$ for large $N$. An arbitrary pair of Bloch phases on the two spatial seams also cancels in every plaquette and is connected by such gapped operators to the periodic seams. Every modified cell therefore retains at least two zero modes per charged line at *every* Bloch phase.

At auxiliary momenta $p_3=p_4=0$ the four-spin Wilson matrix, and hence its polar factor, is a direct sum of two copies of the same two-spin operator on each color. There are $(N/n)^2$ Bloch fibers for the spatial tiling. Consequently the auxiliary overlap has a kernel of dimension at least $8(N/n)^2$. At $p_3=0$ and either of the physical time momenta $p_4=\pm\pi/N$, the Wilson shift has norm
$$
 \|W(p_4)-W(0)\|=2|\sin(p_4/2)|\le\pi/N .
$$
For two Hermitian Wilson kernels $H,H'$ with absolute gaps at least $g>0$ their sign difference in norm is bounded by $\|H-H'\|/g$, by the imaginary-axis resolvent identity and $\pi^{-1}\int_{\mathbb R}(g^2+y^2)^{-1}dy=1/g$. With $g=1/\sqrt2$, each physical overlap differs by at most $\pi/(\sqrt2 N)$ from the auxiliary one. Min–max on the two disjoint thermal fibers gives at least $16(N/n)^2$ fine singular values below $3/N$.

For any static spatial field with identity time links write $W=B+i\gamma_4\sin p$ in the thermal Fourier block $p=(2h+1)\pi/N$, with $K=\gamma_4B$ Hermitian. The spectral theorem gives
$$
 2\gamma_4D=\gamma_4+(K+i\sin p)(K^2+\sin^2p)^{-1/2}.
$$
Its imaginary quadratic form on each unit vector has magnitude at least $|\sin p|/\|W\|$. The donor bound $\|W\|\le7$ and even $N$ therefore imply
$$
 \sigma_{\min}(D)\ge\frac{\sin(\pi/N)}{14}\ge\frac{1}{7N}.
$$
These bounds persist with $\sigma_{\min}\ge1/(14N)$ and at least $16(N/n)^2$ values below $4/N$ on product balls of link radius $c/N$ for fixed sufficiently small $c>0$: the norm cost in the Wilson stencil is bounded by a constant times $c/N$, and all Wilson gaps remain uniform. The energy per site changes by at most a constant times $c/N$, hence $\beta E/V\to9/2$ uniformly on the balls. Their fundamental plaquettes eventually lie in the strict positive collar, and the massless density $p_0$ is positive everywhere on them. [Static Wilson decomposition](physical_low_mode_multiplicity.md) · [Donor normalization](smooth_thermal_singular_values.md)

### Physical insertion and homogeneous comparison

For the physical terminal block $b=N/32$, the row rank $r$ is fixed and $c_b=(1-b^{-1})/2$. The block coisometry has norm one. The finite-rank determinant bound for the original top coefficient $T_b$, with insertion strength $t=1/(bc_b)$, yields on these balls
$$
 \frac{T_b}{p_0}\le c_b^{r/2}(1+t\|D^{-1}\|)^{r/2}
                 \le c_b^{r/2}(1+448/c_b)^{r/2}.
$$
For a squared fine singular value $u$ put $v=(1-u)/(N^2u)$. In the physical compensated comparison $G_3(1/N)/p_0$ each fine singular coordinate contributes $f(v)^{1/4}$ with $f(v)=(1+v)^3(1+3v)/(1+2v)^3$. This factor is at least one, and strictly larger than one for $v>0$, since $f(0)=1$ and $f'(v)=6v^2(1+v)^2/(1+2v)^4$. Each of the indicated soft modes has $v\ge1/16-1/N^2\ge1/32$ eventually. Thus
$$
 \log\frac{G_3(1/N)}{p_0}
 \ \ge\ 4(N/n)^2\log f(1/32)
 \ >\frac{4\log f(1/32)}{\sqrt{162}\,\pi}\frac{N^2}{\sqrt\beta}.
$$
The two conclusions hold simultaneously on the same positive-Haar-volume sets. Their probabilities are positive at each such cutoff. These pointwise estimates leave the unrestricted integrated source ratio open. [Physical coefficient](compensated_physical_mass.md) · [Compensated scalar factors](compensated_massless_endpoint.md)

Their gauge saturations also have an absolute integrated estimate. Let $\mathcal U$ be the union of all gauge translates of the single radius-$c/N$ product ball above. A radius-$1/N$ net in $SU(2)$ has at most $CN^3$ points, by disjoint half-radius balls and the two-sided cubic Haar volume bound. Taking a net at each of the $V$ sites and replacing the endpoint frames of each link costs at most $2/N$. Hence $\mathcal U$ lies in the union of at most $(CN^3)^V$ product balls of radius $(c+2)/N$. Each of their $4V$ independent link factors has Haar volume at most $C'N^{-3}$. The original gauge density after removing $e^{6\beta V}$ is at most one. Each of $p_0,T_b,G_3(1/N)$ is at most one; for the compensated factor, $[u+x(1-u)]/[u+2x(1-u)]\le1$ and $u+3x(1-u)\le1$ at $x=N^{-2}$. Applying the original [massless pressure lower bound](running_massless_pressure.md) therefore gives, for each $F$ among those three densities,
$$
 \frac{\int_{\mathcal U}F\,d\mu_\beta}{Z_0}
 \le e^{CV}N^{-9V}(1+\beta)^{(9V+3)/2}.
$$
This tends to zero since $\beta=4\log N/K_0$. The upper bound concerns the gauge saturation of this specified ball. It gives no bound on the contribution of other configurations with many soft modes.

### Acceptance of the full two-mass and layer argument

I checked [the magnetic separation theorem](magnetic_source_separation.md), Git blob __bfeb20e45d372e4466ef63726f7a9d42c74698d9__. For a fixed mass ratio $0<\rho<1$, the logarithmic slope
$$
 v\frac{f'(v)}{f(v)}
 =\frac{6v^3}{(1+v)(1+2v)(1+3v)}
 =\frac{v}{1+v}\frac{2v}{1+2v}\frac{3v}{1+3v}
$$
increases strictly for $v>0$. The logarithmic derivative with respect to $v$ of $f(\rho^2 v)/f(v)$, multiplied by $v$, is this slope at $\rho^2 v$ minus the slope at $v$. Thus at $v\ge v_*>0$ the ratio is bounded above by $f(\rho^2v_*)/f(v_*)<1$. Raising to $16(N/n)^2/4$ gives the claimed strict negative logarithmic rate even after integration over the restricted common domain.

For the larger fluctuating sets, the two thermal characters remain orthogonal at the static reference. Their direct sum maps from time $\ell^2$ to time $\ell^\infty$ on the test space with norm at most $\sqrt{2/N}$, by Cauchy–Schwarz at each slice. With $A=D_*^{-1}D$, the [layer estimate](thermal_layer_source_control.md) yields $\|A^{-1}-1\|_{\infty\to\infty}<1/(2\sqrt2)$ by decreasing the total allowed offsets. Consequently $\|(A^{-1}-1)v\|_2\le\|v\|_2/2$ on that test space. The image $A^{-1}v$ retains its dimension and $\|D A^{-1}v\|_2=\|D_*v\|_2\le(2C_c/N)\|A^{-1}v\|_2$. This verifies the singular multiplicity on the enlarged sets without using the operator norm of a single large layer as a bound on the full Dirac perturbation divided by the thermal gap.

I accept equation (1) of the cited magnetic separation theorem on its stated thermal sets.

Signed by OpenAI Codex, independent reviewer __source_review__.
