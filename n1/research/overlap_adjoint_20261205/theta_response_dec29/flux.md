# Electric flux in a magnetic background at the vacuum angle π

The [common regulator and coefficient formula](README.md#common-input) are used throughout. These are finite torus identities. The distinction between a Euclidean amplitude and a Hamiltonian level matters here. For the related Hamiltonian anomaly algebra see [Cox, Poppitz and Wandler, sections 3.2 and 3.3](https://arxiv.org/abs/2106.11442).

## 1. Which fluxes exchange?

Use direction 4 as time. Write the six binary periods of the external plaquette field as the magnetic label $b=(b_{23},b_{13},b_{12})$ and temporal twist $k=(b_{14},b_{24},b_{34})$. Addition and scalar products of labels are modulo two. Let $Z_{b,k}$ denote the undivided integral with these periods. Reflection in any one coordinate preserves them modulo two. For each binary electric label $e$ define the character sum

$$
F_{e,b}(m,\theta)=\frac18\sum_{k\in\{0,1\}^3}(-1)^{e\cdot k}Z_{b,k}(m,\theta).
$$

No field is removed. No sector is divided by its own partition function. In particular one must retain the relative normalizations of the eight integrals. The half-index and every mass power have parity $b\cdot k$. Consequently

$$
F_{e,b}(m,\theta+2\pi)=F_{e+b,b}(m,\theta)=F_{e,b}(-m,\theta).
$$

The negative argument means polynomial continuation. Reflection makes every $Z$ even in the angle. At $\theta=\pi$ the two partners agree for every real mass. At $m=0$ they agree for every angle, since only index zero contributes. Each of seven nonzero magnetic labels gives four unordered pairs. For example $b_{12}=1$ alone exchanges electric labels $000$ and $001$, as well as $010$ and $011$, $100$ and $101$, $110$ and $111$. The sector with $b=0$ has no forced partner from this argument.

## 2. A strict crossing window

For fixed $b\ne0$, denote the difference $F_{0,b}-F_{b,b}$ by $\Delta_b$. Only the four twists with $b\cdot k=1$ contribute, each with factor $1/4$. For these four define

$$
A_b=\sum_{b\cdot k=1}[m]Z_{b,k}(m,0),\qquad
G_b=\sum_{b\cdot k=1} Z_{b,k}(1,0).
$$

The [odd-background anchor, section 2](../../overlap_d11_nonexact_center_flux_20261226/anchors.md) supplies $0<A_b\le G_b$ at all sufficiently fine equal even sides. The strict inequality uses its smooth index and small-mode comparison inputs. In each odd class the integral has an open set with exactly two chiral zero slots and strictly positive corrected plaquette factors. The rest of the integral cannot cancel it. No pressure comparison between twists is needed.

**Claim.** For $0<m^2<A_b/(3G_b)$ and $m>0$, there is exactly one zero in $0\le\theta<2\pi$. It is a simple crossing at $\pi$, with

$$
\partial_\theta\Delta_b(m,\pi)
\ \le\ -\frac{m}{8}(A_b-3m^2G_b)<0 .
$$

**Proof.** Put $x=\cos(\theta/2)$. The mass-one-power term is exactly $m A_b x/4$, since the only possible absolute half-index there is one. For odd $n$ the quotient $\cos(n\theta/2)/x$ is a polynomial in $x$ with absolute value at most $n$ throughout $[-1,1]$. Indeed shift $\theta/2$ by $\pi/2$ and use $|\sin(nt)|\le n|\sin t|$ from the finite geometric sum, then continuity at zero. At mass power $j$ one has $n\le j$. For odd $j\ge3$ and $m^2\le1/3$, successive values of $j m^{j-3}$ have ratio $(1+2/j)m^2\le5/9$. Therefore, including the removable zero,

$$
\left|\frac{4\Delta_b(m,\theta)}{m x}-A_b\right|\le3m^2G_b .
$$

This proves the sign on both sides, and $dx/d\theta=-1/2$ at the crossing proves the asserted derivative. In particular the slope divided by $m$ tends to $-A_b/8$ at fixed cutoff. If absolute twist weights are unavailable, the minimum of $[m]Z_{b,k}(m,0)/(3Z_{b,k}(1,0))$ over the four odd twists is a sufficient per-twist threshold. It uses a positive measure in each nonempty twist. Equality at $\pi$ alone would be weaker. The algebraic example $m x+m^3(4x^3-3x)$ has a cubic zero at $m^2=1/3$. Its coefficients obey the selection rules. No gauge realization of this example is assumed.

The same proof works with any positive reference mass $\mu$. Replace $m$ in the bound by $m/\mu$, $A_b$ by $\mu A_b$ and $G_b$ by the sum at $\mu$. In one odd twist the corresponding ratio $\mu[m]Z_{b,k}/Z_{b,k}(\mu,0)$ is the probability of drawing total mass power one by the [marking rule](vacuum.md#3-a-measurement-at-any-positive-mass). Count a forced pair as power one. This avoids estimating ratios *between* twists to certify a sufficient window.

## 3. A microscopic check on the spin prescription

A flat corrected connection has lifted wrap holonomies whose pairwise commutators are central. If one pair anticommutes, conjugation sends either member to its negative, so both are traceless. In the unit-quaternion description they are perpendicular imaginary units. Call them $a,b'$ in this paragraph. Any further wrap has a fixed commutation sign with both. The four common sign lines in the quaternions are spanned by $1,a,b',ab'$, so each wrap has the form $\pm a^{u_i}(b')^{v_i}$ for two binary rows $u,v$ of length four.

The periods are $u_i v_j+u_j v_i$. Each independent pair spans a unique binary two-plane, with six ordered bases. There are $(16-1)(16-2)/6=35$ such planes, exactly all nontrivial even-parity backgrounds. The three adjoint characters have sign rows $u,v,u+v$. With the four antiperiodic signs, a zero momentum occurs exactly when one row is $1111$. There are $(16-2)/2=7$ planes containing that vector. One such color contributes four spin zeros, with zero net index. This also follows directly from the free symbol, since zero requires every sine to vanish and $-1+\sum_i(1-\cos p_i)<0$, forcing $p=0$.

Thus 7 of the 35 nontrivial flat classes start at mass power two **on the flat representatives**, while the other 28 start at zero. This illustrates why zero index does not guarantee a nonzero massless integrand. For the identity on the side-two lattice all 48 spin-color momentum factors have $u_*=(1+3/\sqrt{13})/2$. The full Pfaffian is $(u_*+(1-u_*)m^2)^{48}$, with quadratic-to-constant ratio $24(11-3\sqrt{13})$. The check includes every spin block and repeats two full site-spin-color assemblies. These are values on fields, distinct from Haar integrals.

## 4. What would turn this into spectroscopy?

If at fixed spatial size the **same** pair of positive trace-class heat operators represents these amplitudes for all temporal lengths in an arithmetic sequence $t_0,2t_0,\ldots$ (up to a common nonzero factor at each length), equality at $\pi$ fixes the entire nonzero heat spectrum with multiplicities. Indeed for heat eigenvalues $\lambda$ use the finite compactly supported measure $\sum_\lambda\lambda\,\delta_\lambda$, counting multiplicities. The traces give every moment from degree zero on. Polynomial density gives equality of the measures. A positive atom divided by its location gives the multiplicity, and the energy is $-\log(\lambda)/t_0$.

That transfer hypothesis in nontrivial flux is open here. In particular the selected equal-side four-space limit does not supply it. The simple crossing above concerns Euclidean amplitudes. Its window is cutoff dependent. No cusp of the untwisted vacuum, spectral splitting, confinement criterion or spontaneous symmetry breaking follows by itself.
