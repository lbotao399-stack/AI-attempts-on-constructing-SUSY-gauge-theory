# A regular eight-mode chart across the thermal mass resonance

Use the [one-terminal-cell thermal history](flat_thermal_resonances.md), fixed $j\ge2$, $n=3^j$, $p=2/(n-1)$, $c_j=(1-3^{-j})/2$ and $b=3^{-j/2}/c_j$. The prescribed flat Cartan toron and the true positive constrained gauge normalization $Z_{\rm gauge}(g,V)$ are as there. Put $m=-p+gs$. In the simultaneous forest frames let the eight constant fine spinors in the two transverse colors have normalized coordinates $u$ and let $u'$ be their orthogonal complement. Its flat charged Pfaffian ratio at $m=-p$ is $R>0$. The terminal transverse coordinates are $\chi_{\perp}=\sqrt g\,\xi$; set the other four terminal coordinates to zero initially. The physical scaling of these eight source slots and the exact contact appear explicitly below. All errors are at fixed finite $j$ and volume, uniform over any prescribed compact set of complex $s$.

## Partial Berezin transform before division by a scalar

Write $C_8,C'$ for the charge matrices on the two fine subspaces. The original charge matrix $C$ is their direct sum. Let $L=D_W(m)+pQ_{(j)}^\dagger Q_{(j)}$ on an arbitrary gauge history, and let $\mathbb E_g$ be its pure gauge expectation (before its Pfaffian tilt). The actual partial polynomial leaving eight fine generators $\zeta$ unintegrated is
$$
 \mathcal K_g(s,\zeta)=R^{-1}\mathbb E_g\!
     \int d_{C'}u'\,
     \exp\!\left[-\frac12(g^{-1/2}\zeta,u')^T
                C L(g^{-1/2}\zeta,u')\right].
 \tag{1}
$$
The normalized Berezin measure $d_{C'}$ gives the oriented ratio of charged Pfaffians on the complement. The original coisometry maps the eight normalized constants isometrically onto the terminal transverse sector and annihilates all complementary components after projection to that sector; it is constant on this simultaneous forest section even at rough fields. Rescaling $u=g^{-1/2}\zeta$ contributes $g^4$ from its eight Berezin differentials. Consequently the exact physical first-source-free terminal density satisfies
$$
 \frac{e^{g\xi^TC_8\xi/(2c_j)}\rho_j(V,\sqrt g\,\xi,0)}
      {c_j^6 R g^4 Z_{\rm gauge}(g,V)}
 =\int d_{C_8}\zeta\ e^{b\xi^T C_8\zeta}\mathcal K_g(s,\zeta).
 \tag{2}
$$
The transform on the right is invertible on the complete eight-generator exterior algebra: it sends each ordered monomial to its signed complementary monomial after the invertible linear source map $b C_8$. Its normalization is fixed by (2).

Let $J$ denote the unit Cartan generator on the transverse color plane and $\Gamma_\mu=\gamma_\mu\otimes J$ for the four Euclidean Wilson directions, with $J^2=-I$. Set $\nu_j=9(n^2-1)/(8n^4)$, the exact variance of each of the four limiting mean Cartan hops in [the harmonic calculation](flat_thermal_resonances.md). Then at any fixed Grassmann coefficient radius,
$$
 \mathcal K_g(s,\zeta)=
 \exp\!\left[-\frac{s}{2}\zeta^TC_8\zeta
       +\frac{\nu_j}{8}\sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}
            (\zeta^TC_8\Gamma_\mu\zeta)^2\right]+O_{j,s}(g),
 \tag{3}
$$
where the constant in $O_{j,s}(g)$ is uniform for $s$ in that compact set.

Indeed, writing the independent gauge coordinates as $w=gz$, the soft–soft block of $g^{-1}L$ is $sI+\sum_\mu a_\mu(z)\Gamma_\mu+O_j(g\|z\|^2)$, where the projected four real mean rotations $a_\mu$ are independent centered Gaussians of variance $\nu_j$ in the limit. The soft–complement hopping block in (1) costs at most $C_j\sqrt g\|z\|$ and occurs an even number of times after the complementary Berezin integration. The complementary matrix differs from its flat value by $O_j(g[|s|+\|z\|])$. All Grassmann expansions here are finite. On a fixed small chart, Taylor expansion of the gauge weight gives $|S_g(gz)/g^2-z^THz/2|\le C_j(g\|z\|^3+g^2\|z\|^2)$ with $H$ the joint tree Hessian. Both real exponents are bounded below by $c\|z\|^2$ and the Haar density differs from its value at zero by at most $C_j g^2\|z\|^2$. Integrating the differences costs $O_j(g)$ for every fixed polynomial moment. The outside of this chart contributes at most a polynomial in $g^{-1}$ times $e^{-c'/g^2}$ by the global flat lower bound. This proves coefficientwise convergence with the same uniform error after integrating $u'$. Finally the exact real Gaussian identity for its four linear sources $-\zeta^TC_8\Gamma_\mu\zeta/2$ yields (3). For small $g$ the scalar of (1) is positive for real $s$ in the prescribed compact set and bounded away from zero also on the complex compact domain. Its scalar-normalized logarithm in this partial chart remains bounded. This is a regular local continuation retaining the eight resonant variables explicitly.

## All exterior degrees of the actual integrated polynomial

For any eight-generator vector $v$ put $X(v)=v^TC_8v/2$, $Y_\mu(v)=v^TC_8\Gamma_\mu v/2$. The limit of the right side of (2), including every degree, is
$$
\begin{aligned}
 &s^4+8\nu_j s^2+24\nu_j^2
 +s(s^2+4\nu_j)X(b\xi)\\
 &\quad+\frac12\left[s^2X(b\xi)^2
     +\nu_j\sum_{\substack{\mu=0,1,2,3\\\mathrm{lattice\ axes}}}Y_\mu(b\xi)^2\right]
  +\frac{s}{6}X(b\xi)^3+\frac1{24}X(b\xi)^4 .
 \tag{4}
\end{aligned}
$$
To compute it, freeze the vector of real Gaussian means $a$ and integrate the eight variables with precision $M=sI+\sum_\mu a_\mu\Gamma_\mu$. Its Pfaffian ratio is $(s^2+|a|^2)^2$, and $M^{-1}=(sI-\sum_\mu a_\mu\Gamma_\mu)/(s^2+|a|^2)$ wherever invertible. The degree-$2k$ term equals the corresponding exterior power of the resulting quadratic multiplied by that Pfaffian. Before using the inverse it is a polynomial of degree $4-k$ in the entries of $M$, by complementary minors. For $k=0,1,2$ the Gaussian expectations are respectively the first three graded terms in (4); in particular the two linear-in-$a$ factors in degree four give the positive $\nu_j\sum Y_\mu^2$ term. For $k=3$ the polynomial is linear in $M$ and averaging evaluates it at $M=sI$. For $k=4$ it is independent of $M$. This proves (4) on singular $M$ and at complex $s$ by polynomial identity. The [independent exterior-polynomial replay](verify_resonant_eight_mode_chart.py) compares all 256 external coefficient masks in the normalized transform of (3) at five distinct masses and three distinct variance values, covering the maximal degrees four and two in these parameters. On real compact $s$ domains its vacuum is bounded below by $24\nu_j^2$. The scaled eight-source polynomial can itself be normalized there. The unscaled variables recover exactly the inverse powers exhibited by the [unscaled physical ratio](flat_thermal_resonances.md).

Original linear fine sources may be kept in the simultaneous forest frame. Write their term as $\eta^T\lambda$, with the source to the left, and take $\eta|_u=\sqrt g\,\tau$, $\eta|_{u'}=\eta'$. Restore also terminal axial variables $\chi'$ independently. At leading order replace the argument $b\xi$ of every $X,Y_\mu$ in (4) by $b\xi-C_8^{-1}\tau$. Multiply by the exact common terminal factor $\exp[-(gX(\xi)+\chi'^TC_{\rm ax}\chi'/2)/c_j]$ to restore it in the density. In addition the regular Gaussian contributes
$$
 \exp\!\left[-\tfrac12 r'^T(C' L'_{\rm flat})^{-1}r'\right],
 \qquad r'=b C'Q_{(j)}^\dagger\chi'-\eta' .
 \tag{5}
$$
Here $L'_{\rm flat}$ is the complementary precision at $m=-p$, $C_{\rm ax}$ is the charge on the four terminal axial coordinates, and $Q_{(j)}^\dagger\chi'$ already lies in the fine complementary space. Formula (5) retains the original-source self-contact and its cross terms with $\chi'$. It follows by completing the square in the original ordered Gaussian $-u'^T C' L'_{\rm flat}u'/2+u'^T r'$. When regular sources are present a single mixed hopping is allowed, so the same calculation gives a uniform $O_{j,s}(\sqrt g)$ error at each fixed coefficient radius. These formulas apply directly to rows transported by the physical forests; external laboratory-frame rows carry their original Haar frame factors in the same polynomial before their orbit integrals.

## Which modes are needed for a volume-uniform complementary inverse

Fix $j\ge2$ and increase the number $M$ of terminal cells in one spatial direction at the same flat toron. The eight global constant transverse directions are invariant under the flat $L$ and $L^\dagger$, so their common orthogonal complement is invariant as well. On the fine wave $\psi(x)=e^{ikx_1}v$ in that complement with transverse unit spin-color direction, $k=2\pi/(nM)$ and the spatial $\ell^2$ normalization understood, the cell-average projection satisfies $\|(I-P)\psi\|\le n|k|$. Indeed the variation between two wave values of one cell is bounded by $n|k|$ times the constant site amplitude. At $m=-p$ the unpinned Fourier symbol is $-p+(1-\cos k)+i\gamma_1\sin k$, hence
$$
 \|L\psi\|\le[2+pn]|k|\le5|k|.
$$
Accordingly, at $s=0$ the complementary block after retaining only the eight global constants either is singular or has inverse norm at least $nM/(10\pi)$. This explains the volume qualification in (1)–(5).

A larger retained space does give a volume-uniform spectral bound. At $m=-p$ retain every free fine Fourier mode on this flat toron whose unpinned Wilson singular value is at most $2p$, including its full spin multiplicity. The two transverse colors use periodic temporal shifts; the axial color keeps the antiperiodic shift. The band is symmetric under $k\mapsto-k$, stable under charge conjugation, and the unpinned matrix is normal and preserves both subspaces. On the remaining space its singular values exceed $2p$, while the compressed terminal pin $pP$ has norm at most $p$. The inverse of the high block of the actual pinned matrix therefore has norm at most $1/p$, independently of all four terminal periods. A mass change $|gs|$ and a change of the fine links in the forest frames of supremum size $d$ perturb it by at most $|gs|+C d$ by the finite Wilson stencil. The high-block inverse norm is at most $2/p$ when this sum is no larger than $p/2$. At the base the high Pfaffian is positive: first move the unpinned mass on this fixed complement from zero to $-p$. A free Wilson zero there would require all sines zero and a corner value of $W=\sum_\mu(1-\cos k_\mu)$ in $[0,p]$, forcing $k=0$, which was retained. Then turn on the pin along $[0,p]$, preserving invertibility by the same norm estimate. The real positive branch persists on this small real tube.

The retained rank is at most $12\cdot4^4 V_j$. In fact the band condition requires $W\le3p\le3/4$ and $|\sin k_\mu|\le2p$, whence $|k_\mu|\le\pi p$ on the principal interval. If there are $M_\mu$ terminal sites in a direction its momentum grid has at most $pn M_\mu+1\le4M_\mu$ elements in that interval, independently of the half-step time shift. This proves a volume-uniform complementary Gaussian inverse in a band of modes of rank at most a fixed multiple of terminal volume. The sharp Fourier projection does not supply spatial locality or a bound on the integrated rough remainder.
